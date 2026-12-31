/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.MetricPants.CompactCollarCore
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.MetricPants.CollarCompressionMap

open Set Topology Model Theta
open MetricPants.ActualCollars MetricPants.EndComparison MetricPants.LiftedSides
open MetricPants.CutPieceCover MetricPants.CutCollarLift MetricPants.CutClosedCollar
open MetricPants.CutCollarTails MetricPants.CompactCollarCore
open scoped UpperHalfPlane

variable {X : GenusTwo} {l : Lengths} {D : PantsDecomposition X l}
variable {A : Collars D} {b : Bool} {z : ℍ}
variable {hz : X.val.projection z ∈ D.side b}

local instance compressionAdjacentFinite : Finite (Adjacent A b) :=
  Finite.of_injective (fun q : Adjacent A b => q.val) Subtype.val_injective

def halfWidth (R : Width) : Width := ⟨R.val / 2, half_pos R.property⟩

theorem halfWidth_le (R : Width) : (halfWidth R).val ≤ R.val :=
  (half_lt_self R.property).le

abbrev CollarCoord (R : Width) := Icc (0 : ℝ) R.val × UnitAddCircle

def pushRadius (R : Width) (u : Icc (0 : ℝ) R.val) : Icc (0 : ℝ) R.val :=
  ⟨(R.val + u.val) / 2, by linarith [R.property, u.property.1], by linarith [u.property.2]⟩

theorem pushRadius_continuous (R : Width) : Continuous (pushRadius R) :=
  ((continuous_const.add continuous_subtypeVal).div_const _).subtype_mk _

theorem pushRadius_injective (R : Width) : Function.Injective (pushRadius R) := by
  intro u v h
  have he := congrArg (fun p : Icc (0 : ℝ) R.val => p.val) h
  change (R.val + u.val) / 2 = (R.val + v.val) / 2 at he
  exact Subtype.ext (by linarith)

theorem pushRadius_le_iff (R : Width) (u : Icc (0 : ℝ) R.val) :
    R.val ≤ (pushRadius R u).val ↔ u.val = R.val := by
  change R.val ≤ (R.val + u.val) / 2 ↔ u.val = R.val
  constructor
  · intro h
    exact le_antisymm u.property.2 (by linarith)
  · intro h
    rw [h]
    linarith

theorem halfWidth_le_pushRadius (R : Width) (u : Icc (0 : ℝ) R.val) :
    (halfWidth R).val ≤ (pushRadius R u).val := by
  change R.val / 2 ≤ (R.val + u.val) / 2
  linarith [u.property.1]

theorem exists_pushRadius_eq (R : Width) (v : Icc (0 : ℝ) R.val)
    (hv : (halfWidth R).val ≤ v.val) : ∃ u, pushRadius R u = v := by
  change R.val / 2 ≤ v.val at hv
  refine ⟨⟨2 * v.val - R.val, by linarith, by linarith [v.property.2]⟩, ?_⟩
  apply Subtype.ext
  change (R.val + (2 * v.val - R.val)) / 2 = v.val
  ring

variable (T : ∀ q : Adjacent A b, InwardLift hz q) (R : Width) (hR : R.val < A.width)

private def collarPoint (w : Adjacent A b × CollarCoord R) : Cut A b z :=
  closedCollar (T w.1) hR w.2

private theorem collarPoint_injective : Function.Injective (collarPoint T R hR) := by
  rintro ⟨q, u⟩ ⟨q', v⟩ he
  change closedCollar (T q) hR u = closedCollar (T q') hR v at he
  by_cases h : q = q'
  · subst q'
    exact Prod.ext rfl ((closedCollar_embedding (T q) hR).injective he)
  · exact False.elim (disjoint_left.mp (closedCollars_disjoint (T q) (T q') hR h)
      ⟨u, he⟩ (mem_range_self v))

/-- Compress each signed closed collar by r ↦ (R+r)/2 and leave
the complement of the collars fixed. -/
@[no_expose]
def compress (p : Cut A b z) : Cut A b z := by
  classical
  exact if hp : p ∈ range (collarPoint T R hR) then
    let w := hp.choose
    closedCollar (T w.1) hR (pushRadius R w.2.1, w.2.2)
  else p

theorem compress_collar (q : Adjacent A b) (u : CollarCoord R) :
    compress T R hR (closedCollar (T q) hR u) =
      closedCollar (T q) hR (pushRadius R u.1, u.2) := by
  have hp : closedCollar (T q) hR u ∈ range (collarPoint T R hR) := mem_range_self (q, u)
  have he : hp.choose = (q, u) := collarPoint_injective T R hR hp.choose_spec
  unfold compress
  rw [dif_pos hp, he]

theorem compress_core {p : Cut A b z} (hp : p ∈ cutCore (A := A) hz R) :
    compress T R hR p = p := by
  by_cases h : p ∈ range (collarPoint T R hR)
  · obtain ⟨⟨q, u⟩, rfl⟩ := h
    change closedCollar (T q) hR u ∈ cutCore (A := A) hz R at hp
    have he : u.1.val = R.val := le_antisymm u.1.property.2
      ((closedCollar_mem_cutCore_iff T hR R le_rfl q u).mp hp)
    have hρ : pushRadius R u.1 = u.1 := by
      apply Subtype.ext
      change (R.val + u.1.val) / 2 = u.1.val
      linarith
    change compress T R hR (closedCollar (T q) hR u) = closedCollar (T q) hR u
    rw [compress_collar, hρ]
  · unfold compress
    rw [dif_neg h]

private theorem compress_continuousOn_collar (q : Adjacent A b) :
    ContinuousOn (compress T R hR) (range (closedCollar (T q) hR)) := by
  let f := closedCollar (T q) hR
  let hf := closedCollar_embedding (T q) hR
  let e := hf.isEmbedding.toHomeomorph
  let g : CollarCoord R → CollarCoord R := fun u => (pushRadius R u.1, u.2)
  have hg : Continuous g := ((pushRadius_continuous R).comp continuous_fst).prodMk continuous_snd
  apply continuousOn_iff_continuous_restrict.mpr
  refine ((hf.continuous.comp hg).comp e.symm.continuous).congr ?_
  intro p
  have hp : f (e.symm p) = p.val := congrArg Subtype.val (e.apply_symm_apply p)
  have he : compress T R hR p.val = f (g (e.symm p)) :=
    hp ▸ compress_collar T R hR q (e.symm p)
  exact he.symm

theorem compress_continuous : Continuous (compress T R hR) := by
  letI cutHausdorff : T2Space (Cut A b z) := cutPiece_t2 X.val (piece X.val (D.side b) z)
  let K := cutCore (A := A) hz R
  let collars := fun q => range (closedCollar (T q) hR)
  have hK : IsClosed K := (cutCore_compact (A := A) hz R).isClosed
  have hC (q : Adjacent A b) : IsClosed (collars q) := (closedCollar_embedding (T q) hR).isClosed_range
  have hc : ContinuousOn (compress T R hR) K :=
    continuous_id.continuousOn.congr (fun _ h => compress_core T R hR h)
  have hd : ContinuousOn (compress T R hR) (⋃ q, collars q) :=
    (locallyFinite_of_finite collars).continuousOn_iUnion hC (compress_continuousOn_collar T R hR)
  have he : ContinuousOn (compress T R hR) (K ∪ ⋃ q, collars q) :=
    hc.union_of_isClosed hd hK (isClosed_iUnion_of_finite hC)
  rw [show K ∪ (⋃ q, collars q) = univ from cutCore_union_collars T R hR] at he
  exact continuousOn_univ.mp he

end Bolza.PaperSkeleton.MetricPants.CollarCompressionMap
