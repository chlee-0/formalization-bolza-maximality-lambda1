/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.MetricPants.CollarCompressionMap
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.MetricPants.CollarCompressionImage

open Set Topology Model Theta
open MetricPants.ActualCollars MetricPants.ActualEnds MetricPants.EndComparison MetricPants.LiftedSides
open MetricPants.CutPieceCover MetricPants.CutCollarLift MetricPants.CutClosedCollar
open MetricPants.CutCollarTails MetricPants.CompactCollarCore MetricPants.CollarCompressionMap
open scoped UpperHalfPlane

variable {X : GenusTwo} {l : Lengths} {D : PantsDecomposition X l}
variable {A : Collars D} {b : Bool} {z : ℍ}
variable {hz : X.val.projection z ∈ D.side b}
variable (T : ∀ q : Adjacent A b, InwardLift hz q) (R : Width) (hR : R.val < A.width)

private theorem core_or_collar (p : Cut A b z) :
    p ∈ cutCore (A := A) hz R ∨ ∃ (q : Adjacent A b) (u : CollarCoord R), closedCollar (T q) hR u = p := by
  have hp : p ∈ cutCore (A := A) hz R ∪ (⋃ q, range (closedCollar (T q) hR)) :=
    (cutCore_union_collars T R hR).symm ▸ mem_univ p
  rcases hp with hp | hp
  · exact Or.inl hp
  · exact Or.inr (mem_iUnion.mp hp)

private theorem compress_eq_self_of_mem_core {p : Cut A b z}
    (hp : compress T R hR p ∈ cutCore (A := A) hz R) : compress T R hR p = p := by
  rcases core_or_collar T R hR p with h | ⟨q, u, rfl⟩
  · exact compress_core T R hR h
  · rw [compress_collar] at hp ⊢
    have hrad := (closedCollar_mem_cutCore_iff T hR R le_rfl q (pushRadius R u.1, u.2)).mp hp
    have he := (pushRadius_le_iff R u.1).mp hrad
    have hρ : pushRadius R u.1 = u.1 := by
      apply Subtype.ext
      change (R.val + u.1.val) / 2 = u.1.val
      linarith
    rw [hρ]

theorem compress_injective : Function.Injective (compress T R hR) := by
  intro x y he
  by_cases hx : compress T R hR x ∈ cutCore (A := A) hz R
  · have hy : compress T R hR y ∈ cutCore (A := A) hz R := he ▸ hx
    exact (compress_eq_self_of_mem_core T R hR hx).symm.trans
      (he.trans (compress_eq_self_of_mem_core T R hR hy))
  · have hy : compress T R hR y ∉ cutCore (A := A) hz R := fun h => hx (he.symm ▸ h)
    have hx' : x ∉ cutCore (A := A) hz R := fun h => hx ((compress_core T R hR h).symm ▸ h)
    have hy' : y ∉ cutCore (A := A) hz R := fun h => hy ((compress_core T R hR h).symm ▸ h)
    obtain ⟨q, u, rfl⟩ := (core_or_collar T R hR x).resolve_left hx'
    obtain ⟨j, v, rfl⟩ := (core_or_collar T R hR y).resolve_left hy'
    rw [compress_collar, compress_collar] at he
    have hq : q = j := by
      by_contra h
      exact disjoint_left.mp (closedCollars_disjoint (T q) (T j) hR h)
        ⟨(pushRadius R u.1, u.2), he⟩ (mem_range_self (pushRadius R v.1, v.2))
    subst j
    have huv := (closedCollar_embedding (T q) hR).injective he
    have h₁ := congrArg (fun w : CollarCoord R => w.1) huv
    have h₂ := congrArg (fun w : CollarCoord R => w.2) huv
    exact congrArg (closedCollar (T q) hR) (Prod.ext (pushRadius_injective R h₁) h₂)

private theorem cutCore_mono {r s : Width} (hrs : r ≤ s) :
    cutCore (A := A) hz s ⊆ cutCore (A := A) hz r := by
  rintro p ⟨x, hx, rfl⟩
  refine ⟨x, ?_, rfl⟩
  intro hy
  obtain ⟨q, hq⟩ := mem_iUnion.mp hy
  exact hx (mem_iUnion.mpr ⟨q, (actualEnds A b).monotone_tail q hrs hq⟩)

theorem range_compress :
    range (compress T R hR) = cutCore (A := A) hz (halfWidth R) := by
  ext p
  constructor
  · rintro ⟨x, rfl⟩
    rcases core_or_collar T R hR x with h | ⟨q, u, rfl⟩
    · rw [compress_core T R hR h]
      exact cutCore_mono (halfWidth_le R) h
    · rw [compress_collar]
      exact (closedCollar_mem_cutCore_iff T hR (halfWidth R) (halfWidth_le R) q _).mpr
        (halfWidth_le_pushRadius R u.1)
  · intro hp
    rcases core_or_collar T R hR p with h | ⟨q, u, rfl⟩
    · exact ⟨p, compress_core T R hR h⟩
    · have hρ := (closedCollar_mem_cutCore_iff T hR (halfWidth R) (halfWidth_le R) q u).mp hp
      obtain ⟨v, hv⟩ := exists_pushRadius_eq R u.1 hρ
      refine ⟨closedCollar (T q) hR (v, u.2), ?_⟩
      rw [compress_collar, hv]

/-- The closed cut is homeomorphic to the core obtained by removing the
open collar tails of width R/2. -/
@[no_expose]
def compressHomeomorph : Cut A b z ≃ₜ cutCore (A := A) hz (halfWidth R) :=
  letI cutHausdorff : T2Space (Cut A b z) := cutPiece_t2 X.val (piece X.val (D.side b) z)
  letI cutCompact : CompactSpace (Cut A b z) := isCompact_univ_iff.mp (cut_compact T R hR)
  let h := (compress_continuous T R hR).isClosedEmbedding (compress_injective T R hR)
  h.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr (range_compress T R hR))

theorem setCongr_apply_val {Y : Type*} [TopologicalSpace Y] {s t : Set Y}
    (h : s = t) (x : s) : (Homeomorph.setCongr h x).val = x.val := by
  subst t
  rfl

theorem compressHomeomorph_apply_val (p : Cut A b z) :
    (compressHomeomorph T R hR p).val = compress T R hR p := by
  simp only [compressHomeomorph, Homeomorph.trans_apply, setCongr_apply_val,
    IsEmbedding.toHomeomorph_apply_coe]

end Bolza.PaperSkeleton.MetricPants.CollarCompressionImage
