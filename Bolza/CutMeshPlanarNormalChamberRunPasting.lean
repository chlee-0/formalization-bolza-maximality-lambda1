/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.CutMeshPlanarNormalChamberAttachmentFibres
public import Bolza.CutMeshPlanarNormalFrontierArcOverlap
import Bolza.CutMeshPlanarNormalClosedPatchPasting
import Mathlib.Tactic.Choose
import Mathlib.Topology.Homeomorph.Lemmas

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.CutMeshPlanarNormalChamberRunPasting

open Set Metric Topology Function
open CutMeshPlanarNormalBandAttachment CutMeshPlanarNormalBandAttachmentFibres
open CutMeshPlanarNormalBandHalfPatches CutMeshPlanarNormalChamberAttachmentFibres
open CutMeshPlanarNormalChordLine CutMeshPlanarNormalDiskChambers CutMeshPlanarNormalLevelWindow
open CutMeshPlanarNormalFrontierSubdivision CutMeshPlanarNormalFrontierArcOverlap
open CutMeshPlanarNormalClosedPatchPasting CutMeshPlanarNormalSphereCapInversion

private theorem exists_arc_range_lift {Y Z : Type} [TopologicalSpace Y]
    {a b : ℂ} (p : Path a b) (hp : Injective p)
    (f : unitInterval → Y) (hf : Continuous f) (π : Y → Z) (k : ℂ → Z)
    (he : ∀ t, π (f t) = k (p t)) :
    ∃ g : range p → Y, Continuous g ∧ (∀ z, π (g z) = k z.val) ∧
      ∀ t, g ⟨p t, mem_range_self t⟩ = f t := by
  let P (t : unitInterval) : range p := ⟨p t, mem_range_self t⟩
  have hc : Continuous P := p.continuous.subtype_mk _
  have hi : Injective P := fun _ _ h => hp (congrArg (fun z : range p => z.val) h)
  have hs : Surjective P := by
    rintro ⟨z, t, ht⟩
    exact ⟨t, Subtype.ext ht⟩
  let E := Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective P ⟨hi, hs⟩) hc
  refine ⟨f ∘ E.symm, hf.comp E.symm.continuous, ?_, ?_⟩
  · intro z
    exact (he (E.symm z)).trans
      (congrArg (fun w : range p => k w.val) (E.apply_symm_apply z))
  · intro t
    change f (E.symm (E t)) = f t
    rw [E.symm_apply_apply]

variable {ι : Type} [Finite ι] {p q : ι → ℂ} {r : ι → ℝ}

/-- The transverse middle seam marks on the side selected by the chamber. -/
def chamberMiddleEnds
    (F : ∀ i, (LevelInterval (r i) × unitInterval) ≃ₜ ↥(closedBand (p i) (q i) (r i)))
    (hr : ∀ i, 0 < r i) (s : ι → Bool) : Set ℂ :=
  range fun i : ι => (F i (extremeLevel (hr i) (s i), bandMiddle)).val

/-- Lift a run of closed subdivision arcs into the band attachment.
Distinct arcs of the run may share an endpoint precisely where the
test on middle seam marks permits pasting their lifts. -/
theorem exists_chamber_run_lift
    (F : ∀ i, (LevelInterval (r i) × unitInterval) ≃ₜ ↥(closedBand (p i) (q i) (r i)))
    (hF : ∀ i t u, chordSide (p i) (q i) (F i (t, u)).val = t.val ∧
      ((F i (t, u)).val ∈ sphere (0 : ℂ) 1 ↔ u = 0 ∨ u = 1))
    (hd : Pairwise fun i j => Disjoint (closedBand (p i) (q i) (r i)) (closedBand (p j) (q j) (r j)))
    (hr : ∀ i, 0 < r i) (hpq : ∀ i, p i ≠ q i)
    (s : ι → Bool) (hs : (strictChamber p q r s).Nonempty)
    (A : FrontierSubdivision (closure (strictChamber p q r s)))
    (I : Finset (Fin (A.length + 1)))
    (hcut : Pairwise fun i j : ↥I =>
      Disjoint (arcEnds A i.val ∩ arcEnds A j.val) (chamberMiddleEnds F hr s))
    (lift : ↥I → unitInterval → BandAttachment F) (hlift : ∀ i, Continuous (lift i))
    (hA : ∀ i t,
      attachedBandMap F (fun j u v => (hF j u v).2) (lift i t) = includeComplex (A.arc i.val t)) :
    ∃ g : (⋃ i : ↥I, range (A.arc i.val)) → BandAttachment F, Continuous g ∧ Injective g ∧
      (∀ z, attachedBandMap F (fun j u v => (hF j u v).2) (g z) = includeComplex z.val) ∧
      ∀ i t, g ⟨A.arc i.val t, mem_iUnion.mpr ⟨i, mem_range_self t⟩⟩ = lift i t := by
  classical
  let hR (j : ι) (u : LevelInterval (r j)) (v : unitInterval) := (hF j u v).2
  let P (i : ↥I) := range (A.arc i.val)
  have hP (i : ↥I) : IsClosed (P i) := (isCompact_range (A.arc i.val).continuous).isClosed
  have hlocal (i : ↥I) : ∃ f : P i → BandAttachment F, Continuous f ∧
      (∀ z, attachedBandMap F hR (f z) = includeComplex z.val) ∧
      ∀ t, f ⟨A.arc i.val t, mem_range_self t⟩ = lift i t :=
    exists_arc_range_lift (A.arc i.val) (A.arc_injective i.val) (lift i) (hlift i)
      (attachedBandMap F hR) includeComplex (hA i)
  choose f hf he hfl using hlocal
  have hagree (i j : ↥I) (z : ℂ) (hi : z ∈ P i) (hj : z ∈ P j) :
      f i ⟨z, hi⟩ = f j ⟨z, hj⟩ := by
    by_cases hij : i = j
    · subst j
      rfl
    have hz : z ∈ frontier (closure (strictChamber p q r s)) := by
      rw [← A.cover]
      exact mem_iUnion.mpr ⟨i.val, hi⟩
    have hx := he i ⟨z, hi⟩
    have hy := he j ⟨z, hj⟩
    rcases (attachedBand_chamber_frontier_fibre F hF hd hr hpq s hs hz
      (f i ⟨z, hi⟩) (f j ⟨z, hj⟩) hx).mp (hx.trans hy.symm) with h | ⟨k, b, hk, _⟩
    · exact h
    have hm : z ∈ chamberMiddleEnds F hr s := by
      refine ⟨k, OnePoint.coe_eq_coe.mp ?_⟩
      exact (attachedBand_middle_image F hR k b (extremeLevel (hr k) (s k))).symm.trans
        ((congrArg (attachedBandMap F hR) hk).symm.trans hx)
    have hend : z ∈ arcEnds A i.val ∩ arcEnds A j.val := by
      rw [← arc_inter_eq A (i := i.val) (j := j.val) (fun e => hij (Subtype.ext e))]
      exact ⟨hi, hj⟩
    exact (Set.disjoint_left.mp (hcut hij) hend hm).elim
  obtain ⟨g, hg, hgf⟩ := exists_closed_patch_paste P hP f hf hagree
  have hgval (z : ⋃ i, P i) : attachedBandMap F hR (g z) = includeComplex z.val := by
    obtain ⟨i, hi⟩ := mem_iUnion.mp z.property
    have hz : (⟨z.val, mem_iUnion.mpr ⟨i, hi⟩⟩ : ⋃ i, P i) = z := Subtype.ext rfl
    have hg' := (congrArg g hz).symm.trans (hgf i ⟨z.val, hi⟩)
    exact (congrArg (attachedBandMap F hR) hg').trans (he i ⟨z.val, hi⟩)
  refine ⟨g, hg, ?_, hgval, fun i t => (hgf i ⟨A.arc i.val t, mem_range_self t⟩).trans (hfl i t)⟩
  intro x y h
  exact Subtype.ext (OnePoint.coe_eq_coe.mp
    ((hgval x).symm.trans ((congrArg (attachedBandMap F hR) h).trans (hgval y))))

end Bolza.CutMeshPlanarNormalChamberRunPasting
