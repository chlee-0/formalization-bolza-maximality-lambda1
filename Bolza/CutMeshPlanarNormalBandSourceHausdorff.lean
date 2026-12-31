/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.CutMeshPlanarNormalBandAttachmentFibres
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.CutMeshPlanarNormalBandSourceHausdorff

open Set Metric Topology Function
open PaperSkeleton.BersDraft.HyperellipticQuotientSphereTwoCells (Disk)
open CutMeshPlanarNormalBandAttachment CutMeshPlanarNormalBandAttachmentFibres
open CutMeshPlanarNormalBandHalfPatches CutMeshPlanarNormalDiskChambers
open CutMeshPlanarNormalLevelWindow CutMeshPlanarNormalSphereCapInversion

variable {ι : Type} {p q : ι → ℂ} {r : ι → ℝ}
variable (F : ∀ i, (LevelInterval (r i) × unitInterval) ≃ₜ ↥(closedBand (p i) (q i) (r i)))

private def halfDepthAt (j : ι) (x : BandPatches r) : ℝ := by
  classical
  exact if x.1 = j then (if x.2.1 then x.2.2.2.val else -x.2.2.2.val) else 0

private theorem halfDepthAt_outer (j : ι) (x : BandSides r) :
    halfDepthAt j (outerSide x) = 0 := by
  classical
  rcases x with ⟨i, b, t⟩
  by_cases h : i = j <;> cases b <;> simp [halfDepthAt, outerSide, h]

private theorem halfDepthAt_continuous (j : ι) : Continuous (halfDepthAt j (r := r)) := by
  classical
  apply continuous_sigma_iff.mpr
  intro i
  by_cases h : i = j
  · apply continuous_prod_of_discrete_left.mpr
    intro b
    have hc : Continuous (fun x : LevelInterval (r i) × unitInterval => x.2.val) :=
      continuous_subtypeVal.comp continuous_snd
    cases b
    · simpa [halfDepthAt, h] using hc.neg
    · simpa [halfDepthAt, h] using hc
  · simpa [halfDepthAt, h] using (continuous_const :
      Continuous (fun _ : Bool × (LevelInterval (r i) × unitInterval) => (0 : ℝ)))

/-- Signed depth in a selected band. It vanishes on the back disk
and on the outside attaching side of each half-band. -/
@[no_expose] def bandSourceDepth (j : ι) : BandAttachment F → ℝ :=
  Quot.lift (Sum.elim (fun _ : Disk => 0) (halfDepthAt j))
    (by rintro _ _ ⟨t, rfl, rfl⟩; exact (halfDepthAt_outer j t).symm)

theorem bandSourceDepth_continuous (j : ι) : Continuous (bandSourceDepth F j) := by
  unfold bandSourceDepth
  exact continuous_quot_lift _ (continuous_const.sumElim (halfDepthAt_continuous j))

theorem bandSourceDepth_middle (i : ι) (b : Bool) (t : LevelInterval (r i)) :
    bandSourceDepth F i (bandMiddleSource F i b t) = if b then 1 else -1 := by
  unfold bandSourceDepth
  change halfDepthAt i (⟨i, b, t, 1⟩ : BandPatches r) = _
  simp [halfDepthAt]

/-- The projection together with the signed depths separates source
points. In particular the finite unsewn band attachment is Hausdorff. -/
theorem bandAttachment_t2 [Finite ι]
    (hR : ∀ i t u, (F i (t, u)).val ∈ sphere (0 : ℂ) 1 ↔ u = 0 ∨ u = 1)
    (hd : Pairwise fun i j => Disjoint (closedBand (p i) (q i) (r i)) (closedBand (p j) (q j) (r j))) :
    T2Space (BandAttachment F) := by
  let J (x : BandAttachment F) : OnePoint ℂ × (ι → ℝ) :=
    (attachedBandMap F hR x, fun i => bandSourceDepth F i x)
  have hc : Continuous J := (attachedBandMap_continuous F hR).prodMk
    (continuous_pi fun i => bandSourceDepth_continuous F i)
  have hi : Injective J := by
    intro x y h
    have he : attachedBandMap F hR x = attachedBandMap F hR y :=
      congrArg (fun a : OnePoint ℂ × (ι → ℝ) => a.1) h
    rcases (attachedBandMap_fibre F hR hd x y).mp he with he' | ⟨i, t, b, hx, hy⟩
    · exact he'
    have hh : bandSourceDepth F i x = bandSourceDepth F i y :=
      congrArg (fun a : OnePoint ℂ × (ι → ℝ) => a.2 i) h
    simp only [hx, hy, bandSourceDepth_middle] at hh
    cases b <;> norm_num at hh
  exact (hc.isClosedEmbedding hi).isEmbedding.t2Space

/-- Continuous lifts which project to the same point on a dense
set away from the middle seams agree everywhere. -/
theorem band_lift_unique_of_dense_no_middle [Finite ι]
    (hR : ∀ i t u, (F i (t, u)).val ∈ sphere (0 : ℂ) 1 ↔ u = 0 ∨ u = 1)
    (hd : Pairwise fun i j => Disjoint (closedBand (p i) (q i) (r i)) (closedBand (p j) (q j) (r j)))
    {Y : Type} [TopologicalSpace Y] {U : Set Y} (hU : Dense U)
    (f g : Y → BandAttachment F) (hf : Continuous f) (hg : Continuous g)
    (he : ∀ x ∈ U, attachedBandMap F hR (f x) = attachedBandMap F hR (g x))
    (hn : ∀ x ∈ U, ∀ i (t : LevelInterval (r i)),
      attachedBandMap F hR (f x) ≠ includeComplex (F i (t, bandMiddle)).val) :
    f = g := by
  letI bandHausdorff : T2Space (BandAttachment F) := bandAttachment_t2 F hR hd
  have hu : U ⊆ {x | f x = g x} := by
    intro x hx
    rcases (attachedBandMap_fibre F hR hd _ _).mp (he x hx) with h | ⟨i, t, b, h, _⟩
    · exact h
    · exact (hn x hx i t ((congrArg (attachedBandMap F hR) h).trans
        (attachedBand_middle_image F hR i b t))).elim
  exact funext fun x => closure_minimal hu (isClosed_eq hf hg) (hU x)

end Bolza.CutMeshPlanarNormalBandSourceHausdorff
