/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.CutMeshPlanarNormalBandAttachmentFibres
import Bolza.CutMeshPlanarNormalChamberFrontier
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.CutMeshPlanarNormalChamberAttachmentFibres

open Set Metric
open CutMeshPlanarNormalBandAttachment CutMeshPlanarNormalBandAttachmentFibres
open CutMeshPlanarNormalBandHalfPatches CutMeshPlanarNormalChamberEnds
open CutMeshPlanarNormalChamberFrontier CutMeshPlanarNormalChordLine
open CutMeshPlanarNormalDiskChambers CutMeshPlanarNormalLevelWindow
open CutMeshPlanarNormalSphereCapInversion

variable {ι : Type} [Finite ι] {p q : ι → ℂ} {r : ι → ℝ}

private theorem bandMiddle_ne_endpoints :
    bandMiddle ≠ 0 ∧ bandMiddle ≠ 1 := by
  constructor <;> intro h
  · have hv := congrArg (fun x : unitInterval => x.val) h
    change (1 / 2 : ℝ) = 0 at hv
    norm_num at hv
  · have hv := congrArg (fun x : unitInterval => x.val) h
    change (1 / 2 : ℝ) = 1 at hv
    norm_num at hv

/-- A middle seam can meet a chamber frontier only at its transverse
end on that chamber's side. -/
theorem middle_level_of_chamber_frontier
    (F : ∀ i, (LevelInterval (r i) × unitInterval) ≃ₜ ↥(closedBand (p i) (q i) (r i)))
    (hF : ∀ i t u, chordSide (p i) (q i) (F i (t, u)).val = t.val ∧
      ((F i (t, u)).val ∈ sphere (0 : ℂ) 1 ↔ u = 0 ∨ u = 1))
    (hd : Pairwise fun i j => Disjoint (closedBand (p i) (q i) (r i)) (closedBand (p j) (q j) (r j)))
    (hr : ∀ i, 0 < r i) (hpq : ∀ i, p i ≠ q i)
    (s : ι → Bool) (hs : (strictChamber p q r s).Nonempty)
    (i : ι) (t : LevelInterval (r i))
    (hz : (F i (t, bandMiddle)).val ∈ frontier (closure (strictChamber p q r s))) :
    t = extremeLevel (hr i) (s i) := by
  rw [closure_strictChamber_eq_weak p q r s hs, frontier_weakChamber p q r s hpq] at hz
  have hn : (F i (t, bandMiddle)).val ∉ sphere (0 : ℂ) 1 := fun h =>
    ((hF i t bandMiddle).2.mp h).elim bandMiddle_ne_endpoints.1 bandMiddle_ne_endpoints.2
  rcases hz with ⟨_, hfront⟩
  obtain ⟨j, hj⟩ := mem_iUnion.mp (hfront.resolve_left hn)
  have he : (F i (t, bandMiddle)).val ∈ bandEnd (p j) (q j) (r j) (s j) :=
    ⟨(F i (t, bandMiddle)).property.1, hj⟩
  have hij : i = j := by
    by_contra h
    exact Set.disjoint_left.mp (hd h) (F i (t, bandMiddle)).property
      (bandEnd_subset_band (p j) (q j) (hr j) (s j) he)
  subst j
  have hlevel : signedSide (p i) (q i) (s i) (F i (t, bandMiddle)).val = r i := hj
  apply Subtype.ext
  change t.val = (extremeLevel (hr i) (s i)).val
  cases hsi : s i
  · have hh : -t.val = r i := by
      simpa [signedSide, hsi, (hF i t bandMiddle).1] using hlevel
    have ht : t.val = -r i := by linarith only [hh]
    simpa [extremeLevel, hsi] using ht
  · have hh : t.val = r i := by
      simpa [signedSide, hsi, (hF i t bandMiddle).1] using hlevel
    simpa [extremeLevel, hsi] using hh

/-- Two lifts of a common chamber frontier point meet in the source
attachment or are the opposite copies at a middle seam end. -/
theorem attachedBand_chamber_frontier_fibre
    (F : ∀ i, (LevelInterval (r i) × unitInterval) ≃ₜ ↥(closedBand (p i) (q i) (r i)))
    (hF : ∀ i t u, chordSide (p i) (q i) (F i (t, u)).val = t.val ∧
      ((F i (t, u)).val ∈ sphere (0 : ℂ) 1 ↔ u = 0 ∨ u = 1))
    (hd : Pairwise fun i j => Disjoint (closedBand (p i) (q i) (r i)) (closedBand (p j) (q j) (r j)))
    (hr : ∀ i, 0 < r i) (hpq : ∀ i, p i ≠ q i)
    (s : ι → Bool) (hs : (strictChamber p q r s).Nonempty) {z : ℂ}
    (hz : z ∈ frontier (closure (strictChamber p q r s))) (x y : BandAttachment F)
    (hx : attachedBandMap F (fun j t u => (hF j t u).2) x = includeComplex z) :
    attachedBandMap F (fun j t u => (hF j t u).2) x =
      attachedBandMap F (fun j t u => (hF j t u).2) y ↔
        x = y ∨ ∃ (i : ι) (b : Bool),
          x = bandMiddleSource F i b (extremeLevel (hr i) (s i)) ∧
          y = bandMiddleSource F i (!b) (extremeLevel (hr i) (s i)) := by
  let hR (j : ι) (t : LevelInterval (r j)) (u : unitInterval) := (hF j t u).2
  change attachedBandMap F hR x = attachedBandMap F hR y ↔ _
  rw [attachedBandMap_fibre F hR hd]
  constructor
  · rintro (h | ⟨i, t, b, hx', hy'⟩)
    · exact Or.inl h
    · have he : (F i (t, bandMiddle)).val = z := OnePoint.coe_eq_coe.mp
        ((attachedBand_middle_image F hR i b t).symm.trans
          ((congrArg (attachedBandMap F hR) hx').symm.trans hx))
      have hz' : (F i (t, bandMiddle)).val ∈ frontier (closure (strictChamber p q r s)) := by
        rwa [he]
      have ht := middle_level_of_chamber_frontier F hF hd hr hpq s hs i t hz'
      subst t
      exact Or.inr ⟨i, b, hx', hy'⟩
  · rintro (h | ⟨i, b, hx', hy'⟩)
    · exact Or.inl h
    · exact Or.inr ⟨i, extremeLevel (hr i) (s i), b, hx', hy'⟩

end Bolza.CutMeshPlanarNormalChamberAttachmentFibres
