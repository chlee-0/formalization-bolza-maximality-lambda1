/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.CutMeshPlanarNormalBandPatchMap
public import Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsArcAttachment

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.CutMeshPlanarNormalBandAttachment

open Set Metric
open PaperSkeleton.BersDraft.HyperellipticQuotientSphereTwoCells (Disk)
open PaperSkeleton.BersDraft.CutMeshEqualityPantsArcAttachment (ArcAttachment attachRelation leftPoint rightPoint)
open CutMeshPlanarNormalBandPatchMap CutMeshPlanarNormalBandHalfPatches
open CutMeshPlanarNormalDiskChambers CutMeshPlanarNormalLevelWindow
open CutMeshPlanarNormalSphereDisks CutMeshPlanarNormalSphereCapInversion

variable {ι : Type} {p q : ι → ℂ} {w : ι → ℝ}

/-- Individual copies of the two rectangles over each forest band. -/
abbrev BandPatches (w : ι → ℝ) :=
  Σ i, Bool × (LevelInterval (w i) × unitInterval)

abbrev BandSides (w : ι → ℝ) := Σ i, Bool × LevelInterval (w i)

def outerSide (x : BandSides w) : BandPatches w :=
  ⟨x.1, x.2.1, x.2.2, 0⟩

variable (F : ∀ i, (LevelInterval (w i) × unitInterval) ≃ₜ ↥(closedBand (p i) (q i) (w i)))

/-- Both copies use their own original round-rim attachment points. -/
def bandPatchPoint (x : BandPatches w) : Disk :=
  halfBandDisk (F x.1) x.2.1 x.2.2

abbrev BandAttachment := ArcAttachment (bandPatchPoint F ∘ outerSide) (outerSide (w := w))

/-- The outer attachment has no sewing at positive depth. -/
theorem bandAttachment_off_outer_injective (x y : BandPatches w)
    (hx : x.2.2.2 ≠ 0) (hy : y.2.2.2 ≠ 0)
    (he : (rightPoint _ _ x : BandAttachment F) = rightPoint _ _ y) : x = y := by
  classical
  let tag (z : Disk ⊕ BandPatches w) : Option (BandPatches w) :=
    z.elim (fun _ => none) (fun z => if z.2.2.2 = 0 then none else some z)
  let tagQuot : BandAttachment F → Option (BandPatches w) := Quot.lift tag (by
    intro a b h
    obtain ⟨s, rfl, rfl⟩ := h
    change none = (if (0 : unitInterval) = 0 then none else some (outerSide s))
    rw [if_pos rfl])
  have ht := congrArg tagQuot he
  change (if x.2.2.2 = 0 then none else some x) = (if y.2.2.2 = 0 then none else some y) at ht
  rw [if_neg hx, if_neg hy] at ht
  exact Option.some.inj ht

variable (hF : ∀ i t u, (F i (t, u)).val ∈ sphere (0 : ℂ) 1 ↔ u = 0 ∨ u = 1)

/-- Attach all half-bands along their original rim sides. The two
depth-one seams are still distinct in this source attachment. -/
def attachedBandMap : BandAttachment F → OnePoint ℂ :=
  Quot.lift (Sum.elim roundSphereBack (roundSphereFront ∘ bandPatchPoint F))
    (by
      intro x y h
      obtain ⟨s, rfl, rfl⟩ := h
      exact ((halfBand_back_fibre (F s.1) (hF s.1) s.2.1 (s.2.2, 0) _).mpr ⟨rfl, rfl⟩).symm)

theorem attachedBandMap_continuous : Continuous (attachedBandMap F hF) := by
  unfold attachedBandMap
  apply continuous_quot_lift
  refine round_back_continuous.sumElim (round_front_continuous.comp ?_)
  exact continuous_sigma_iff.mpr fun i =>
    continuous_prod_of_discrete_left.mpr fun b => halfBandDisk_continuous (F i) b

/-- Over the back disk the band attachment identifies exactly the
already glued outer side. -/
theorem attachedBand_back_fibre (x : BandPatches w) (y : Disk) :
    attachedBandMap F hF (rightPoint _ _ x) = attachedBandMap F hF (leftPoint _ _ y) ↔
      x.2.2.2 = 0 ∧ y = bandPatchPoint F x :=
  halfBand_back_fibre (F x.1) (hF x.1) x.2.1 x.2.2 y

theorem attachedBand_same_fibre (i : ι) (b c : Bool)
    (x y : LevelInterval (w i) × unitInterval) :
    attachedBandMap F hF (rightPoint _ _ ⟨i, b, x⟩) =
      attachedBandMap F hF (rightPoint _ _ ⟨i, c, y⟩) ↔
      x.1 = y.1 ∧ ((b = c ∧ x.2 = y.2) ∨ (x.2 = 1 ∧ y.2 = 1)) :=
  round_front_injective.eq_iff.trans (halfBandDisk_fibre (F i) b c x y)

theorem attachedBand_distinct_fibres
    (hd : Pairwise fun i j => Disjoint (closedBand (p i) (q i) (w i)) (closedBand (p j) (q j) (w j)))
    (x y : BandPatches w) (hxy : x.1 ≠ y.1) :
    attachedBandMap F hF (rightPoint _ _ x) ≠ attachedBandMap F hF (rightPoint _ _ y) := by
  intro h
  have he : bandPatchPoint F x = bandPatchPoint F y := round_front_injective h
  have hx : (bandPatchPoint F x).val ∈ closedBand (p x.1) (q x.1) (w x.1) :=
    (F x.1 (x.2.2.1, CutMeshPlanarNormalBandDepth.bandDepth x.2.1 x.2.2.2)).property
  have hy : (bandPatchPoint F y).val ∈ closedBand (p y.1) (q y.1) (w y.1) :=
    (F y.1 (y.2.2.1, CutMeshPlanarNormalBandDepth.bandDepth y.2.1 y.2.2.2)).property
  rw [← congrArg (fun z : Disk => z.val) he] at hy
  exact Set.disjoint_left.mp (hd hxy) hx hy

theorem attachedBand_range :
    range (attachedBandMap F hF) =
      range roundSphereBack ∪ includeComplex '' (⋃ i, closedBand (p i) (q i) (w i)) := by
  ext z
  constructor
  · rintro ⟨a, rfl⟩
    refine Quot.inductionOn a ?_
    intro x
    cases x with
    | inl y => exact Or.inl ⟨y, rfl⟩
    | inr y => exact Or.inr ⟨(bandPatchPoint F y).val, mem_iUnion.mpr
        ⟨y.1, (F y.1 (y.2.2.1, CutMeshPlanarNormalBandDepth.bandDepth y.2.1 y.2.2.2)).property⟩, rfl⟩
  · rintro (⟨y, rfl⟩ | ⟨y, hy, rfl⟩)
    · exact ⟨leftPoint _ _ y, rfl⟩
    · obtain ⟨i, hi⟩ := mem_iUnion.mp hy
      rw [← (halfBand_cover_and_seam (F i)).1] at hi
      rcases hi with h | h
      · rw [← halfBandDisk_range (F i) false] at h
        obtain ⟨x, hx⟩ := h
        exact ⟨rightPoint _ _ ⟨i, false, x⟩, congrArg includeComplex hx⟩
      · rw [← halfBandDisk_range (F i) true] at h
        obtain ⟨x, hx⟩ := h
        exact ⟨rightPoint _ _ ⟨i, true, x⟩, congrArg includeComplex hx⟩

end Bolza.CutMeshPlanarNormalBandAttachment
