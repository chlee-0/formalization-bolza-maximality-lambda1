/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.CutMeshPlanarNormalOppositeSeamLifts
public import Bolza.CutMeshPlanarNormalBandSourceHausdorff
public import Bolza.CutMeshPlanarNormalChamberPatchPieces
public import Bolza.CutMeshPlanarNormalChamberRunPasting

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.CutMeshPlanarNormalChamberSeamReadout

open Set Metric Topology
open CutMeshPlanarNormalBandAttachment CutMeshPlanarNormalBandAttachmentFibres
open CutMeshPlanarNormalBandHalfPatches CutMeshPlanarNormalBandSourceHausdorff
open CutMeshPlanarNormalChamberAttachmentFibres CutMeshPlanarNormalChamberPatchPieces
open CutMeshPlanarNormalChamberRunPasting
open CutMeshPlanarNormalActualFrontierSubdivision
open CutMeshPlanarNormalChordLine CutMeshPlanarNormalDiskChambers CutMeshPlanarNormalLevelWindow
open CutMeshPlanarNormalFrontierArcOverlap CutMeshPlanarNormalFrontierSubdivision
open CutMeshPlanarNormalOppositeSeamLifts CutMeshPlanarNormalSphereCapInversion

variable {ι : Type} [Finite ι] {p q : ι → ℂ} {r : ι → ℝ}

/-- The chosen lift of a fine arc is determined by its geometric trace.
The middle seam marks occur only at subdivision endpoints. -/
theorem chamber_arc_lifts_unique
    (F : ∀ i, (LevelInterval (r i) × unitInterval) ≃ₜ ↥(closedBand (p i) (q i) (r i)))
    (hF : ∀ i t u, chordSide (p i) (q i) (F i (t, u)).val = t.val ∧
      ((F i (t, u)).val ∈ sphere (0 : ℂ) 1 ↔ u = 0 ∨ u = 1))
    (hd : Pairwise fun i j => Disjoint (closedBand (p i) (q i) (r i)) (closedBand (p j) (q j) (r j)))
    (hr : ∀ i, 0 < r i) (hpq : ∀ i, p i ≠ q i)
    (s : ι → Bool) (hs : (strictChamber p q r s).Nonempty)
    (A : FrontierSubdivision (closure (strictChamber p q r s)))
    (hmarks : chamberMiddleEnds F hr s ∩ frontier (closure (strictChamber p q r s)) ⊆ range A.mark)
    (j : Fin (A.length + 1)) (f g : unitInterval → BandAttachment F)
    (hf : Continuous f) (hg : Continuous g)
    (he : ∀ t, attachedBandMap F (fun k u v => (hF k u v).2) (f t) = includeComplex (A.arc j t))
    (hg' : ∀ t, attachedBandMap F (fun k u v => (hF k u v).2) (g t) = includeComplex (A.arc j t)) :
    f = g := by
  have h01 : (0 : unitInterval) ≠ 1 := fun h =>
    zero_ne_one (congrArg (fun u : unitInterval => u.val) h)
  have hden : Dense (Ioo (0 : unitInterval) 1) := by
    intro t
    rw [closure_Ioo h01]
    exact t.property
  apply band_lift_unique_of_dense_no_middle F (fun k u v => (hF k u v).2) hd hden f g hf hg
    (fun t _ => (he t).trans (hg' t).symm)
  intro t ht i l hh
  have htarget : A.arc j t = (F i (l, bandMiddle)).val :=
    OnePoint.coe_eq_coe.mp ((he t).symm.trans hh)
  have hfront : A.arc j t ∈ frontier (closure (strictChamber p q r s)) := by
    rw [← A.cover]
    exact mem_iUnion.mpr ⟨j, mem_range_self t⟩
  have hlevel := middle_level_of_chamber_frontier F hF hd hr hpq s hs i l (htarget ▸ hfront)
  have hmid : A.arc j t ∈ chamberMiddleEnds F hr s :=
    ⟨i, (congrArg (fun v => (F i (v, bandMiddle)).val) hlevel).symm.trans htarget.symm⟩
  exact Set.disjoint_left.mp (A.open_avoids_marks j) ⟨t, ht, rfl⟩ (hmarks ⟨hmid, hfront⟩)

/-- Read the endpoint labels for previously chosen lifts of distinct
subdivision arcs meeting at a middle seam. -/
theorem subdivision_lifts_at_middle
    (F : ∀ i, (LevelInterval (r i) × unitInterval) ≃ₜ ↥(closedBand (p i) (q i) (r i)))
    (hF : ∀ i t u, chordSide (p i) (q i) (F i (t, u)).val = t.val ∧
      ((F i (t, u)).val ∈ sphere (0 : ℂ) 1 ↔ u = 0 ∨ u = 1))
    (hd : Pairwise fun i j => Disjoint (closedBand (p i) (q i) (r i)) (closedBand (p j) (q j) (r j)))
    (hr : ∀ i, 0 < r i) (hpq : ∀ i, p i ≠ q i)
    (s : ι → Bool) (hs : (strictChamber p q r s).Nonempty)
    (A : FrontierSubdivision (closure (strictChamber p q r s)))
    (hmarks : chamberMiddleEnds F hr s ∩ frontier (closure (strictChamber p q r s)) ⊆ range A.mark)
    {j k : Fin (A.length + 1)} (hjk : j ≠ k) (i : ι)
    (hj : A.mark (finRotate (A.length + 1) j) = (F i (extremeLevel (hr i) (s i), bandMiddle)).val)
    (hk : A.mark k = (F i (extremeLevel (hr i) (s i), bandMiddle)).val)
    (b d : Option (ι × Bool))
    (hb : A.arc j '' Ioo (0 : unitInterval) 1 ⊆ frontierPiece F s b)
    (hD : A.arc k '' Ioo (0 : unitInterval) 1 ⊆ frontierPiece F s d)
    (f g : unitInterval → BandAttachment F) (hf : Continuous f) (hg : Continuous g)
    (he : ∀ t, attachedBandMap F (fun k u v => (hF k u v).2) (f t) = includeComplex (A.arc j t))
    (hg' : ∀ t, attachedBandMap F (fun k u v => (hF k u v).2) (g t) = includeComplex (A.arc k t)) :
    ∃ bit, f 1 = bandMiddleSource F i bit (extremeLevel (hr i) (s i)) ∧
      g 0 = bandMiddleSource F i (!bit) (extremeLevel (hr i) (s i)) := by
  let a := (A.arc j).cast rfl hj.symm
  let c := (A.arc k).cast hk.symm rfl
  have hdis : Disjoint (a '' Ioo (0 : unitInterval) 1) (range c) := by
    apply Set.disjoint_left.mpr
    intro z hz hz'
    have hza : z ∈ range (A.arc j) := by
      obtain ⟨u, _, rfl⟩ := hz
      exact mem_range_self u
    have hzb : z ∈ range (A.arc k) := hz'
    have h : z ∈ range (A.arc j) ∩ range (A.arc k) := ⟨hza, hzb⟩
    rw [arc_inter_eq A hjk] at h
    have hm : z ∈ range A.mark := by
      rcases mem_insert_iff.mp h.1 with he | he
      · exact ⟨j, he.symm⟩
      · exact ⟨_, (mem_singleton_iff.mp he).symm⟩
    exact Set.disjoint_left.mp (A.open_avoids_marks j) hz hm
  obtain ⟨bit, u, v, hu, hv, hu', hv', h₁, h₀⟩ :=
    exists_opposite_middle_arc_lifts F hF hd hr s i a c (A.arc_injective j) (A.arc_injective k)
      hdis b d hb hD
  have hfu := chamber_arc_lifts_unique F hF hd hr hpq s hs A hmarks j f u hf hu he hu'
  have hgv := chamber_arc_lifts_unique F hF hd hr hpq s hs A hmarks k g v hg hv hg' hv'
  exact ⟨bit, (congrFun hfu 1).trans h₁, (congrFun hgv 0).trans h₀⟩

/-- The actual transverse marks suffice to determine the two endpoint
labels of any two chosen fine lifts at the middle seam. -/
theorem marked_subdivision_lifts_at_middle
    (F : ∀ i, (LevelInterval (r i) × unitInterval) ≃ₜ ↥(closedBand (p i) (q i) (r i)))
    (hF : ∀ i t u, chordSide (p i) (q i) (F i (t, u)).val = t.val ∧
      ((F i (t, u)).val ∈ sphere (0 : ℂ) 1 ↔ u = 0 ∨ u = 1))
    (hd : Pairwise fun i j => Disjoint (closedBand (p i) (q i) (r i)) (closedBand (p j) (q j) (r j)))
    (hr : ∀ i, 0 < r i) (hpq : ∀ i, p i ≠ q i)
    (s : ι → Bool) (hs : (strictChamber p q r s).Nonempty)
    (A : FrontierSubdivision (closure (strictChamber p q r s)))
    (hmarks : range (fun z : ι × Bool × Fin 3 =>
        (F z.1 (extremeLevel (hr z.1) z.2.1, transverseMarks z.2.2)).val) ∩
      frontier (closure (strictChamber p q r s)) ⊆ range A.mark)
    {j k : Fin (A.length + 1)} (hjk : j ≠ k) (i : ι)
    (hj : A.mark (finRotate (A.length + 1) j) = (F i (extremeLevel (hr i) (s i), bandMiddle)).val)
    (hk : A.mark k = (F i (extremeLevel (hr i) (s i), bandMiddle)).val)
    (f g : unitInterval → BandAttachment F) (hf : Continuous f) (hg : Continuous g)
    (he : ∀ t, attachedBandMap F (fun k u v => (hF k u v).2) (f t) = includeComplex (A.arc j t))
    (hg' : ∀ t, attachedBandMap F (fun k u v => (hF k u v).2) (g t) = includeComplex (A.arc k t)) :
    ∃ bit, f 1 = bandMiddleSource F i bit (extremeLevel (hr i) (s i)) ∧
      g 0 = bandMiddleSource F i (!bit) (extremeLevel (hr i) (s i)) := by
  have hmid : chamberMiddleEnds F hr s ∩ frontier (closure (strictChamber p q r s)) ⊆
      range A.mark := by
    rintro _ ⟨⟨l, rfl⟩, hl⟩
    exact hmarks ⟨⟨(l, s l, 1), rfl⟩, hl⟩
  have hpiece (l : Fin (A.length + 1)) :
      ∃ b, A.arc l '' Ioo (0 : unitInterval) 1 ⊆ frontierPiece F s b :=
    exists_open_arc_piece A (frontierPiece F s) (frontierPiece_closed F s)
      (frontierPiece_cover F s hr hpq hs)
      (fun b d hbd z hz => hmarks ⟨frontierPiece_inter_marks F s hr hF hd hbd hz.2, hz.1⟩) l
  obtain ⟨b, hb⟩ := hpiece j
  obtain ⟨d, hD⟩ := hpiece k
  exact subdivision_lifts_at_middle F hF hd hr hpq s hs A hmid hjk i hj hk b d hb hD f g hf hg he hg'

end Bolza.CutMeshPlanarNormalChamberSeamReadout
