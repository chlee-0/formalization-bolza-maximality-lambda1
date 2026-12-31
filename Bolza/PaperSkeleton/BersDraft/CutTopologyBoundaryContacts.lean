/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.CutTopologyPolygonBoundary
import Bolza.ThinPartJunctionNormals
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.CutTopologyBoundaryContacts

open Set Topology Model Geodesics
open CutTopologyCuffAxes CutTopologyDirichletCuffs CutTopologyDirichletChambers
open CutTopologyPolygonBoundary CutTopologyFiniteBoundary
open ThinPartNativeDirichlet ThinPartNativeHalfspaces ThinPartCellRadial
open ThinPartCellSides ThinPartCellSegments ThinPartBisectorMeasure
open ThinPartJunctionNormals (weight weight_pos)
open MetricPants.LiftedSupports (orientedScore)
open HyperbolicPolygons.Lines HyperbolicPolygons.Hexagon
open ThinPartFermi (Plane)
open scoped UpperHalfPlane

variable {X : Surface} {c : Fin 3 → SimpleGeodesic X} {A : CuffAxes c} {x : ℍ}

/-- An affine supporting line through the relative interior of a segment
contains both endpoints if they lie in the corresponding closed half-plane. -/
theorem endpoints_on_support {a b d : ℝ} {u v w : Plane}
    (hu : 0 ≤ a * u.1 + b * u.2 + d) (hv : 0 ≤ a * v.1 + b * v.2 + d)
    (hw : w ∈ openSegment ℝ u v) (hzero : a * w.1 + b * w.2 + d = 0) :
    a * u.1 + b * u.2 + d = 0 ∧ a * v.1 + b * v.2 + d = 0 := by
  rw [openSegment_eq_image] at hw
  obtain ⟨t, ht, rfl⟩ := hw
  have hp : 0 < 1 - t := sub_pos.mpr ht.2
  have ht' : 0 < t := ht.1
  have he : (1 - t) * (a * u.1 + b * u.2 + d) + t * (a * v.1 + b * v.2 + d) = 0 := by
    convert hzero using 1
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring
  constructor
  · by_contra h
    exact (add_pos_of_pos_of_nonneg (mul_pos hp (lt_of_le_of_ne hu (Ne.symm h)))
      (mul_nonneg ht'.le hv)).ne' he
  · by_contra h
    exact (add_pos_of_nonneg_of_pos (mul_nonneg hp.le hu)
      (mul_pos ht' (lt_of_le_of_ne hv (Ne.symm h)))).ne' he

private theorem exists_cell_support {w : Plane} (hw : w ∈ frontier (coordinateCell X.group x)) :
    ∃ a b d : ℝ, (a ≠ 0 ∨ b ≠ 0) ∧ a * w.1 + b * w.2 + d = 0 ∧
      ∀ p ∈ coordinateCell X.group x, 0 ≤ a * p.1 + b * p.2 + d := by
  letI compactQuotient : CompactSpace (ThinPartEmbeddedCollar.Ambient X.group) :=
    X.quotient.symm.compactSpace
  rw [← coordinates_frontier_image] at hw
  obtain ⟨v, hv, rfl⟩ := hw
  obtain ⟨g, hg, hvg⟩ := (frontier_iff_overlap X.group X.disjoint x v).mp hv
  rw [cellOverlap_eq] at hvg
  let y := (g : ℍ ≃ᵢ ℍ) x
  let a := 2 * (y.im * x.re - x.im * y.re)
  let b := x.im - y.im
  let d := x.im * (y.re^2 + y.im^2) - y.im * (x.re^2 + x.im^2)
  have he (p : Plane) : a * p.1 + b * p.2 + d = -cut x y p := by
    unfold a b d cut
    ring
  have hz : a * (coordinates v).1 + b * (coordinates v).2 + d = 0 := by
    rw [he, (distance_eq_iff_cut v x y).mp hvg.2, neg_zero]
  have hpos : 0 < a * (coordinates x).1 + b * (coordinates x).2 + d := by
    rw [he]
    exact weight_pos x y (orbit_anchor_ne X.group X.disjoint x g hg)
  refine ⟨a, b, d, ?_, hz, ?_⟩
  · by_contra! hn
    simp only [hn.1, hn.2, zero_mul, zero_add] at hz hpos
    exact hpos.ne' hz
  · rintro _ ⟨p, hp, rfl⟩
    rw [he]
    exact neg_nonneg.mpr ((distance_le_iff_cut p x y).mp (hp g))

/-- Every point of the clipped frontier has a supporting line given by an
actual cuff score or an active Dirichlet bisector. -/
theorem exists_weakRegion_support {z : ℍ} (hz : z ∈ cellWithoutCuffs c x)
    {w : Plane} (hw : w ∈ frontier (weakRegion A x z)) :
    ∃ a b d : ℝ, (a ≠ 0 ∨ b ≠ 0) ∧ a * w.1 + b * w.2 + d = 0 ∧
      ∀ p ∈ weakRegion A x z, 0 ≤ a * p.1 + b * p.2 + d := by
  letI compactQuotient : CompactSpace (ThinPartEmbeddedCollar.Ambient X.group) :=
    X.quotient.symm.compactSpace
  letI finiteWalls : Finite (CellWall A x) := (dirichlet_meetingCuffs_finite A x).to_subtype
  have hc (p : CellWall A x) : Continuous (orientedScore z (wall p)) := by
    have hscore : Continuous (affineScore (wall p)) :=
      ((continuous_const.mul continuous_fst).add (continuous_const.mul continuous_snd)).sub continuous_const
    exact continuous_const.mul hscore
  have h := frontier_subset_active (coordinateCell_compact X.group x).isClosed
    (fun p : CellWall A x => orientedScore z (wall p)) hc hw
  rcases h with ⟨_, hK⟩ | hwall
  · obtain ⟨a, b, d, hn, he, hp⟩ := exists_cell_support (X := X) (x := x) hK
    exact ⟨a, b, d, hn, he, fun p hp' => hp p hp'.1⟩
  · obtain ⟨i, _, hzero⟩ := mem_iUnion.mp hwall
    let L := wall i
    let s := affineScore L (coordinates z)
    let a := s * (2 * L.outward.1)
    let b := s * (L.outward.2.1 - L.outward.2.2)
    let d := -(s * (L.outward.2.1 + L.outward.2.2))
    have he (p : Plane) : a * p.1 + b * p.2 + d = orientedScore z L p := by
      unfold a b d s orientedScore affineScore
      ring
    have hneq : s ≠ 0 := by
      intro hs
      have hz' := hz
      rw [cellWithoutCuffs_eq A x] at hz'
      exact hz'.2 (mem_iUnion.mpr ⟨i, (carrier_iff_equation L z).mpr hs⟩)
    have hpos : 0 < a * (coordinates z).1 + b * (coordinates z).2 + d := by
      rw [he]
      exact mul_self_pos.mpr hneq
    have hw0 : a * w.1 + b * w.2 + d = 0 := (he w).trans hzero
    refine ⟨a, b, d, ?_, hw0, ?_⟩
    · by_contra! hn
      simp only [hn.1, hn.2, zero_mul, zero_add] at hw0 hpos
      exact hpos.ne' hw0
    · intro p hp
      rw [he]
      exact mem_iInter.mp hp.2 i

end Bolza.PaperSkeleton.BersDraft.CutTopologyBoundaryContacts
