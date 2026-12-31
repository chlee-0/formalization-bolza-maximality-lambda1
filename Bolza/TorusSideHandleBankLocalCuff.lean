/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.TorusSideHandleIndexedBankScore
public import Bolza.PaperSkeleton.BersDraft.CutMeshExistLocalCuffLine
import Bolza.ThinPartCellRadial
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

@[expose] public section
set_option autoImplicit false

namespace Bolza.TorusSideHandleBankLocalCuff

open Set Metric Filter Topology PaperSkeleton.Model PaperSkeleton.Geodesics
open PaperSkeleton.BersDraft.CutMeshTriangleBoundary
open PaperSkeleton.BersDraft.CutMeshExistLocalCuffLine
open PaperSkeleton.BersDraft.CutMeshExistSlotHeight PaperSkeleton.BersDraft.CutMeshExistSlotHalves
open PaperSkeleton.BersDraft.CutTopologyHalfPatches (signedValue)
open HyperbolicPolygons.Lines HyperbolicPolygons.Hexagon
open ThinPartNativeHalfspaces ThinPartCellRadial ThinPartFanMeasure ThinPartFanTriangles
open ThinPartFermi (Plane)
open TorusTwoHoledCutIndexedCore TorusTwoHoledCutSignedExtension
open TorusSideHandleIndexedBankScore TorusSideHandleBankEdgeHeight
open scoped UpperHalfPlane

variable {X : Surface} {n : ℕ} {c : Fin n → SimpleGeodesic X}

/-- A local cuff line through an open point of a closed lifted cuff
segment is the supporting line of that segment. -/
theorem local_cuff_line_contains_endpoints (ξ : SimpleGeodesic X) {x y w : ℍ}
    (hw : w ∈ openSpoke x y) (hproj : MapsTo X.projection (spoke x y) (range ξ.path))
    (L : GeodesicLine) {r : ℝ} (hr : 0 < r)
    (hline : ∀ u ∈ ball w r, X.projection u ∈ range ξ.path ↔ u ∈ L.carrier) :
    x ∈ L.carrier ∧ y ∈ L.carrier := by
  let F (t : ℝ) : Plane := (1 - t) • coordinates x + t • coordinates y
  have hF : Continuous F :=
    ((continuous_const.sub continuous_id).smul continuous_const).add (continuous_id.smul continuous_const)
  change coordinates w ∈ openSegment ℝ (coordinates x) (coordinates y) at hw
  rw [openSegment_eq_image] at hw
  obtain ⟨a, ha, hwa⟩ := hw
  change F a = coordinates w at hwa
  let U := Ioo (0 : ℝ) 1 ∩ F ⁻¹' (coordinates '' ball w r)
  have hU : IsOpen U := isOpen_Ioo.inter ((coordinates_openMap _ isOpen_ball).preimage hF)
  have haU : a ∈ U := ⟨ha, w, mem_ball_self hr, hwa.symm⟩
  obtain ⟨ε, hε, hnear⟩ := Metric.isOpen_iff.mp hU a haU
  let b := a + ε / 2
  have hb : b ∈ U := by
    apply hnear
    rw [mem_ball, Real.dist_eq, show b - a = ε / 2 by dsimp [b]; ring, abs_of_pos (half_pos hε)]
    exact half_lt_self hε
  have hzero (t : ℝ) (ht : t ∈ U) :
      (1 - t) * affineScore L (coordinates x) + t * affineScore L (coordinates y) = 0 := by
    obtain ⟨u, hu, he⟩ := ht.2
    have huS : u ∈ spoke x y := by
      apply (spoke_mem_iff _ _ _).mpr
      rw [segment_eq_image]
      exact ⟨t, ⟨ht.1.1.le, ht.1.2.le⟩, he.symm⟩
    rw [← score_affine_two L (coordinates x) (coordinates y) t, show (1 - t) • coordinates x + t • coordinates y = coordinates u from he.symm]
    exact (carrier_iff_equation L u).mp ((hline u hu).mp (hproj huS))
  have ha0 := hzero a haU
  have hb0 := hzero b hb
  have hdiff : (b - a) * (affineScore L (coordinates y) - affineScore L (coordinates x)) = 0 := by
    linear_combination hb0 - ha0
  have hba : b - a ≠ 0 := by dsimp [b]; linarith only [hε]
  have he := sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left hba)
  have hx0 : affineScore L (coordinates x) = 0 := by
    rw [he] at ha0
    linear_combination ha0
  exact ⟨(carrier_iff_equation L x).mpr hx0, (carrier_iff_equation L y).mpr (he.trans hx0)⟩

/-- An actual lifted cuff segment supplies the inward half-plane of
the bank slot count for any number of indexed cuffs. -/
theorem exists_indexed_native_bank_half (A : Collars c) (q : Fin n × Bool)
    {x y w : ℍ} (hne : x ≠ y) (hw : w ∈ openSpoke x y)
    (hproj : MapsTo X.projection (spoke x y) (range (c q.1).path)) :
    ∃ b : Bool, ∀ᶠ u in 𝓝 w, ∀ h : X.projection u ∈ A.tube q.1,
      0 ≤ signedValue q.2 (radius A q.1 ⟨X.projection u, h⟩) →
        u ∈ closedHalf (edgeHeight x y ∘ coordinates) b := by
  have hwS := ((openSpoke_eq_sdiff hne).le hw).1
  have hz := hproj hwS
  obtain ⟨L, r, hr, _, hline⟩ := exists_local_cuff_line (c q.1) w hz
  obtain ⟨hx, hy⟩ := local_cuff_line_contains_endpoints (c q.1) hw hproj L hr hline
  obtain ⟨d, hd, hsign⟩ := indexed_radius_sign_of_local_cuff A q L w hz hr hline
  obtain ⟨b, hb⟩ := exists_edgeHeight_half_of_signed_score L hne hx hy hd
  exact ⟨b, hsign.mono fun u hu h hs => (hb u).mp ((hu h).mp hs)⟩

end Bolza.TorusSideHandleBankLocalCuff
