/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.G4AmbientBridgeNestedRims
public import Bolza.G4AmbientBridgeRadialCut
import Bolza.G4AnnularRemainderPlanarSewing
import Bolza.HyperellipticQuotientEdgeCapRoundModelHulls

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.G4AmbientBridgePlanarAnnulus

open Set Metric TauCeti
open Bolza.G4AmbientBridgePolar
open Bolza.PeakTriple.AnnularCut
open Bolza.PeakTriple.AnnularHull (closedAnnulus)
open Bolza.PaperSkeleton.MetricPants.PlanarCrosscutExhaustion.Domain (inside inside_open)
open Bolza.HyperellipticQuotientEdgeCapRoundModelHulls (inside_round_rim)

private theorem annulus_frontier {J : Set ℂ} (hJ : IsJordanCurve J)
    (hD : closedBall (0 : ℂ) 1 ⊆ inside J) :
    frontier (filledHull J \ ball (0 : ℂ) 1) = J ∪ sphere (0 : ℂ) 1 := by
  have hF : IsClosed (filledHull J) := hJ.isClosed.isClosed_filledHull
  have hI : interior (filledHull J) = inside J := by
    have he := hJ.frontier_filledHull
    rw [hF.frontier_eq] at he
    ext w
    constructor
    · intro hw
      refine ⟨interior_subset hw, fun hj => ?_⟩
      have hj' : w ∈ filledHull J \ interior (filledHull J) := he.symm ▸ hj
      exact hj'.2 hw
    · intro hw
      by_contra hn
      exact hw.2 (he ▸ (show w ∈ filledHull J \ interior (filledHull J) from ⟨hw.1, hn⟩))
  have hB : closure (ball (0 : ℂ) 1) = closedBall 0 1 := closure_ball _ one_ne_zero
  have hC : IsClosed (filledHull J \ ball (0 : ℂ) 1) := hF.sdiff isOpen_ball
  have hInt : interior (filledHull J \ ball (0 : ℂ) 1) = inside J \ closedBall 0 1 := by
    rw [Set.sdiff_eq, interior_inter, hI, interior_compl, hB, ← Set.sdiff_eq]
  rw [hC.frontier_eq, hInt]
  ext w
  constructor
  · rintro ⟨⟨hw, hwB⟩, hnot⟩
    by_cases hwJ : w ∈ J
    · exact Or.inl hwJ
    · have hwD : w ∈ closedBall (0 : ℂ) 1 := by
        by_contra h
        exact hnot ⟨⟨hw, hwJ⟩, h⟩
      exact Or.inr (mem_sphere_zero_iff_norm.mpr
        (le_antisymm (mem_closedBall_zero_iff.mp hwD) (le_of_not_gt (fun h => hwB (mem_ball_zero_iff.mpr h)))))
  · rintro (hw | hw)
    · refine ⟨⟨subset_filledHull hw, fun h => (hD (ball_subset_closedBall h)).2 hw⟩, fun h => h.1.2 hw⟩
    · have hwD := sphere_subset_closedBall hw
      refine ⟨⟨(hD hwD).1, ?_⟩, fun h => h.2 hwD⟩
      intro hb
      exact (mem_ball_zero_iff.mp hb).ne (mem_sphere_zero_iff_norm.mp hw)

/-- Construct the compact planar annulus between the two actual traces
by sewing the disk sectors of the radial cut. -/
theorem exists_planar_annulus {z : ℝ × UnitAddCircle} (Q : Path z z)
    (hq : InjOn Q {t : unitInterval | (t : ℝ) < 1})
    (he : ¬ Q.Homotopic (Path.refl z))
    (hd : Disjoint (range Q) ({0} ×ˢ (univ : Set UnitAddCircle))) :
    ∃ (E : (ℝ × UnitAddCircle) ≃ₜ PuncturedPlane) (A : Set ℂ),
      IsCompact A ∧ A ⊆ ({0} : Set ℂ)ᶜ ∧
      frontier A = (Subtype.val ∘ E) '' range Q ∪
        (Subtype.val ∘ E) '' ({0} ×ˢ (univ : Set UnitAddCircle)) ∧
      Nonempty (unitInterval × UnitAddCircle ≃ₜ A) := by
  obtain ⟨E, hJ, hD, hcore⟩ := G4AmbientBridgeNestedRims.exists_nested_planar_rims Q hq he hd
  let J := (Subtype.val ∘ E) '' range Q
  obtain ⟨P, hPO, hPI⟩ := G4AmbientBridgeRadialCut.exists_round_cut hJ hD
  have hPA : closedAnnulus P = filledHull J \ ball (0 : ℂ) 1 := by
    unfold closedAnnulus
    have hJ' : IsJordanCurve (sphere (0 : ℂ) 1) := by
      rw [← hPI]
      exact P.innerArcs.isJordanCurve
    rw [hPO, hPI, inside_round_rim zero_lt_one hJ']
  let A := filledHull J \ ball (0 : ℂ) 1
  have hA : IsCompact A := (Metric.isCompact_of_isClosed_isBounded
    hJ.isClosed.isClosed_filledHull (isBounded_filledHull.mpr hJ.isCompact.isBounded)).inter_right
      isOpen_ball.isClosed_compl
  obtain ⟨F⟩ := G4AnnularRemainderPlanarSewing.planar_annulus_of_cut P
  refine ⟨E, A, hA, ?_, ?_, ⟨F.trans (Homeomorph.setCongr hPA)⟩⟩
  · intro w hw h
    have hw₀ : w = 0 := mem_singleton_iff.mp h
    exact hw.2 (by rw [hw₀]; exact mem_ball_self zero_lt_one)
  · rw [hcore]
    exact annulus_frontier hJ hD

end Bolza.G4AmbientBridgePlanarAnnulus
