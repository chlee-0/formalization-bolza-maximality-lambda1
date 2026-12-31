/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientSegmentVariation
public import Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientSegmentCover
import Bolza.PaperSkeleton.ClosedGeodesicsLoops
import Bolza.PaperSkeleton.ClosedGeodesicsVertical
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientCenterLift

open PaperSkeleton.Model HyperellipticQuotientMetric HyperellipticQuotientSegment
open HyperellipticQuotientSegmentVariation HyperellipticQuotientSegmentCover
open PaperSkeleton.ClosedGeodesicsLoops PaperSkeleton.ClosedGeodesicsVertical ThinPartFermi
open ThinPartEmbeddedCollar
open Set
open scoped UpperHalfPlane ENNReal

private theorem lift_endpoint_sum_le (G : C(unitInterval, ℍ)) (t : unitInterval)
    {L : ℝ} (hL : 0 ≤ L) (hv : eVariationOn G univ ≤ ENNReal.ofReal L) :
    dist (G 0) (G t) + dist (G t) (G 1) ≤ L := by
  have hI : Icc (0 : unitInterval) 1 = univ := Set.eq_univ_of_forall fun x => x.property
  have hadd := eVariationOn.Icc_add_Icc G (s := univ)
    (a := 0) (b := t) (c := 1) t.property.1 t.property.2 (mem_univ t)
  simp only [univ_inter, hI] at hadd
  have he₀ : edist (G 0) (G t) ≤ eVariationOn G (Icc (0 : unitInterval) t) :=
    eVariationOn.edist_le G ⟨le_rfl, t.property.1⟩ ⟨t.property.1, le_rfl⟩
  have he₁ : edist (G t) (G 1) ≤ eVariationOn G (Icc t (1 : unitInterval)) :=
    eVariationOn.edist_le G ⟨le_rfl, t.property.2⟩ ⟨t.property.2, le_rfl⟩
  have he := (add_le_add he₀ he₁).trans (hadd.le.trans hv)
  rw [edist_dist, edist_dist, ← ENNReal.ofReal_add dist_nonneg dist_nonneg] at he
  exact (ENNReal.ofReal_le_ofReal_iff hL).mp he

theorem lift_endpoint_distances {X : Surface} {a b : X.carrier} (S : MinimizingSegment X a b)
    (G : C(unitInterval, ℍ)) (hG : ∀ t, X.projection (G t) = S.path t)
    (t : unitInterval) :
    letI := intrinsicFiniteMetric X
    dist (G 0) (G t) = dist a b * (t : ℝ) ∧
      dist (G t) (G 1) = dist a b * (1 - (t : ℝ)) := by
  letI := intrinsicFiniteMetric X
  have h₀ := projection_dist_le X (G 0) (G t)
  rw [hG 0, hG t, S.path.source, dist_from_start S] at h₀
  have h₁ := projection_dist_le X (G t) (G 1)
  rw [hG t, hG 1, S.path.target, dist_to_end S] at h₁
  have hsum := lift_endpoint_sum_le G t dist_nonneg (segment_lift_variation_le S G hG)
  exact ⟨le_antisymm (by nlinarith only [h₁, hsum]) h₀,
    le_antisymm (by nlinarith only [h₀, hsum]) h₁⟩

private theorem normalized_lift_eq {X : Surface} {a b : X.carrier}
    (S : MinimizingSegment X a b) (hab : a ≠ b) (G : C(unitInterval, ℍ))
    (hG : ∀ t, X.projection (G t) = S.path t) :
    letI := intrinsicFiniteMetric X
    ∃ e : ℍ ≃ᵢ ℍ, ∀ t : unitInterval, G t = e (lift 1 (0, dist a b * (t : ℝ))) := by
  letI := intrinsicFiniteMetric X
  let L := dist a b
  let V (s : ℝ) : ℍ := lift 1 (0, s)
  have hL : 0 < L := dist_pos.mpr hab
  have hdist (r s : ℝ) : dist (V r) (V s) = |r - s| := by
    simpa only [V, one_mul] using (axis_distance 1 r s)
  have hd : dist (G 0) (G 1) = L := by
    have he := (lift_endpoint_distances S G hG 1).1
    change dist (G 0) (G 1) = L * 1 at he
    rwa [mul_one] at he
  obtain ⟨e, he₀, he₁⟩ := pair_normalization 1 L one_pos hL (G 0) (G 1)
    (by rwa [one_mul])
  refine ⟨e, fun t => ?_⟩
  have him : (V 0).im ≠ (V L).im := by
    have he0 := (vertical_coordinates 1 0).2
    have heL := (vertical_coordinates 1 L).2
    change (V 0).im = Real.exp (1 * 0) at he0
    change (V L).im = Real.exp (1 * L) at heL
    rw [he0, heL]
    simpa only [one_mul] using (fun h : Real.exp 0 = Real.exp L =>
      hL.ne' (Real.exp_injective h).symm)
  have h0 : dist (e.symm (G t)) (V 0) = dist (V (L * (t : ℝ))) (V 0) := by
    rw [← e.dist_eq (e.symm (G t)) (V 0), e.apply_symm_apply, he₀, dist_comm (G t) (G 0),
      (lift_endpoint_distances S G hG t).1, hdist, sub_zero,
      abs_of_nonneg (mul_nonneg hL.le t.property.1)]
  have h1 : dist (e.symm (G t)) (V L) = dist (V (L * (t : ℝ))) (V L) := by
    have hsub : L * (t : ℝ) - L ≤ 0 := by
      apply sub_nonpos.mpr
      simpa only [mul_one] using mul_le_mul_of_nonneg_left t.property.2 hL.le
    rw [← e.dist_eq (e.symm (G t)) (V L), e.apply_symm_apply, he₁,
      (lift_endpoint_distances S G hG t).2, hdist, abs_of_nonpos hsub]
    change L * (1 - (t : ℝ)) = -(L * (t : ℝ) - L)
    ring
  have he := eq_of_two_vertical_distances (V 0) (V L) (e.symm (G t)) (V (L * (t : ℝ)))
    (vertical_coordinates 1 0).1 (vertical_coordinates 1 L).1
    (vertical_coordinates 1 (L * (t : ℝ))).1 him h0 h1
  exact (e.apply_symm_apply (G t)).symm.trans (congrArg e he)

/-- Every minimizing segment can be developed on a centered unit-speed
line over a prescribed lift of any of its points. -/
theorem exists_centered_segment_line {X : Surface} {a b : X.carrier}
    (S : MinimizingSegment X a b) (hab : a ≠ b) (t : unitInterval) (z : ℍ)
    (hz : X.projection z = S.path t) :
    letI := intrinsicFiniteMetric X
    ∃ H : ℝ → ℍ, Isometry H ∧ H 0 = z ∧
      ∀ u : unitInterval, S.path u = X.projection (H (dist a b * ((u : ℝ) - t))) := by
  letI := intrinsicFiniteMetric X
  obtain ⟨a₀, ha₀⟩ := projection_surjective X a
  let cov := projection_covering X
  have ha : S.path 0 = X.projection a₀ := S.path.source.trans ha₀.symm
  let F := cov.liftPath S.path.toContinuousMap a₀ ha
  have hF (u : unitInterval) : X.projection (F u) = S.path u :=
    congrFun (cov.liftPath_lifts S.path.toContinuousMap a₀ ha) u
  have hsame : ambientProjection X.group (F t) = ambientProjection X.group z := by
    apply X.quotient.injective
    rw [X.projection_eq, X.projection_eq, hF, hz]
  obtain ⟨g, hg⟩ := (ambientProjection_eq_iff X.group (F t) z).mp hsame
  let G : C(unitInterval, ℍ) :=
    ⟨fun u => (g : ℍ ≃ᵢ ℍ) (F u), (g : ℍ ≃ᵢ ℍ).continuous.comp F.continuous⟩
  have hGt : G t = z := hg
  have hproj (u : unitInterval) : X.projection (G u) = S.path u :=
    (projection_invariant X g (F u)).trans (hF u)
  obtain ⟨e, he⟩ := normalized_lift_eq S hab G hproj
  let H (s : ℝ) := e (lift 1 (0, dist a b * (t : ℝ) + s))
  have hH : Isometry H := by
    apply Isometry.of_dist_eq
    intro s r
    dsimp only [H]
    rw [e.dist_eq, axis_distance, one_mul, Real.dist_eq]
    congr 1
    ring
  refine ⟨H, hH, ?_, fun u => ?_⟩
  · simpa only [H, add_zero, he t] using hGt
  · rw [← hproj u, he u]
    change X.projection (e (lift 1 (0, dist a b * (u : ℝ)))) =
      X.projection (e (lift 1 (0, dist a b * (t : ℝ) + dist a b * ((u : ℝ) - t))))
    rw [show dist a b * (t : ℝ) + dist a b * ((u : ℝ) - t) = dist a b * (u : ℝ) by ring]

end Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientCenterLift
