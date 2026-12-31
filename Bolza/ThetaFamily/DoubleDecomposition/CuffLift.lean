/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.ClosedGeodesicsLoops
public import Bolza.PaperSkeleton.ClosedGeodesicsStraight
public import Bolza.ThinPartClosedLoops

@[expose] public section
noncomputable section

namespace Bolza.ThetaFamily.DoubleDecomposition.CuffLift

open scoped UpperHalfPlane unitInterval ENNReal
open Set Metric Topology
open PaperSkeleton.Model PaperSkeleton.ClosedGeodesics
open PaperSkeleton.ClosedGeodesicsLoops PaperSkeleton.ClosedGeodesicsStraight
open ThinPartFermi ThinPartEmbeddedCollar ThinPartMinimizingAxis

/-- Exact speed on each small ball pulls back to the same speed on a
continuous lift of the parametrized line. -/
theorem lifted_speed (X : Surface) (f : ℝ → X.carrier) (G : C(ℝ, ℍ))
    (hG : X.projection ∘ G = f) (L : ℝ) (hL : 0 < L)
    (hspeed : ∀ s, ∃ r > 0, ∀ t u : ℝ, |t - s| < r → |u - s| < r →
      @edist X.carrier (intrinsicPseudoMetric X).toEDist (f t) (f u) =
        ENNReal.ofReal (L * |t - u|)) :
    ∀ t u : ℝ, dist (G t) (G u) = L * |t - u| := by
  have hloc (s : ℝ) : ∃ r > 0, ∀ t ∈ ball s r, ∀ u ∈ ball s r,
      dist (G t) (G u) = L * |t - u| := by
    obtain ⟨R, hR, hlocal⟩ := projection_local_distance X (G s)
    obtain ⟨r, hr, hf⟩ := hspeed s
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp
      (G.continuous.continuousAt.preimage_mem_nhds (ball_mem_nhds (G s) hR))
    refine ⟨min r δ, lt_min hr hδ, fun t ht u hu => ?_⟩
    have ht' := lt_min_iff.mp (mem_ball.mp ht)
    have hu' := lt_min_iff.mp (mem_ball.mp hu)
    let d := @edist X.carrier (intrinsicPseudoMetric X).toEDist
    have he : ENNReal.ofReal (dist (G t) (G u)) = ENNReal.ofReal (L * |t - u|) := calc
      _ = edist (G t) (G u) := (edist_dist _ _).symm
      _ = d (X.projection (G t)) (X.projection (G u)) :=
        (hlocal _ (hball ht'.2) _ (hball hu'.2)).symm
      _ = d (f t) (f u) := congrArg₂ d (congrFun hG t) (congrFun hG u)
      _ = _ := hf t u (by simpa only [Real.dist_eq] using ht'.1)
        (by simpa only [Real.dist_eq] using hu'.1)
    simpa only [ENNReal.toReal_ofReal dist_nonneg,
      ENNReal.toReal_ofReal (mul_nonneg hL.le (abs_nonneg _))] using
        congrArg ENNReal.toReal he
  obtain ⟨e, he⟩ := straight_line L hL G hloc
  intro t u
  rw [he, he, e.dist_eq, axis_distance, abs_mul, abs_of_pos hL]

private theorem interval_variation (G : ℝ → ℍ) (L : ℝ) (hL : 0 < L)
    (hG : ∀ t u : ℝ, dist (G t) (G u) = L * |t - u|) :
    eVariationOn (fun t : unitInterval => G (t : ℝ)) univ = ENNReal.ofReal L := by
  let K : NNReal := ⟨L, hL.le⟩
  have hl : LipschitzWith K G := LipschitzWith.of_dist_le_mul fun s t => by
    rw [hG, Real.dist_eq]
    exact le_rfl
  have hI : eVariationOn G (Icc (0 : ℝ) 1) ≤ ENNReal.ofReal L := by
    calc
      _ ≤ (K : ℝ≥0∞) * eVariationOn id (Icc (0 : ℝ) 1) :=
        hl.lipschitzOnWith.comp_eVariationOn_le (mapsTo_id _)
      _ = _ := by
        simp only [eVariationOn_id_Icc, sub_zero, ENNReal.ofReal_one, mul_one]
        exact (show ENNReal.ofReal (K : ℝ) = (K : ℝ≥0∞) from ENNReal.ofReal_coe_nnreal).symm
  apply le_antisymm
  · exact (eVariationOn.comp_le_of_monotoneOn (s := Icc (0 : ℝ) 1)
      (t := univ) G (fun t : unitInterval => (t : ℝ))
      (fun _ _ _ _ h => h) (fun s _ => s.property)).trans hI
  · have h := eVariationOn.edist_le (fun t : unitInterval => G (t : ℝ))
      (mem_univ (0 : unitInterval)) (mem_univ (1 : unitInterval))
    change edist (G 0) (G 1) ≤ _ at h
    rwa [edist_dist, hG, zero_sub, abs_neg, abs_one, mul_one] at h

/-- A period with positive exact local speed has the prescribed variation
and is essential because its straight native lift has distinct endpoints. -/
theorem essential_and_variation (X : Surface) {x : X.carrier} (q : Path x x)
    (f : C(ℝ, X.carrier)) (hf : ∀ s : unitInterval, f s = q s)
    (L : ℝ) (hL : 0 < L)
    (hspeed : ∀ s, ∃ r > 0, ∀ t u : ℝ, |t - s| < r → |u - s| < r →
      @edist X.carrier (intrinsicPseudoMetric X).toEDist (f t) (f u) =
        ENNReal.ofReal (L * |t - u|)) :
    (¬ q.Homotopic (Path.refl x)) ∧ variation X q = ENNReal.ofReal L := by
  obtain ⟨z, hz⟩ := projection_surjective X (f 0)
  obtain ⟨G, ⟨_, hG⟩, _⟩ := (projection_covering X).existsUnique_continuousMap_lifts f 0 z hz
  have hspeedG := lifted_speed X f G hG L hL hspeed
  let P : C(unitInterval, ℍ) := ⟨fun s => G s, G.continuous.comp continuous_subtype_val⟩
  have hP : X.projection ∘ P = q := funext fun s => (congrFun hG s.val).trans (hf s)
  refine ⟨?_, (projection_variation X q P hP).trans (interval_variation G L hL hspeedG)⟩
  intro hn
  let e := X.quotient.symm
  let q' := q.map e.continuous
  have hrefl : (Path.refl x).map e.continuous = Path.refl (e x) := by
    ext s
    rfl
  have hn' : q'.Homotopic (Path.refl (e x)) := by
    simpa only [q', hrefl] using hn.map (⟨e, e.continuous⟩ : C(X.carrier, Ambient X.group))
  have hp : ambientProjection X.group ∘ P = q' := by
    funext s
    change ambientProjection X.group (P s) = e (q s)
    apply X.quotient.injective
    exact (X.projection_eq _).trans
      ((congrFun hP s).trans (X.quotient.apply_symm_apply _).symm)
  have hc := (ThinPartClosedLoops.null_iff_lift_closed X.group X.disjoint q' P hp).mp hn'
  have hd := hspeedG 1 0
  change G 1 = G 0 at hc
  rw [hc, dist_self, sub_zero, abs_one, mul_one] at hd
  exact hL.ne hd

end Bolza.ThetaFamily.DoubleDecomposition.CuffLift
