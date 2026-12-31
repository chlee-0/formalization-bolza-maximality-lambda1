/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.ClosedGeodesicsLoops
public import Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientLocalVariation
import all Bolza.PaperSkeleton.BolzaFN.Essential
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientPeriodicLine

open Model Geodesics ClosedGeodesics ClosedGeodesicsLoops BolzaFN
open HyperellipticQuotientLocalVariation
open Metric Set
open scoped ENNReal UpperHalfPlane

private theorem periodic_line_local_edist (X : Surface) (G : ℝ → ℍ) (hG : Isometry G)
    (L : ℝ) (hL : 0 < L) (s : ℝ) :
    ∃ r > 0, ∀ t u : ℝ, |t - s| < r → |u - s| < r →
      @edist X.carrier (intrinsicPseudoMetric X).toEDist
        (X.projection (G (L * t))) (X.projection (G (L * u))) =
          ENNReal.ofReal (L * |t - u|) := by
  obtain ⟨r, hr, hd⟩ := projection_local_distance X (G (L * s))
  have hball (t : ℝ) (ht : |t - s| < r / L) : G (L * t) ∈ ball (G (L * s)) r := by
    rw [mem_ball, hG.dist_eq, Real.dist_eq, ← mul_sub, abs_mul, abs_of_pos hL, mul_comm]
    exact (lt_div_iff₀ hL).mp ht
  refine ⟨r / L, div_pos hr hL, fun t u ht hu => (hd _ (hball t ht) _ (hball u hu)).trans ?_⟩
  rw [edist_dist, hG.dist_eq, Real.dist_eq, ← mul_sub, abs_mul, abs_of_pos hL]

private theorem line_interval_variation (G : ℝ → ℍ) (hG : Isometry G) (L : ℝ) (hL : 0 < L) :
    eVariationOn (fun t : unitInterval => G (L * (t : ℝ))) univ = ENNReal.ofReal L := by
  apply variation_eq_of_local_speed _ L hL
  intro t
  refine ⟨1, zero_lt_one, fun s _ u _ => ?_⟩
  change dist (G (L * (s : ℝ))) (G (L * (u : ℝ))) = L * dist (s : ℝ) (u : ℝ)
  rw [hG.dist_eq, Real.dist_eq, Real.dist_eq, ← mul_sub, abs_mul, abs_of_pos hL]

/-- The projected period of a developed line is essential and has its
specified length. An embedded half-open period gives a simple geodesic. -/
theorem simpleGeodesic_of_periodic_line (X : Surface) (G : ℝ → ℍ) (hG : Isometry G)
    (L : ℝ) (hL : 0 < L)
    (hper : Function.Periodic (fun t : ℝ => X.projection (G (L * t))) 1)
    (hinj : InjOn (fun t : unitInterval => X.projection (G (L * (t : ℝ))))
      {t | (t : ℝ) < 1}) :
    ∃ c : SimpleGeodesic X, c.length = L ∧
      range c.path = range (fun t : unitInterval => X.projection (G (L * (t : ℝ)))) := by
  let P (t : ℝ) := X.projection (G (L * t))
  let x := P 0
  let H : C(unitInterval, ℍ) :=
    ⟨fun t => G (L * (t : ℝ)), hG.continuous.comp (continuous_const.mul continuous_subtypeVal)⟩
  let γ : Path x x :=
    ⟨⟨fun t => P (t : ℝ), (projection_continuous X).comp H.continuous⟩, rfl, by
      change P 1 = P 0
      simpa only [zero_add] using hper 0⟩
  have hγ : X.projection ∘ H = γ := rfl
  have hessential : ¬ γ.Homotopic (Path.refl x) := by
    intro hn
    have hclose := closes_of_null (projection_covering X) γ H hγ hn
    change G (L * 1) = G (L * 0) at hclose
    have hz := hG.injective hclose
    rw [mul_one, mul_zero] at hz
    exact hL.ne' hz
  have hvar : variation X γ = ENNReal.ofReal L := by
    rw [projection_variation X γ H hγ]
    exact line_interval_variation G hG L hL
  let c : SimpleGeodesic X :=
    { base := x
      path := γ
      length := L
      positive := hL
      essential := hessential
      simple := hinj
      periodicExtension := P
      periodic := hper
      agrees := fun _ => rfl
      locallyGeodesic := periodic_line_local_edist X G hG L hL
      variation := hvar }
  exact ⟨c, rfl, rfl⟩

end Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientPeriodicLine
