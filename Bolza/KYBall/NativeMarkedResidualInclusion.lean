/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.NativeMarkedTrialGlobalWeak
import Bolza.KYBall.HLineMinMax
import Bolza.SpectralTrace.RotationGapSpectrum
import Bolza.R2TriangleMap.TauCetiBolzaWitness
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-! A full-domain marked residual gives an eigenvalue of the same native
operator in the interval used by `FirstEnclosureLower`. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Bolza.KYBall.NativeMarkedResidualInclusion

open Bundle GluedCurve MeasureTheory WPNativeBolzaEvaluation
open scoped ContDiff InnerProductSpace Manifold UpperHalfPlane
open SpectralTrace.EigenRegularityNative (eigenspaceAt)

attribute [local instance] T3AxialBaseline.sourcePseudoMetric
  T3AxialBaseline.sourceCharts T3AxialBaseline.sourceManifold

local instance : CompactSpace Space := CurveAtlas.topology_model.1

variable (G : Geometry) (A : ThinPartAmbientL2.Cover G.group G.disjoint)

local notation "μ" => BolzaSpectralInput.nativeVolume G
local notation "D" => Reference.energy G A
local notation "val" => Reference.value G A
local notation "P" => 𝓘(ℝ, ThinPartFermi.Plane)
local notation "gR" => LocalMaximalityModelMetric.bundle (gC := G.metric)
local notation "HG" => LocalMaximalityCurveDensityRegularity.cover_isometry
  G.metric G.projection G.localDiffeo G.pullback

set_option maxHeartbeats 800000 in
/-- The counted native basis includes the constant and tests the full weak
equation. A residual smaller than the radius forces an eigenvalue inside it. -/
theorem exists_near_of_weak_residual (u : Reference.H1 G A) (r : Lp ℝ 2 μ)
    (c δ : ℝ) (hδ : 0 < δ) (hu : ‖val u‖ = 1) (hr : ‖r‖ < δ)
    (hweak : ∀ t, D u t - c * Reference.mass G A u t = inner ℝ r (val t)) :
    ∃ ν : ℝ, |ν - c| < δ ∧ 0 < Module.finrank ℝ (eigenspaceAt G A ν) := by
  letI := gR
  letI := ThinPartSourceMetricRegularity.source_analytic_bundle G.projection G.localDiffeo HG
    (T3NativeWPCover.surjective G)
  letI : IsContMDiffRiemannianBundle P 1 ThinPartFermi.Plane (fun p : Space => TangentSpace P p) :=
    IsContMDiffRiemannianBundle.of_le (n := ω) (by simp)
  have hSym (v w : Reference.H1 G A) : D v w = D w v :=
    LocalMaximalitySourceRayleigh.energy_symmetric G.group G.disjoint G.projection G.quotient
      G.projection_eq G.localDiffeo HG A v w
  obtain ⟨b, level, k, _, _, hk, hEig, hmem, _⟩ :=
    SpectralTrace.RotationGapSpectrum.exists_basis G A
  have hcoord (n : ℕ) : b.repr r n = (level n - c) * b.repr (val u) n := by
    rw [HilbertBasis.repr_apply_apply, HilbertBasis.repr_apply_apply]
    have htest := hweak (k n)
    change D u (k n) - c * inner ℝ (val u) (val (k n)) =
      inner ℝ r (val (k n)) at htest
    have hk' : val (k n) = b n := hk n
    have heigen : D (k n) u = inner ℝ (level n • b n) (val u) := by
      rw [HLineMinMax.energy_eq_dirichlet]
      exact hEig n u
    rw [hSym u (k n), heigen, hk', real_inner_smul_left] at htest
    calc
      _ = inner ℝ r (b n) := real_inner_comm _ _
      _ = level n * inner ℝ (b n) (val u) - c * inner ℝ (val u) (b n) := htest.symm
      _ = _ := by rw [real_inner_comm (b n) (val u), sub_mul]
  have hnear : ∃ n, |level n - c| < δ := by
    by_contra! hfar
    have hle : ‖δ • b.repr (val u)‖ ≤ ‖b.repr r‖ := by
      apply lp.norm_mono (by norm_num)
      intro n
      rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, hcoord n,
        norm_mul, norm_mul, Real.norm_eq_abs δ, Real.norm_eq_abs (level n - c),
        abs_of_pos hδ]
      exact mul_le_mul_of_nonneg_right (hfar n) (norm_nonneg _)
    have hbound : δ ≤ ‖r‖ := by
      simpa only [norm_smul, Real.norm_eq_abs, abs_of_pos hδ,
        b.repr.norm_map, hu, mul_one] using hle
    exact hr.not_ge hbound
  obtain ⟨n, hn⟩ := hnear
  letI : FiniteDimensional ℝ (eigenspaceAt G A (level n)) :=
    ThinPartSourceOperator.compact_eigenspace_finite G.group G.disjoint G.projection
      G.quotient G.projection_eq G.localDiffeo HG A (level n)
  refine ⟨level n, hn, Module.finrank_pos_iff_exists_ne_zero.mpr ?_⟩
  exact ⟨⟨b n, hmem n⟩, fun hz => b.orthonormal.ne_zero n (congrArg Subtype.val hz)⟩

/-- The proved regular marked column gives the positive inclusion for the
fixed Bolza metric and the canonical full H¹ cover. -/
theorem bolza_inclusion :
    let B := R2TriangleMap.TauCetiBolzaWitness.bolzaWitness
    ∃ ν : ℝ, 3.838886 < ν ∧ ν < 3.838889 ∧
      0 < Module.finrank ℝ (eigenspaceAt B.geometry B.cover ν) := by
  let B := R2TriangleMap.TauCetiBolzaWitness.bolzaWitness
  obtain ⟨u, r, hu, hr, htest⟩ :=
    NativeMarkedTrialGlobalWeak.exists_axis_normalized_frame_residual B.geometry B.cover 0
  have hnorm : ‖Reference.value B.geometry B.cover u‖ = 1 := by
    change inner ℝ (Reference.value B.geometry B.cover u)
      (Reference.value B.geometry B.cover u) = 1 at hu
    rw [real_inner_self_eq_norm_sq] at hu
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by simpa only [one_pow] using hu)
  let δ : ℝ := 1 / 20000000
  have hδ : 0 < δ := by norm_num [δ]
  have hrδ : ‖r‖ < δ := (sq_lt_sq₀ (norm_nonneg _) hδ.le).mp
    (hr.trans_lt (by norm_num [δ]))
  obtain ⟨ν, hν, hn⟩ := exists_near_of_weak_residual B.geometry B.cover u r
    3.83888726 δ hδ hnorm hrδ htest
  obtain ⟨hlo, hhi⟩ := abs_lt.mp hν
  dsimp [δ] at hlo hhi
  exact ⟨ν, by linarith only [hlo], by linarith only [hhi], hn⟩

end Bolza.KYBall.NativeMarkedResidualInclusion

#print axioms Bolza.KYBall.NativeMarkedResidualInclusion.exists_near_of_weak_residual
#print axioms Bolza.KYBall.NativeMarkedResidualInclusion.bolza_inclusion
