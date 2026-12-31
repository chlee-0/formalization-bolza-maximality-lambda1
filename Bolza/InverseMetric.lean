/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.BeltramiTensor

@[expose] public section
noncomputable section
namespace Bolza.InverseMetric
open Complex Topology MeasureTheory
open scoped ENNReal Manifold ContDiff ComplexConjugate
open GluedCurve CurveAtlas LocalConformalFrame FrameChange
local notation "Ic" => 𝓘(ℝ, ℂ)

section Algebra
variable {V : Type*} [AddCommGroup V] [Module ℝ V]

def minus (B : V →ₗ[ℝ] V) : V →ₗ[ℝ] V := LinearMap.id - B
def plus (B : V →ₗ[ℝ] V) : V →ₗ[ℝ] V := LinearMap.id + B

/-- Algebraic inverse-metric coefficient, without a physical metric assertion. -/
def coefficient (B : V →ₗ[ℝ] V) (t : ℝ) : V →ₗ[ℝ] V :=
  (1 - t)⁻¹ • (minus B).comp (minus B)

def inverseCoefficient (B : V →ₗ[ℝ] V) (t : ℝ) : V →ₗ[ℝ] V :=
  (1 - t)⁻¹ • (plus B).comp (plus B)

variable (B : V →ₗ[ℝ] V) (t : ℝ) (hB : ∀ v, B (B v) = t • v)

include hB in
theorem minus_plus (v : V) : minus B (plus B v) = (1 - t) • v := by
  simp only [minus, plus, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.id_apply,
    map_add, hB, sub_smul, one_smul]
  abel

include hB in
theorem plus_minus (v : V) : plus B (minus B v) = (1 - t) • v := by
  simp only [minus, plus, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.id_apply,
    map_sub, hB, sub_smul, one_smul]
  abel

include hB in
theorem coefficient_inverse (ht : 1 - t ≠ 0) (v : V) :
    coefficient B t (inverseCoefficient B t v) = v := by
  change (1 - t)⁻¹ • (minus B (minus B ((1 - t)⁻¹ • (plus B (plus B v))))) = v
  simp only [map_smul, minus_plus B t hB, smul_smul]
  have hs : (1 - t)⁻¹ * ((1 - t)⁻¹ * (1 - t) * (1 - t)) = 1 := by field_simp [ht]
  rw [hs, one_smul]

include hB in
theorem inverse_coefficient (ht : 1 - t ≠ 0) (v : V) :
    inverseCoefficient B t (coefficient B t v) = v := by
  change (1 - t)⁻¹ • (plus B (plus B ((1 - t)⁻¹ • (minus B (minus B v))))) = v
  simp only [map_smul, plus_minus B t hB, smul_smul]
  have hs : (1 - t)⁻¹ * ((1 - t)⁻¹ * (1 - t) * (1 - t)) = 1 := by field_simp [ht]
  rw [hs, one_smul]

include hB in
theorem minus_ne_zero (ht : 1 - t ≠ 0) (v : V) (hv : v ≠ 0) : minus B v ≠ 0 := by
  intro h
  have hz : (1 - t) • v = 0 := by rw [← plus_minus B t hB v, h, map_zero]
  exact hv ((smul_eq_zero.mp hz).resolve_left ht)
end Algebra

theorem denominator_pos (z : ℂ) (hz : ‖z‖ < 1) : 0 < 1 - ‖z‖ ^ 2 := by
  have h := mul_pos (sub_pos.mpr hz) (by linarith [norm_nonneg z] : 0 < 1 + ‖z‖)
  nlinarith

variable (mu : ∀ i k, FrameRegularity.Patch i k → ℂ) (hc : BeltramiEnergy.Compatible mu)
  (C : MeasurableFrame.Cover)

def actual (p : Space) : TangentSpace Ic p →ₗ[ℝ] TangentSpace Ic p :=
  coefficient (BeltramiTensor.tensor mu C p) (‖BeltramiEnergy.selected C mu p‖ ^ 2)

def actualInverse (p : Space) : TangentSpace Ic p →ₗ[ℝ] TangentSpace Ic p :=
  inverseCoefficient (BeltramiTensor.tensor mu C p) (‖BeltramiEnergy.selected C mu p‖ ^ 2)

include hc in
theorem actual_inverse (p : Space) (hsmall : ‖BeltramiEnergy.selected C mu p‖ < 1)
    (v : TangentSpace Ic p) : actual mu C p (actualInverse mu C p v) = v :=
  coefficient_inverse _ _ (BeltramiTensor.tensor_square mu hc C p)
    (ne_of_gt (denominator_pos _ hsmall)) v

include hc in
theorem actual_inverse_left (p : Space) (hsmall : ‖BeltramiEnergy.selected C mu p‖ < 1)
    (v : TangentSpace Ic p) : actualInverse mu C p (actual mu C p v) = v :=
  inverse_coefficient _ _ (BeltramiTensor.tensor_square mu hc C p)
    (ne_of_gt (denominator_pos _ hsmall)) v

include hc in
theorem actual_independent (D : MeasurableFrame.Cover) (p : Space) : actual mu C p = actual mu D p := by
  unfold actual
  rw [BeltramiTensor.tensor_independent mu hc C D p,
    BeltramiEnergy.selected_norm_independent C mu hc D p]

variable (rho : ∀ i k, FrameRegularity.Patch i k → ℝ) (hr : FrameChange.Compatible rho)
local notation "g" => assembledMetric C rho
local notation "B" => BeltramiTensor.tensor mu C

include hc hr in
theorem minus_pairing (p : Space) (v w : TangentSpace Ic p) :
    g p (minus (B p) v) w = g p v (minus (B p) w) := by
  simp only [minus, LinearMap.sub_apply, LinearMap.id_apply, map_sub,
    BeltramiTensor.tensor_selfadjoint mu hc C rho hr p]

include hc hr in
theorem actual_pairing (p : Space) (v w : TangentSpace Ic p) :
    g p (actual mu C p v) w =
      g p (minus (B p) v) (minus (B p) w) / (1 - ‖BeltramiEnergy.selected C mu p‖ ^ 2) := by
  change g p ((1 - ‖BeltramiEnergy.selected C mu p‖ ^ 2)⁻¹ •
    (minus (B p) (minus (B p) v))) w = _
  rw [map_smul, LinearMap.smul_apply, smul_eq_mul, minus_pairing mu hc C rho hr p]
  ring

include hc hr in
theorem actual_selfadjoint (p : Space) (v w : TangentSpace Ic p) :
    g p (actual mu C p v) w = g p v (actual mu C p w) := by
  obtain ⟨i, k, hp⟩ := CurveAtlas.cover p
  have hsym (x y : TangentSpace Ic p) : g p x y = g p y x := by
    rw [assembledMetric_in_chart C rho hr i k p hp]
    exact metric_symmetric i k p hp _ x y
  rw [actual_pairing mu hc C rho hr p, hsym v (actual mu C p w),
    actual_pairing mu hc C rho hr p, hsym (minus (B p) w) (minus (B p) v)]

include hc hr in
theorem actual_positive (hpos : ∀ i k p, 0 < rho i k p) (p : Space)
    (hsmall : ‖BeltramiEnergy.selected C mu p‖ < 1) (v : TangentSpace Ic p) (hv : v ≠ 0) :
    0 < g p (actual mu C p v) v := by
  rw [actual_pairing mu hc C rho hr p]
  exact div_pos (assembledMetric_positive C rho hr hpos p _
    (minus_ne_zero _ _ (BeltramiTensor.tensor_square mu hc C p)
      (ne_of_gt (denominator_pos _ hsmall)) v hv)) (denominator_pos _ hsmall)

include hc hr in
theorem actual_chart_density (i : Bool) (k : Kind) (p : Space) (hp : p ∈ (chart i k).source)
    (v : TangentSpace Ic p) :
    g p (actual mu C p v) v = (rho i k ⟨p, hp⟩ / 4) *
      NonlinearEnergy.density (mu i k ⟨p, hp⟩) (conj (coordinates i k p hp v)) := by
  rw [actual_pairing mu hc C rho hr p, assembledMetric_in_chart C rho hr i k p hp,
    BeltramiTensor.tensor_in_chart mu hc C i k p hp,
    BeltramiEnergy.selected_norm_in_chart C mu hc i k p hp]
  rw [metric_apply, real_inner_self_eq_norm_sq]
  change rho i k ⟨p, hp⟩ * ‖coordinates i k p hp
    (v - BeltramiTensor.localTensor i k p hp (mu i k ⟨p, hp⟩) v)‖ ^ 2 /
      (1 - ‖mu i k ⟨p, hp⟩‖ ^ 2) = _
  rw [map_sub, BeltramiTensor.coordinates_local]
  simp only [NonlinearEnergy.density, conj_conj]
  ring

include hc hr in
theorem actual_bounds (hpos : ∀ i k p, 0 < rho i k p) (p : Space)
    (k : ℝ) (hk : 0 ≤ k) (hk1 : k < 1) (hm : ‖BeltramiEnergy.selected C mu p‖ ≤ k)
    (v : TangentSpace Ic p) :
    ((1 - k) / (1 + k)) * g p v v ≤ g p (actual mu C p v) v ∧
      g p (actual mu C p v) v ≤ ((1 + k) / (1 - k)) * g p v v := by
  obtain ⟨i, l, hp⟩ := CurveAtlas.cover p
  rw [BeltramiEnergy.selected_norm_in_chart C mu hc i l p hp] at hm
  have h := NonlinearEnergy.density_bounds (mu i l ⟨p, hp⟩) (conj (coordinates i l p hp v)) k hk hk1 hm
  have hrho : 0 ≤ rho i l ⟨p, hp⟩ / 4 := div_nonneg (hpos i l ⟨p, hp⟩).le (by norm_num)
  have hl := mul_le_mul_of_nonneg_left h.1 hrho
  have hu := mul_le_mul_of_nonneg_left h.2 hrho
  rw [actual_chart_density mu hc C rho hr i l p hp,
    assembledMetric_in_chart C rho hr i l p hp, metric_apply, real_inner_self_eq_norm_sq]
  simp only [norm_conj] at hl hu
  constructor <;> nlinarith [hl, hu]

/-- Both endpoint eigen-directions occur on an actual infinity tangent space. -/
theorem infinity_model :
    let A := coordinates true .zero infinity infinity_chart
    let T := BeltramiTensor.localTensor true .zero infinity infinity_chart (1 / 4)
    A (coefficient T (1 / 16) (A.symm 1)) = 3 / 5 ∧
    A (coefficient T (1 / 16) (A.symm I)) = (5 / 3 : ℂ) * I ∧
    A (inverseCoefficient T (1 / 16) (A.symm 1)) = 5 / 3 := by
  dsimp only
  have hfour : conj (4 : ℂ) = 4 := by
    change conj ((4 : ℝ) : ℂ) = _
    rw [Complex.conj_ofReal]
    <;> rfl
  simp only [coefficient, inverseCoefficient, minus, plus, LinearMap.smul_apply,
    LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.id_apply,
    map_smul, map_sub, map_add, BeltramiTensor.coordinates_local,
    ContinuousLinearEquiv.apply_symm_apply, RingHom.id_apply, Complex.real_smul]
  norm_num [hfour]
  <;> ring_nf
  <;> norm_num [hfour]

variable {J : Type*} (s : Finset J) (a b : J → ℕ) (c : J → Fin 2)
  (hpos : ∀ i k p, 0 < rho i k p)

set_option backward.isDefEq.respectTransparency false in
include hr hpos in
theorem gradient_add (u v : J → ℝ) (p : Space) :
    IntrinsicTrial.gradient s a b c C rho (u + v) p =
      IntrinsicTrial.gradient s a b c C rho u p + IntrinsicTrial.gradient s a b c C rho v p := by
  classical
  symm
  apply IntrinsicTrial.gradient_unique s a b c C rho hr hpos (u + v) p
  intro w
  rw [map_add, LinearMap.add_apply,
    IntrinsicTrial.gradient_pairing s a b c C rho hr hpos u p w,
    IntrinsicTrial.gradient_pairing s a b c C rho hr hpos v p w]
  let Y : ∀ q : Space, TangentSpace Ic q := fun q => if h : q = p then h.symm ▸ w else 0
  have hy : Y p = w := by simp [Y]
  have hadd := congrFun ((TrialDifferential.directional s a b c Y).map_add u v) p
  change TrialDifferential.differential s a b c (u + v) p (Y p) =
    TrialDifferential.differential s a b c u p (Y p) +
      TrialDifferential.differential s a b c v p (Y p) at hadd
  rw [hy] at hadd
  exact hadd.symm

/-- Full mixed tensor-gradient pairing at an actual curve point. -/
def trialPair (u v : J → ℝ) (p : Space) : ℝ :=
  g p (actual mu C p (IntrinsicTrial.gradient s a b c C rho u p))
    (IntrinsicTrial.gradient s a b c C rho v p)

include hc hr in
theorem trialPair_symmetric (u v : J → ℝ) (p : Space) :
    trialPair mu C rho s a b c u v p = trialPair mu C rho s a b c v u p := by
  unfold trialPair
  rw [actual_selfadjoint mu hc C rho hr p]
  obtain ⟨i, k, hp⟩ := CurveAtlas.cover p
  rw [assembledMetric_in_chart C rho hr i k p hp]
  exact metric_symmetric i k p hp _ _ _

include hc hr hpos in
theorem trialPair_diag (u : J → ℝ) (p : Space) :
    trialPair mu C rho s a b c u u p = BeltramiEnergy.density C mu s a b c rho u p := by
  rw [trialPair, actual_pairing mu hc C rho hr p]
  exact BeltramiTensor.gradient_density mu hc C rho hr s a b c hpos u p

include hc hr hpos in
theorem trialPair_add_diag (u v : J → ℝ) (p : Space) :
    trialPair mu C rho s a b c (u + v) (u + v) p =
      trialPair mu C rho s a b c u u p + 2 * trialPair mu C rho s a b c u v p +
        trialPair mu C rho s a b c v v p := by
  have hs := trialPair_symmetric mu hc C rho hr s a b c v u p
  unfold trialPair at hs ⊢
  rw [gradient_add C rho hr s a b c hpos u v p]
  simp only [map_add, LinearMap.add_apply]
  linarith

include hc hr hpos in
theorem trialPair_eq (u v : J → ℝ) (p : Space) (hsmall : ‖BeltramiEnergy.selected C mu p‖ < 1) :
    trialPair mu C rho s a b c u v p =
      4 * inner ℝ (BeltramiEnergy.deformed C mu s a b c rho u p)
        (BeltramiEnergy.deformed C mu s a b c rho v p) := by
  have hd (w : J → ℝ) : trialPair mu C rho s a b c w w p =
      4 * ‖BeltramiEnergy.deformed C mu s a b c rho w p‖ ^ 2 := by
    rw [trialPair_diag mu hc C rho hr s a b c hpos w p]
    exact (NonlinearForm.deformed_norm_sq _ _ hsmall).symm
  have hn : ‖BeltramiEnergy.deformed C mu s a b c rho u p +
      BeltramiEnergy.deformed C mu s a b c rho v p‖ ^ 2 =
      ‖BeltramiEnergy.deformed C mu s a b c rho u p‖ ^ 2 +
        2 * inner ℝ (BeltramiEnergy.deformed C mu s a b c rho u p)
          (BeltramiEnergy.deformed C mu s a b c rho v p) +
        ‖BeltramiEnergy.deformed C mu s a b c rho v p‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [inner_add_left, inner_add_right, real_inner_self_eq_norm_sq]
    rw [real_inner_comm (BeltramiEnergy.deformed C mu s a b c rho v p)
      (BeltramiEnergy.deformed C mu s a b c rho u p)]
    ring
  have h := hd (u + v)
  rw [trialPair_add_diag mu hc C rho hr s a b c hpos u v p] at h
  simp only [map_add, Pi.add_apply] at h
  rw [hn] at h
  linarith [hd u, hd v]

include hc hr hpos in
theorem trialPair_independent (D : MeasurableFrame.Cover) (u v : J → ℝ) (p : Space) :
    trialPair mu C rho s a b c u v p = trialPair mu D rho s a b c u v p := by
  unfold trialPair
  rw [actual_independent mu hc C D p, assembledMetric_independent C D rho hr p,
    IntrinsicTrial.gradient_independent s a b c C rho hr hpos D u p,
    IntrinsicTrial.gradient_independent s a b c C rho hr hpos D v p]

variable (vol : Measure Space) [IsFiniteMeasure vol]
  (hcont : ∀ i k, Continuous (rho i k)) (hm : ∀ i k, Measurable (mu i k))
  (k : ℝ) (hk : 0 ≤ k) (hk1 : k < 1) (hb : ∀ i l p, ‖mu i l p‖ ≤ k)

include hc hr hpos hcont hm hk hk1 hb in
theorem trialPair_integrable (u v : J → ℝ) : Integrable (trialPair mu C rho s a b c u v) vol := by
  have hu := BeltramiEnergy.deformed_memLp C mu s a b c rho hpos vol hcont hm k hk hk1 hb u
  have hv := BeltramiEnergy.deformed_memLp C mu s a b c rho hpos vol hcont hm k hk hk1 hb v
  have hi := (L2.integrable_inner (𝕜 := ℝ) (hu.toLp _) (hv.toLp _)).const_mul 4
  apply hi.congr
  filter_upwards [hu.coeFn_toLp, hv.coeFn_toLp] with p hp hq
  rw [hp, hq]
  exact (trialPair_eq mu hc C rho hr s a b c hpos u v p
    ((BeltramiEnergy.selected_bound C mu k hb p).trans_lt hk1)).symm

include hc hr in
theorem form_integral (u v : J → ℝ) :
    BeltramiEnergy.form C mu s a b c rho hpos vol hcont hm k hk hk1 hb u v =
      ∫ p, trialPair mu C rho s a b c u v p ∂vol := by
  rw [BeltramiEnergy.form, NonlinearForm.integralForm_apply, ← integral_const_mul]
  exact integral_congr_ae (Filter.Eventually.of_forall (fun p =>
    (trialPair_eq mu hc C rho hr s a b c hpos u v p
      ((BeltramiEnergy.selected_bound C mu k hb p).trans_lt hk1)).symm))

end Bolza.InverseMetric
