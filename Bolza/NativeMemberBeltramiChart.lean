/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.WPNativeBeltramiDifferential
public import Bolza.NativeMemberAnalyticODE
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
public import Mathlib.Analysis.Calculus.MeanValue

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.NativeMemberBeltramiChart

open Complex Filter Set NativeMemberAnalyticODE WPNativeBeltramiDifferential
open scoped BigOperators ComplexConjugate ENNReal Topology

theorem wronskian_eq_one (A B Q : ℂ → ℂ) {s : Set ℂ} (hs : IsOpen s)
    (hsConn : IsPreconnected s) (v₀ : ℂ) (hv₀ : v₀ ∈ s)
    (hA : AnalyticOnNhd ℂ A s) (hB : AnalyticOnNhd ℂ B s)
    (hA2 : ∀ v ∈ s, deriv (deriv A) v = Q v * A v / 4)
    (hB2 : ∀ v ∈ s, deriv (deriv B) v = Q v * B v / 4)
    (hInit : A v₀ * deriv B v₀ - deriv A v₀ * B v₀ = 1) :
    ∀ v ∈ s, A v * deriv B v - deriv A v * B v = 1 := by
  let W := fun v => A v * deriv B v - deriv A v * B v
  have hW (v : ℂ) (hv : v ∈ s) : HasDerivAt W 0 v := by
    have h := ((hA v hv).differentiableAt.hasDerivAt.mul
      (hB v hv).deriv.differentiableAt.hasDerivAt).sub
      ((hA v hv).deriv.differentiableAt.hasDerivAt.mul
        (hB v hv).differentiableAt.hasDerivAt)
    have he : deriv A v * deriv B v + A v * deriv (deriv B) v -
        (deriv (deriv A) v * B v + deriv A v * deriv B v) = 0 := by
      rw [hA2 v hv, hB2 v hv]
      ring
    exact he ▸ h
  intro v hv
  exact (hs.is_const_of_deriv_eq_zero hsConn
    (fun w hw => (hW w hw).differentiableAt.differentiableWithinAt)
    (fun w hw => (hW w hw).deriv) hv hv₀).trans hInit

/-- The two entries of the chart are built from this expression for a local
holomorphic solution of the scalar equation. -/
def solutionJet (A : ℂ → ℂ) (z : ℂ) : ℂ :=
  A (conj z) + (z - conj z) * deriv A (conj z)

private theorem solutionJet_analyticAt (A : ℂ → ℂ) (z : ℂ)
    (hA : AnalyticAt ℂ A (conj z)) : AnalyticAt ℝ (solutionJet A) z := by
  have hc : AnalyticAt ℝ (conj : ℂ → ℂ) z := Complex.conjCLE.toContinuousLinearMap.analyticAt z
  exact (hA.restrictScalars.comp hc).add
    ((analyticAt_id.sub hc).mul (hA.deriv.restrictScalars.comp hc))

private theorem solutionJet_fderiv_apply (A : ℂ → ℂ) (z w : ℂ)
    (hA : AnalyticAt ℂ A (conj z)) :
    fderiv ℝ (solutionJet A) z w =
      deriv A (conj z) * w + (z - conj z) * deriv (deriv A) (conj z) * conj w := by
  have hc := Complex.conjCLE.hasFDerivAt (x := z)
  have hValue := (hA.differentiableAt.hasFDerivAt.restrictScalars ℝ).comp z hc
  have hDeriv := (hA.deriv.differentiableAt.hasFDerivAt.restrictScalars ℝ).comp z hc
  have hDifference := (hasFDerivAt_id z).sub hc
  have h := (hValue.add (hDifference.mul hDeriv)).fderiv
  change fderiv ℝ (solutionJet A) z = _ at h
  rw [h]
  simp only [IsAddApply.add_apply, IsSubApply.sub_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
    IsSMulApply.smul_apply, ContinuousLinearMap.coe_restrictScalars',
    ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply, Function.comp_apply,
    Pi.sub_apply, id_eq, fderiv_eq_deriv_mul, smul_eq_mul]
  ring

/-- The quotient of the two solution jets gives a candidate analytic
coordinate in the original plane. -/
def coordinate (A B : ℂ → ℂ) (z : ℂ) : ℂ :=
  solutionJet B z / solutionJet A z

theorem coordinate_analyticAt (A B : ℂ → ℂ) (z : ℂ)
    (hA : AnalyticAt ℂ A (conj z)) (hB : AnalyticAt ℂ B (conj z))
    (hD : solutionJet A z ≠ 0) : AnalyticAt ℝ (coordinate A B) z :=
  (solutionJet_analyticAt B z hB).div (solutionJet_analyticAt A z hA) hD

set_option maxHeartbeats 1200000 in
/-- The two pointwise ODE equations and a unit Wronskian give the exact
Wirtinger coefficients of the quotient. -/
theorem coordinate_wirtinger (A B : ℂ → ℂ) (z Q : ℂ)
    (hA : AnalyticAt ℂ A (conj z)) (hB : AnalyticAt ℂ B (conj z))
    (hA2 : deriv (deriv A) (conj z) = Q * A (conj z) / 4)
    (hB2 : deriv (deriv B) (conj z) = Q * B (conj z) / 4)
    (hW : A (conj z) * deriv B (conj z) - deriv A (conj z) * B (conj z) = 1)
    (hD : solutionJet A z ≠ 0) :
    let L := fderiv ℝ (coordinate A B) z
    linearPart L = 1 / solutionJet A z ^ 2 ∧
      antiPart L = (-(z - conj z) ^ 2 * Q / 4) / solutionJet A z ^ 2 := by
  let F := coordinate A B
  let D := solutionJet A
  let N := solutionJet B
  let L := fderiv ℝ F z
  have hDevent : ∀ᶠ w in nhds z, D w ≠ 0 :=
    (solutionJet_analyticAt A z hA).continuousAt.eventually_ne hD
  have hEq : (fun w => F w * D w) =ᶠ[nhds z] N := by
    filter_upwards [hDevent] with w hw
    exact div_mul_cancel₀ _ hw
  have hProduct (w : ℂ) : fderiv ℝ N z w =
      F z * fderiv ℝ D z w + D z * L w := by
    rw [← hEq.fderiv_eq,
      fderiv_fun_mul (coordinate_analyticAt A B z hA hB hD).differentiableAt
        (solutionJet_analyticAt A z hA).differentiableAt] <;> rfl
  have hCoefficients := coefficients_unique (fderiv ℝ N z)
    (F z * deriv A (conj z) + D z * linearPart L)
    (F z * ((z - conj z) * deriv (deriv A) (conj z)) + D z * antiPart L) (fun w => by
      rw [hProduct w, solutionJet_fderiv_apply A z w hA, decomposition L w]
      ring)
  have hNative := coefficients_unique (fderiv ℝ N z) (deriv B (conj z))
    ((z - conj z) * deriv (deriv B) (conj z)) (fun w => solutionJet_fderiv_apply B z w hB)
  have hLinear : D z * deriv B (conj z) - N z * deriv A (conj z) = 1 := by
    change solutionJet A z * deriv B (conj z) -
      solutionJet B z * deriv A (conj z) = 1
    rw [← hW]
    unfold solutionJet
    ring
  have hAnti : D z * ((z - conj z) * deriv (deriv B) (conj z)) -
      N z * ((z - conj z) * deriv (deriv A) (conj z)) = -(z - conj z) ^ 2 * Q / 4 := by
    rw [hA2, hB2]
    calc
      _ = (-(z - conj z) ^ 2 * Q / 4) *
          (A (conj z) * deriv B (conj z) - deriv A (conj z) * B (conj z)) := by
        dsimp [D, N, solutionJet]
        ring
      _ = _ := by rw [hW, mul_one]
  have hF : F z * D z = N z := div_mul_cancel₀ _ hD
  change linearPart L = 1 / D z ^ 2 ∧ antiPart L = _ / D z ^ 2
  have hDz : D z ^ 2 ≠ 0 := pow_ne_zero _ hD
  constructor
  · apply (eq_div_iff hDz).2
    calc
      _ = D z * (D z * linearPart L) := by ring
      _ = D z * (deriv B (conj z) - F z * deriv A (conj z)) := by
        rw [← hNative.1, hCoefficients.1, add_sub_cancel_left]
      _ = D z * deriv B (conj z) - (F z * D z) * deriv A (conj z) := by ring
      _ = 1 := by rw [hF, hLinear]
  · apply (eq_div_iff hDz).2
    calc
      _ = D z * (D z * antiPart L) := by ring
      _ = D z * ((z - conj z) * deriv (deriv B) (conj z) -
          F z * ((z - conj z) * deriv (deriv A) (conj z))) := by
        rw [← hNative.2, hCoefficients.2, add_sub_cancel_left]
      _ = D z * ((z - conj z) * deriv (deriv B) (conj z)) -
          (F z * D z) * ((z - conj z) * deriv (deriv A) (conj z)) := by ring
      _ = _ := by rw [hF, hAnti]

/-- At a point where the native coefficient has norm below one, the
solution quotient has the prescribed coefficient and positive Jacobian. -/
theorem coordinate_beltrami (A B : ℂ → ℂ) (z q : ℂ)
    (hA : AnalyticAt ℂ A (conj z)) (hB : AnalyticAt ℂ B (conj z))
    (hA2 : deriv (deriv A) (conj z) = conj q * A (conj z) / 4)
    (hB2 : deriv (deriv B) (conj z) = conj q * B (conj z) / 4)
    (hW : A (conj z) * deriv B (conj z) - deriv A (conj z) * B (conj z) = 1)
    (hD : solutionJet A z ≠ 0)
    (hSmall : ‖conj q * ((z.im ^ 2 : ℝ) : ℂ)‖ < 1) :
    let μ := conj q * ((z.im ^ 2 : ℝ) : ℂ)
    let L := fderiv ℝ (coordinate A B) z
    antiPart L = μ * linearPart L ∧ linearPart L ≠ 0 ∧ 0 < realDet L := by
  let μ := conj q * ((z.im ^ 2 : ℝ) : ℂ)
  let L := fderiv ℝ (coordinate A B) z
  obtain ⟨ha, hb⟩ := coordinate_wirtinger A B z (conj q) hA hB hA2 hB2 hW hD
  have hr : z - conj z = 2 * (z.im : ℂ) * I := by
    apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im] <;> ring
  have hIm : -(z - conj z) ^ 2 / 4 = ((z.im ^ 2 : ℝ) : ℂ) := by
    rw [hr, mul_pow, I_sq, mul_pow, Complex.ofReal_pow]
    ring
  have hBel : antiPart L = μ * linearPart L := by
    change antiPart (fderiv ℝ (coordinate A B) z) = _
    change linearPart (fderiv ℝ (coordinate A B) z) = _ at ha
    rw [hb, ha]
    unfold μ
    rw [← hIm]
    ring
  have hNE : linearPart L ≠ 0 := by
    change linearPart (fderiv ℝ (coordinate A B) z) ≠ 0
    rw [ha]
    exact div_ne_zero one_ne_zero (pow_ne_zero _ hD)
  exact ⟨hBel, hNE, determinant_pos L μ hBel hSmall hNE⟩

/-- The pointwise Beltrami law and strict norm bound give an analytic
inverse germ for the given real analytic map. -/
theorem analytic_inverse_of_beltrami (f : ℂ → ℂ) (z μ : ℂ)
    (hf : AnalyticAt ℝ f z) (hμ : ‖μ‖ < 1)
    (heq : antiPart (fderiv ℝ f z) = μ * linearPart (fderiv ℝ f z))
    (hne : linearPart (fderiv ℝ f z) ≠ 0) :
    ∃ e : OpenPartialHomeomorph ℂ ℂ,
      z ∈ e.source ∧ (e : ℂ → ℂ) = f ∧ AnalyticAt ℝ e.symm (f z) := by
  let L := fderiv ℝ f z
  let d := beltramiEquiv L μ ‖μ‖ heq le_rfl hμ hne
  have hd : L = d.toContinuousLinearMap := rfl
  have hStrict : HasStrictFDerivAt f d.toContinuousLinearMap z := hd ▸ hf.hasStrictFDerivAt
  let e := hStrict.toOpenPartialHomeomorph f
  have hz : z ∈ e.source := hStrict.mem_toOpenPartialHomeomorph_source
  have he : (e : ℂ → ℂ) = f := hStrict.toOpenPartialHomeomorph_coe
  refine ⟨e, hz, he, ?_⟩
  have hAnal : AnalyticAt ℝ e z := he.symm ▸ hf
  have hDeriv : fderiv ℝ e z = d.toContinuousLinearMap := by rw [he, ← hd]
  simpa only [he] using e.analyticAt_symm' hz hAnal hDeriv

set_option maxHeartbeats 2000000 in
/-- An analytic reflected coefficient gives an inverse chart germ with
the prescribed Beltrami coefficient on a neighborhood of the center. -/
theorem exists_harmonic_chart (Q : ℂ → ℂ) (z₀ : ℂ)
    (hQ : AnalyticAt ℂ Q (conj z₀))
    (hSmall : ∀ᶠ z in 𝓝 z₀, ‖Q (conj z) * ((z.im ^ 2 : ℝ) : ℂ)‖ < 1) :
    ∃ e : OpenPartialHomeomorph ℂ ℂ,
      z₀ ∈ e.source ∧ AnalyticAt ℝ e z₀ ∧ AnalyticAt ℝ e.symm (e z₀) ∧
      ∀ᶠ z in 𝓝 z₀, (antiPart (fderiv ℝ e z) =
        Q (conj z) * ((z.im ^ 2 : ℝ) : ℂ) * linearPart (fderiv ℝ e z)) ∧
        0 < realDet (fderiv ℝ e z) := by
  let v₀ := conj z₀
  have hq : AnalyticAt ℂ (fun v => Q v / 4) v₀ := by
    change AnalyticAt ℂ (fun v => Q v / (4 : ℂ)) (conj z₀)
    exact hQ.div_const
  obtain ⟨p, r, hp⟩ := hq
  obtain ⟨rA, hrA, A, hA, hA₀, hA₁, hA₂⟩ := exists_analytic_solution hp 1 0
  obtain ⟨rB, hrB, B, hB, hB₀, hB₁, hB₂⟩ := exists_analytic_solution hp 0 1
  let ρ := min rA rB
  let s := Metric.ball v₀ (ρ : ℝ)
  have hs : IsOpen s := Metric.isOpen_ball
  have hρpos : (0 : ℝ) < ρ := by exact_mod_cast (lt_min hrA hrB : 0 < ρ)
  have hv₀ : v₀ ∈ s := Metric.mem_ball_self hρpos
  have hAl : s ⊆ Metric.ball v₀ (rA : ℝ) :=
    Metric.ball_subset_ball (by exact_mod_cast (min_le_left rA rB : ρ ≤ rA))
  have hBl : s ⊆ Metric.ball v₀ (rB : ℝ) :=
    Metric.ball_subset_ball (by exact_mod_cast (min_le_right rA rB : ρ ≤ rB))
  have hAeq (v : ℂ) (hv : v ∈ s) :
      deriv (deriv A) v = Q v * A v / 4 := by rw [hA₂ v (hAl hv)]; ring
  have hBeq (v : ℂ) (hv : v ∈ s) :
      deriv (deriv B) v = Q v * B v / 4 := by rw [hB₂ v (hBl hv)]; ring
  have hW := wronskian_eq_one A B Q hs (convex_ball v₀ (ρ : ℝ)).isPreconnected v₀ hv₀
    (hA.mono hAl) (hB.mono hBl) hAeq hBeq (by rw [hA₀, hA₁, hB₀, hB₁]; norm_num)
  have hD₀ : solutionJet A z₀ ≠ 0 := by
    change A v₀ + (z₀ - v₀) * deriv A v₀ ≠ 0
    simp [hA₀, hA₁]
  have hPoint (z : ℂ) (hz : conj z ∈ s) (hD : solutionJet A z ≠ 0)
      (hμ : ‖Q (conj z) * ((z.im ^ 2 : ℝ) : ℂ)‖ < 1) :
      antiPart (fderiv ℝ (coordinate A B) z) =
        Q (conj z) * ((z.im ^ 2 : ℝ) : ℂ) * linearPart (fderiv ℝ (coordinate A B) z) ∧
      linearPart (fderiv ℝ (coordinate A B) z) ≠ 0 ∧
        0 < realDet (fderiv ℝ (coordinate A B) z) := by
    have h := coordinate_beltrami A B z (conj (Q (conj z)))
      (hA _ (hAl hz)) (hB _ (hBl hz))
      (by simpa using hAeq _ hz) (by simpa using hBeq _ hz) (hW _ hz) hD (by simpa using hμ)
    exact ⟨by simpa using h.1, h.2⟩
  have hF := coordinate_analyticAt A B z₀ (hA _ (hAl hv₀)) (hB _ (hBl hv₀)) hD₀
  obtain ⟨hBel, hNe, _⟩ := hPoint z₀ hv₀ hD₀ hSmall.self_of_nhds
  obtain ⟨e, he₀, he, hInv⟩ := analytic_inverse_of_beltrami
    (coordinate A B) z₀ _ hF hSmall.self_of_nhds hBel hNe
  refine ⟨e, he₀, ?_, ?_, ?_⟩
  · rwa [he]
  · simpa only [he] using hInv
  · rw [he]
    have hNear := Complex.continuous_conj.continuousAt.preimage_mem_nhds (hs.mem_nhds hv₀)
    have hNearD := (solutionJet_analyticAt A z₀ (hA _ (hAl hv₀))).continuousAt.eventually_ne hD₀
    filter_upwards [hNear, hNearD, hSmall] with z hz hD hμ
    exact ⟨(hPoint z hz hD hμ).1, (hPoint z hz hD hμ).2.2⟩

end Bolza.NativeMemberBeltramiChart

#print axioms Bolza.NativeMemberBeltramiChart.wronskian_eq_one
#print axioms Bolza.NativeMemberBeltramiChart.solutionJet
#print axioms Bolza.NativeMemberBeltramiChart.coordinate
#print axioms Bolza.NativeMemberBeltramiChart.coordinate_analyticAt
#print axioms Bolza.NativeMemberBeltramiChart.coordinate_wirtinger
#print axioms Bolza.NativeMemberBeltramiChart.coordinate_beltrami
#print axioms Bolza.NativeMemberBeltramiChart.analytic_inverse_of_beltrami
#print axioms Bolza.NativeMemberBeltramiChart.exists_harmonic_chart
