/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.NativeChamberSchwarzGerms
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Wronskian coordinates for the face-edge Euler connection. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.NativeChamberSchwarzGaussBasis

open Complex Filter Set Topology
open NativeChamberSchwarzGerms (Chart)

def gaussAt (a b c : ℝ) (f : ℂ → ℂ) (z : ℂ) : Prop :=
  z * (1-z) * deriv (deriv f) z + ((c : ℂ) - ((a : ℂ) + b + 1) * z) * deriv f z =
    (a : ℂ) * b * f z

def wronskian (f g : ℂ → ℂ) (z : ℂ) : ℂ :=
  f z * deriv g z - deriv f z * g z

private theorem wronskian_analytic {f g : ℂ → ℂ} {z : ℂ}
    (hf : AnalyticAt ℂ f z) (hg : AnalyticAt ℂ g z) : AnalyticAt ℂ (wronskian f g) z :=
  (hf.mul hg.deriv).sub (hf.deriv.mul hg)

/-- Abel's equation for any two solutions of the same Gauss equation. -/
theorem wronskian_gauss (a b c : ℝ) (f g : ℂ → ℂ) (z : ℂ)
    (hf : AnalyticAt ℂ f z) (hg : AnalyticAt ℂ g z)
    (heqF : gaussAt a b c f z) (heqG : gaussAt a b c g z) :
    z * (1-z) * deriv (wronskian f g) z =
      -((c : ℂ) - ((a : ℂ) + b + 1) * z) * wronskian f g z := by
  have hF := hf.differentiableAt.hasDerivAt
  have hG := hg.differentiableAt.hasDerivAt
  have hD := (hF.mul hg.deriv.differentiableAt.hasDerivAt).sub
    (hf.deriv.differentiableAt.hasDerivAt.mul hG)
  change HasDerivAt (wronskian f g) _ z at hD
  rw [hD.deriv]
  unfold gaussAt at heqF heqG
  unfold wronskian
  linear_combination f z * heqG - g z * heqF

private theorem wronskian_ratio_hasDerivAt (a b c : ℝ) (f g k l : ℂ → ℂ) (z : ℂ)
    (hf : AnalyticAt ℂ f z) (hg : AnalyticAt ℂ g z)
    (hk : AnalyticAt ℂ k z) (hl : AnalyticAt ℂ l z)
    (hF : gaussAt a b c f z) (hG : gaussAt a b c g z)
    (hK : gaussAt a b c k z) (hL : gaussAt a b c l z)
    (hz : z * (1-z) ≠ 0) (hW : wronskian f g z ≠ 0) :
    HasDerivAt (fun w => wronskian k l w / wronskian f g w) 0 z := by
  have h := ((wronskian_analytic hk hl).differentiableAt.hasDerivAt).div
    ((wronskian_analytic hf hg).differentiableAt.hasDerivAt) hW
  have h₁ := wronskian_gauss a b c k l z hk hl hK hL
  have h₂ := wronskian_gauss a b c f g z hf hg hF hG
  have he : (z * (1-z)) *
      (deriv (wronskian k l) z * wronskian f g z - wronskian k l z * deriv (wronskian f g) z) = 0 := by
    linear_combination wronskian f g z * h₁ - wronskian k l z * h₂
  have hn := (mul_eq_zero.mp he).resolve_left hz
  change HasDerivAt (fun w => wronskian k l w / wronskian f g w) _ z at h
  simpa only [hn, zero_div] using h

/-- An analytic solution is a constant linear combination of a pair with
nonzero Wronskian throughout a connected region away from the poles. -/
theorem basis_span (a b c : ℝ) (U : Set ℂ) (hOpen : IsOpen U) (hConn : IsPreconnected U)
    (z₀ : ℂ) (h₀ : z₀ ∈ U) (f g k : ℂ → ℂ)
    (hf : AnalyticOnNhd ℂ f U) (hg : AnalyticOnNhd ℂ g U) (hk : AnalyticOnNhd ℂ k U)
    (hF : ∀ z ∈ U, gaussAt a b c f z) (hG : ∀ z ∈ U, gaussAt a b c g z)
    (hK : ∀ z ∈ U, gaussAt a b c k z)
    (hPole : ∀ z ∈ U, z * (1-z) ≠ 0) (hW : ∀ z ∈ U, wronskian f g z ≠ 0) :
    ∃ A B : ℂ, ∀ z ∈ U, k z = A * f z + B * g z := by
  let L := fun z => wronskian k g z / wronskian f g z
  let R := fun z => wronskian f k z / wronskian f g z
  have hL (z : ℂ) (hz : z ∈ U) : HasDerivAt L 0 z :=
    wronskian_ratio_hasDerivAt a b c f g k g z
      (hf z hz) (hg z hz) (hk z hz) (hg z hz) (hF z hz) (hG z hz) (hK z hz) (hG z hz)
      (hPole z hz) (hW z hz)
  have hR (z : ℂ) (hz : z ∈ U) : HasDerivAt R 0 z :=
    wronskian_ratio_hasDerivAt a b c f g f k z
      (hf z hz) (hg z hz) (hf z hz) (hk z hz) (hF z hz) (hG z hz) (hF z hz) (hK z hz)
      (hPole z hz) (hW z hz)
  have hLc (z : ℂ) (hz : z ∈ U) : L z = L z₀ :=
    hOpen.is_const_of_deriv_eq_zero hConn
      (fun w hw => (hL w hw).differentiableAt.differentiableWithinAt)
      (fun w hw => (hL w hw).deriv) hz h₀
  have hRc (z : ℂ) (hz : z ∈ U) : R z = R z₀ :=
    hOpen.is_const_of_deriv_eq_zero hConn
      (fun w hw => (hR w hw).differentiableAt.differentiableWithinAt)
      (fun w hw => (hR w hw).deriv) hz h₀
  refine ⟨L z₀, R z₀, ?_⟩
  intro z hz
  rw [← hLc z hz, ← hRc z hz]
  dsimp only [L, R]
  field_simp [hW z hz]
  unfold wronskian
  ring

private theorem reflect_arg_deriv (w : ℂ) :
    HasDerivAt (fun v : ℂ => 1-v) (-1) w := by
  simpa only [id_eq] using (hasDerivAt_id w).const_sub (1 : ℂ)

private theorem reflect_hasDerivAt (f : ℂ → ℂ) (w : ℂ) (hw : AnalyticAt ℂ f (1-w)) :
    HasDerivAt (fun v => f (1-v)) (-deriv f (1-w)) w := by
  have h := hw.differentiableAt.hasDerivAt.comp (h := fun v : ℂ => 1-v) w (reflect_arg_deriv w)
  change HasDerivAt (fun v => f (1-v)) _ w at h
  simpa only [mul_neg, mul_one] using h

/-- Reflecting the argument across one half changes the lower Gauss
parameter from `a+b+1-c` to `c`. -/
theorem gauss_reflect (a b c : ℝ) (f : ℂ → ℂ) (z : ℂ)
    (hf : AnalyticAt ℂ f (1-z)) (hGauss : gaussAt a b (a+b+1-c) f (1-z)) :
    gaussAt a b c (fun w => f (1-w)) z := by
  have hNear : ∀ᶠ w in 𝓝 z, AnalyticAt ℂ f (1-w) :=
    (reflect_arg_deriv z).continuousAt.eventually hf.eventually_analyticAt
  have hEq : deriv (fun w => f (1-w)) =ᶠ[𝓝 z] fun w => -deriv f (1-w) :=
    hNear.mono fun w hw => (reflect_hasDerivAt f w hw).deriv
  have hSecond : HasDerivAt (deriv (fun w => f (1-w))) (deriv (deriv f) (1-z)) z := by
    have h := ((hf.deriv.differentiableAt.hasDerivAt.comp
      (h := fun v : ℂ => 1-v) z (reflect_arg_deriv z)).neg).congr_of_eventuallyEq hEq
    simpa only [Function.comp_apply, mul_neg, mul_one, neg_neg] using h
  unfold gaussAt at hGauss ⊢
  rw [(reflect_hasDerivAt f z hf).deriv, hSecond.deriv]
  push_cast at hGauss
  linear_combination hGauss

/-- The actual lower Euler row satisfies the chart's Gauss equation. -/
theorem lower_gauss (q : Chart) (z : ℂ) (hz : z.re < 1) :
    gaussAt q.a q.b q.c q.lowerEuler z := by
  have hg : 0 ≤ q.a ∧ 0 < q.b ∧ 0 < q.c-q.b := by
    cases q <;> norm_num [Chart.a, Chart.b, Chart.c, Chart.alpha₂, Chart.alpha₃,
      Chart.order, Chart.secondOrder, Chart.thirdOrder]
  exact ThinPartVertexEulerGauss.euler_gauss _ _ _ hg.1 hg.2.1 hg.2.2 z hz

private theorem edge_a : Chart.edge.a = Chart.face.a := by
  norm_num [Chart.a, Chart.c, Chart.alpha₂, Chart.alpha₃,
    Chart.order, Chart.secondOrder, Chart.thirdOrder]

private theorem edge_b : Chart.edge.b = Chart.face.b := by
  norm_num [Chart.b, Chart.c, Chart.alpha₂, Chart.alpha₃,
    Chart.order, Chart.secondOrder, Chart.thirdOrder]

private theorem edge_c : Chart.edge.c = Chart.face.a + Chart.face.b + 1 - Chart.face.c := by
  norm_num [Chart.a, Chart.b, Chart.c, Chart.alpha₂, Chart.alpha₃,
    Chart.order, Chart.secondOrder, Chart.thirdOrder]

/-- The edge lower row, reflected by `t ↦ 1−t`, solves the actual face
equation on the common vertical strip. -/
theorem reflected_edge_lower_gauss (z : ℂ) (hz : 0 < z.re) :
    gaussAt Chart.face.a Chart.face.b Chart.face.c (fun w => Chart.edge.lowerEuler (1-w)) z := by
  have hRe : (1-z).re < 1 := by simp only [sub_re, one_re]; linarith
  have he := lower_gauss Chart.edge (1-z) hRe
  rw [edge_a, edge_b, edge_c] at he
  exact gauss_reflect _ _ _ _ z (Chart.edge.lower_analytic _ hRe) he

/-- The second Frobenius solution uses the same power as the runner's quotient. -/
def frobeniusUpper (q : Chart) (z : ℂ) : ℂ :=
  z ^ (1 - (q.c : ℂ)) * q.upperEuler z

theorem frobenius_analytic (q : Chart) (z : ℂ) (hz : z.re < 1) (hcut : z ∈ slitPlane) :
    AnalyticAt ℂ (frobeniusUpper q) z := by
  let d : ℂ := 1 - (q.c : ℂ)
  have he : (fun w => ThinPartVertexDensityFactor.power w d) =ᶠ[𝓝 z] (fun w => w ^ d) := by
    filter_upwards [isOpen_slitPlane.mem_nhds hcut] with w hw
    exact (cpow_def_of_ne_zero (slitPlane_ne_zero hw) d).symm
  exact ((ThinPartVertexDensityFactor.power_analytic z d hcut).congr he).mul
    (q.upper_analytic z hz)

private theorem cpow_deriv (d z : ℂ) (hcut : z ∈ slitPlane) :
    HasDerivAt (fun w : ℂ => w ^ d) (d * z ^ (d-1)) z := by
  simpa only [id_eq, mul_one] using (hasDerivAt_id z).cpow_const (c := d) hcut

private theorem frobenius_hasDerivAt (q : Chart) (z : ℂ) (hz : z.re < 1)
    (hcut : z ∈ slitPlane) :
    HasDerivAt (frobeniusUpper q)
      ((1 - (q.c : ℂ)) * z ^ (1 - (q.c : ℂ) - 1) * q.upperEuler z +
        z ^ (1 - (q.c : ℂ)) * deriv q.upperEuler z) z :=
  (cpow_deriv _ z hcut).mul ((q.upper_analytic z hz).differentiableAt.hasDerivAt)

/-- The Frobenius power transports a shifted Gauss solution to the
original equation away from the slit. -/
theorem gauss_frobenius (a b c : ℝ) (H : ℂ → ℂ) (z : ℂ) (hcut : z ∈ slitPlane)
    (hAnalytic : AnalyticAt ℂ H z)
    (hGauss : gaussAt (b + 1 - c) (a + 1 - c) (2 - c) H z) :
    gaussAt a b c (fun w => w ^ (1 - (c : ℂ)) * H w) z := by
  let d : ℂ := 1 - (c : ℂ)
  let F : ℂ → ℂ := fun w => w ^ d * H w
  change gaussAt a b c F z
  have hH := hAnalytic.differentiableAt.hasDerivAt
  have hH' := hAnalytic.deriv.differentiableAt.hasDerivAt
  have hDeriv (w : ℂ) (hc : w ∈ slitPlane) (hh : AnalyticAt ℂ H w) :
      HasDerivAt F (d * w^(d-1)*H w + w^d*deriv H w) w :=
    (cpow_deriv d w hc).mul hh.differentiableAt.hasDerivAt
  have hFirst := (hDeriv z hcut hAnalytic).deriv
  have hNear : deriv F =ᶠ[𝓝 z] (fun w => d * w^(d-1)*H w + w^d*deriv H w) := by
    filter_upwards [isOpen_slitPlane.mem_nhds hcut, hAnalytic.eventually_analyticAt]
      with w hc hh
    exact (hDeriv w hc hh).deriv
  have hSecond := ((((cpow_deriv (d-1) z hcut).const_mul d).mul hH).add
    ((cpow_deriv d z hcut).mul hH')).congr_of_eventuallyEq hNear
  have hD2 : deriv (deriv F) z =
      d * ((d-1) * z^((d-1)-1)) * H z + d * z^(d-1) * deriv H z +
        (d * z^(d-1) * deriv H z + z^d * deriv (deriv H) z) := hSecond.deriv
  have hpw (e : ℂ) : z^(e-1) = z^e/z := by
    rw [cpow_sub _ _ (slitPlane_ne_zero hcut), cpow_one]
  rw [hpw (d-1), hpw d] at hD2
  rw [hpw d] at hFirst
  unfold gaussAt at hGauss
  have hA : ((b+1-c : ℝ) : ℂ) = (b : ℂ) + d := by dsimp [d]; push_cast; ring
  have hB : ((a+1-c : ℝ) : ℂ) = (a : ℂ) + d := by dsimp [d]; push_cast; ring
  have hC : ((2-c : ℝ) : ℂ) = 1+d := by dsimp [d]; push_cast; ring
  rw [hA, hB, hC] at hGauss
  unfold gaussAt
  rw [hD2, hFirst]
  change z * (1-z) * _ + ((c : ℂ) - ((a : ℂ) + b + 1) * z) * _ =
    (a : ℂ) * b * (z^d * H z)
  apply sub_eq_zero.mp
  calc
    _ = z^d * (z * (1-z) * deriv (deriv H) z +
        ((1+d) - (((b : ℂ)+d)+((a : ℂ)+d)+1)*z) * deriv H z -
        ((b : ℂ)+d) * ((a : ℂ)+d) * H z) := by
      field_simp [slitPlane_ne_zero hcut]
      dsimp only [d]
      ring
    _ = 0 := by rw [hGauss, sub_self, mul_zero]

/-- The actual upper row uses the exact shifts of its chart. -/
theorem frobenius_gauss (q : Chart) (z : ℂ) (hz : z.re < 1) (hcut : z ∈ slitPlane) :
    gaussAt q.a q.b q.c (frobeniusUpper q) z := by
  apply gauss_frobenius _ _ _ q.upperEuler z hcut (q.upper_analytic z hz)
  have hA : q.upperA = q.b + 1 - q.c := by unfold Chart.upperA Chart.c₂; ring
  have hB : q.upperB = q.a + 1 - q.c := by unfold Chart.upperB Chart.c₂; ring
  have hC : q.upperC = 2 - q.c := by unfold Chart.upperC Chart.c₂; ring
  rw [← hA, ← hB, ← hC]
  have hg : 0 ≤ q.upperA ∧ 0 < q.upperB ∧ 0 < q.upperC-q.upperB := by
    cases q <;> norm_num [Chart.upperA, Chart.upperB, Chart.upperC, Chart.c₂, Chart.a, Chart.b,
      Chart.c, Chart.alpha₂, Chart.alpha₃, Chart.order, Chart.secondOrder, Chart.thirdOrder]
  exact ThinPartVertexEulerGauss.euler_gauss _ _ _ hg.1 hg.2.1 hg.2.2 z hz

/-- The exact normalized Wronskian shows that neither actual chart row
is redundant on its ordinary slit. -/
theorem frobenius_wronskian_ne (q : Chart) (z : ℂ) (hz : z.re < 1)
    (hcut : z ∈ slitPlane) : wronskian q.lowerEuler (frobeniusUpper q) z ≠ 0 := by
  let d : ℂ := 1 - (q.c : ℂ)
  have hp : z^d = z^(d-1) * z := by
    calc
      z^d = z^((d-1)+1) := by congr 1 <;> ring
      _ = _ := by rw [cpow_add _ _ (slitPlane_ne_zero hcut), cpow_one]
  have he : wronskian q.lowerEuler (frobeniusUpper q) z = z^(d-1)*q.wronskian z := by
    unfold wronskian
    rw [(frobenius_hasDerivAt q z hz hcut).deriv, frobeniusUpper]
    change _ * (d * z^(d-1) * _ + z^d * _) - _ * (z^d * _) = _
    rw [hp]
    unfold Chart.wronskian
    dsimp only [d]
    ring
  have hd : d ≠ 0 := by cases q <;> norm_num [d, Chart.c, Chart.order]
  rw [he, q.wronskian_formula z hz]
  have hpne : z^(d-1) ≠ 0 := by
    rw [cpow_def_of_ne_zero (slitPlane_ne_zero hcut)]
    exact exp_ne_zero _
  exact mul_ne_zero hpne (div_ne_zero hd (ThinPartVertexDensityFactor.power_ne _ _))

/-- The actual face rows are constant linear combinations of the two
reflected edge rows throughout the common strip. -/
theorem face_edge_span :
    ∃ A B C D : ℂ, ∀ z : ℂ, 0 < z.re → z.re < 1 →
      Chart.face.lowerEuler z =
        A * Chart.edge.lowerEuler (1-z) + B * frobeniusUpper Chart.edge (1-z) ∧
      frobeniusUpper Chart.face z =
        C * Chart.edge.lowerEuler (1-z) + D * frobeniusUpper Chart.edge (1-z) := by
  let U : Set ℂ := {z | 0 < z.re ∧ z.re < 1}
  let f : ℂ → ℂ := fun w => Chart.edge.lowerEuler (1-w)
  let g : ℂ → ℂ := fun w => frobeniusUpper Chart.edge (1-w)
  have hOpen : IsOpen U :=
    (isOpen_lt continuous_const continuous_re).inter (isOpen_lt continuous_re continuous_const)
  have hConn : IsPreconnected U :=
    ((convex_Ioo (0 : ℝ) 1).linear_preimage Complex.reCLM.toLinearMap).isPreconnected
  have h₀ : (1/2 : ℂ) ∈ U := by norm_num [U, div_re, normSq_apply]
  have hRe (z : ℂ) (hz : z ∈ U) : (1-z).re < 1 := by
    simp only [sub_re, one_re]
    linarith [show 0 < z.re from hz.1]
  have hCut (z : ℂ) (hz : z ∈ U) : z ∈ slitPlane :=
    mem_slitPlane_iff.mpr (Or.inl hz.1)
  have hCutR (z : ℂ) (hz : z ∈ U) : 1-z ∈ slitPlane :=
    mem_slitPlane_iff.mpr (Or.inl (by
      simp only [sub_re, one_re]
      linarith [show z.re < 1 from hz.2]))
  have hfEdge (z : ℂ) (hz : z ∈ U) := Chart.edge.lower_analytic (1-z) (hRe z hz)
  have hgEdge (z : ℂ) (hz : z ∈ U) :=
    frobenius_analytic Chart.edge (1-z) (hRe z hz) (hCutR z hz)
  have hf : AnalyticOnNhd ℂ f U := by
    intro z hz
    exact (hfEdge z hz).comp (f := fun w : ℂ => 1-w) (x := z) (by fun_prop)
  have hg : AnalyticOnNhd ℂ g U := by
    intro z hz
    exact (hgEdge z hz).comp (f := fun w : ℂ => 1-w) (x := z) (by fun_prop)
  have hF (z : ℂ) (hz : z ∈ U) : gaussAt Chart.face.a Chart.face.b Chart.face.c f z :=
    reflected_edge_lower_gauss z hz.1
  have hG (z : ℂ) (hz : z ∈ U) : gaussAt Chart.face.a Chart.face.b Chart.face.c g z := by
    have he := frobenius_gauss Chart.edge (1-z) (hRe z hz) (hCutR z hz)
    rw [edge_a, edge_b, edge_c] at he
    exact gauss_reflect _ _ _ _ z (hgEdge z hz) he
  have hPole (z : ℂ) (hz : z ∈ U) : z * (1-z) ≠ 0 :=
    mul_ne_zero (slitPlane_ne_zero (hCut z hz)) (slitPlane_ne_zero (hCutR z hz))
  have hW (z : ℂ) (hz : z ∈ U) : wronskian f g z ≠ 0 := by
    have he : wronskian f g z = -wronskian Chart.edge.lowerEuler (frobeniusUpper Chart.edge) (1-z) := by
      unfold wronskian
      dsimp only [f, g]
      rw [(reflect_hasDerivAt _ z (hfEdge z hz)).deriv, (reflect_hasDerivAt _ z (hgEdge z hz)).deriv]
      ring
    rw [he]
    exact neg_ne_zero.mpr (frobenius_wronskian_ne Chart.edge (1-z) (hRe z hz) (hCutR z hz))
  have hSpan (k : ℂ → ℂ) (hk : AnalyticOnNhd ℂ k U)
      (hK : ∀ z ∈ U, gaussAt Chart.face.a Chart.face.b Chart.face.c k z) :=
    basis_span _ _ _ U hOpen hConn (1/2) h₀ f g k hf hg hk hF hG hK hPole hW
  obtain ⟨A, B, hL⟩ := hSpan Chart.face.lowerEuler
    (fun z hz => Chart.face.lower_analytic z hz.2) (fun z hz => lower_gauss Chart.face z hz.2)
  obtain ⟨C, D, hU⟩ := hSpan (frobeniusUpper Chart.face)
    (fun z hz => frobenius_analytic Chart.face z hz.2 (hCut z hz))
    (fun z hz => frobenius_gauss Chart.face z hz.2 (hCut z hz))
  exact ⟨A, B, C, D, fun z hz₀ hz₁ => ⟨hL z ⟨hz₀, hz₁⟩, hU z ⟨hz₀, hz₁⟩⟩⟩

end Bolza.NativeChamberSchwarzGaussBasis

#print axioms Bolza.NativeChamberSchwarzGaussBasis.wronskian_gauss
#print axioms Bolza.NativeChamberSchwarzGaussBasis.basis_span
#print axioms Bolza.NativeChamberSchwarzGaussBasis.gauss_reflect
#print axioms Bolza.NativeChamberSchwarzGaussBasis.lower_gauss
#print axioms Bolza.NativeChamberSchwarzGaussBasis.reflected_edge_lower_gauss
#print axioms Bolza.NativeChamberSchwarzGaussBasis.frobenius_gauss
#print axioms Bolza.NativeChamberSchwarzGaussBasis.frobenius_wronskian_ne
#print axioms Bolza.NativeChamberSchwarzGaussBasis.face_edge_span

#print axioms Bolza.NativeChamberSchwarzGaussBasis.gauss_frobenius
