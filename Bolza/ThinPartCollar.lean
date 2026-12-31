/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.SchurMass
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

@[expose] public section
noncomputable section
namespace Bolza.ThinPartCollar
open Real MeasureTheory

def width : ℝ := 249/250
def piLower : ℝ := 3141592653/1000000000
def piUpper : ℝ := 3141592654/1000000000

theorem pi_bounds : piLower < Real.pi ∧ Real.pi < piUpper := by
  constructor <;> dsimp [piLower,piUpper]
  · linarith [Real.pi_gt_d20]
  · linarith [Real.pi_lt_d20]

/-- Pinned Mathlib exponential remainder, evaluated with exact rational arithmetic. -/
theorem exp_bounds (x : ℝ) (hx : |x| ≤ 1) :
    (∑ m ∈ Finset.range 12, x^m / (m.factorial : ℝ)) - |x|^12*(13/(479001600*12)) ≤ Real.exp x ∧
    Real.exp x ≤ (∑ m ∈ Finset.range 12, x^m / (m.factorial : ℝ)) + |x|^12*(13/(479001600*12)) := by
  have h := Real.exp_bound (n := 12) hx (by norm_num)
  norm_num [Nat.factorial] at h
  exact ⟨by linarith [(abs_le.mp h).1],by linarith [(abs_le.mp h).2]⟩

theorem sinh_length_bound : Real.sinh (31/40) < (854945/1000000 : ℝ) := by
  have hp := exp_bounds (31/40) (by norm_num)
  have hn := exp_bounds (-31/40) (by norm_num)
  norm_num [Finset.sum_range_succ] at hp hn
  rw [Real.sinh_eq]
  linarith

theorem sinh_width_bound : Real.sinh width < (1169039/1000000 : ℝ) := by
  have hp := exp_bounds (249/250) (by norm_num)
  have hn := exp_bounds (-249/250) (by norm_num)
  norm_num [Finset.sum_range_succ] at hp hn
  rw [width,Real.sinh_eq]
  linarith

theorem cosh_width_bound : Real.cosh width < (77/50 : ℝ) := by
  have hp := exp_bounds (249/250) (by norm_num)
  have hn := exp_bounds (-249/250) (by norm_num)
  norm_num [Finset.sum_range_succ] at hp hn
  rw [width,Real.cosh_eq]
  linarith

theorem rational_collar_product :
    (854945/1000000 : ℝ)*(1169039/1000000) = 199892809571/200000000000 ∧
      (199892809571/200000000000 : ℝ) < 1 := by norm_num

/-- Includes the short-geodesic threshold boundary; no separating case is used. -/
theorem collar_product (ell : ℝ) (hell : 0 ≤ ell) (hmax : ell ≤ 31/20) :
    Real.sinh (ell/2) * Real.sinh width < 1 := by
  have hle : Real.sinh (ell/2) ≤ Real.sinh (31/40) := Real.sinh_le_sinh.mpr (by linarith)
  have hs : 0 ≤ Real.sinh width := Real.sinh_nonneg_iff.mpr (by norm_num [width])
  have h1 := mul_le_mul_of_nonneg_right hle hs
  have h2 := mul_lt_mul_of_pos_right sinh_length_bound (by norm_num : (0:ℝ)<1169039/1000000)
  have h3 := mul_le_mul_of_nonneg_left sinh_width_bound.le
    (Real.sinh_nonneg_iff.mpr (by norm_num : (0:ℝ)≤31/40))
  nlinarith [rational_collar_product.2]

def numerator (p : ℝ) : ℝ := 1/2 + p^2/(4*width^2)
def baseDenominator (p : ℝ) : ℝ := p*(4*width^2+p^2)
def correction (ell : ℝ) : ℝ := 4*ell*width*Real.cosh width/baseDenominator Real.pi
def denominator (ell : ℝ) : ℝ := 1-correction ell

def rationalDenominator : ℝ := 1-4*(31/20)*width*(77/50)/baseDenominator piLower

theorem rational_endpoint : 0 < rationalDenominator ∧
    numerator piUpper / rationalDenominator < (3823719/1000000 : ℝ) := by
  norm_num [rationalDenominator,numerator,baseDenominator,width,piLower,piUpper]

theorem base_lower : 0 < baseDenominator piLower ∧
    baseDenominator piLower ≤ baseDenominator Real.pi := by
  have hp : 0 < piLower := by norm_num [piLower]
  have hs : piLower^2 ≤ Real.pi^2 := (sq_le_sq₀ hp.le Real.pi_pos.le).mpr pi_bounds.1.le
  constructor
  · dsimp [baseDenominator]; positivity
  · dsimp [baseDenominator]
    exact mul_le_mul pi_bounds.1.le (by linarith) (by positivity) Real.pi_pos.le

theorem denominator_lower (ell : ℝ) (hell : 0 ≤ ell) (hmax : ell ≤ 31/20) :
    rationalDenominator ≤ denominator ell := by
  have hn : 4*ell*width*Real.cosh width ≤ 4*(31/20)*width*(77/50) := by
    have h := mul_le_mul hmax cosh_width_bound.le (Real.cosh_pos width).le (by norm_num : (0:ℝ)≤31/20)
    dsimp [width] at *
    nlinarith
  have hnn : 0 ≤ 4*ell*width*Real.cosh width := by dsimp [width]; positivity
  have hc : correction ell ≤ 4*(31/20)*width*(77/50)/baseDenominator piLower :=
    (div_le_div_of_nonneg_left hnn base_lower.1 base_lower.2).trans
      (div_le_div_of_nonneg_right hn base_lower.1.le)
  dsimp [denominator,rationalDenominator]
  linarith

theorem denominator_pos (ell : ℝ) (hell : 0 ≤ ell) (hmax : ell ≤ 31/20) :
    0 < denominator ell := rational_endpoint.1.trans_le (denominator_lower ell hell hmax)

/-- The actual pi/cosh quotient is strictly below the source endpoint for every ell in the closed interval. -/
theorem endpoint_bound (ell : ℝ) (hell : 0 ≤ ell) (hmax : ell ≤ 31/20) :
    numerator Real.pi / denominator ell < (3823719/1000000 : ℝ) := by
  have hs : Real.pi^2 ≤ piUpper^2 :=
    (sq_le_sq₀ Real.pi_pos.le (by norm_num [piUpper])).mpr pi_bounds.2.le
  have hn : numerator Real.pi ≤ numerator piUpper := by
    dsimp [numerator]
    have h := div_le_div_of_nonneg_right hs (show 0 ≤ 4*width^2 by positivity)
    linarith
  have hnn : 0 ≤ numerator Real.pi := by dsimp [numerator,width]; positivity
  exact lt_of_le_of_lt
    ((div_le_div_of_nonneg_left hnn rational_endpoint.1 (denominator_lower ell hell hmax)).trans
      (div_le_div_of_nonneg_right hn rational_endpoint.1.le)) rational_endpoint.2

/-- Scalar mean subtraction: positive mass is derived from M,E,I,A budgets. -/
theorem centered_mass_lower (A M I b : ℝ) (hA : 0 < A) (hM : 0 < M)
    (hI : I^2 ≤ A*M*b) (hb : b < 1) :
    M*(1-b) ≤ M-I^2/A ∧ 0 < M-I^2/A := by
  have hd : I^2/A ≤ M*b := (div_le_iff₀ hA).mpr (by nlinarith [hI])
  have hl : M*(1-b) ≤ M-I^2/A := by linarith
  exact ⟨hl,(mul_pos hM (sub_pos.mpr hb)).trans_le hl⟩

/-- Explicit variational input for one actual admitted centered trial; this is not a surface spectral theorem. -/
theorem centered_rayleigh (lambda A M E I b N : ℝ) (hlambda : 0 ≤ lambda)
    (hA : 0 < A) (hM : 0 < M) (hI : I^2 ≤ A*M*b) (hb : b < 1)
    (hE : E ≤ M*N) (hvar : lambda*(M-I^2/A) ≤ E) :
    0 < M-I^2/A ∧ lambda ≤ N/(1-b) := by
  have hm := centered_mass_lower A M I b hA hM hI hb
  refine ⟨hm.2,(le_div_iff₀ (sub_pos.mpr hb)).mpr ?_⟩
  have ht := mul_le_mul_of_nonneg_left hm.1 hlambda
  apply le_of_not_gt
  intro hbad
  have ht2 := mul_pos hM (sub_pos.mpr hbad)
  nlinarith [ht2]

/-- Explicit form-domain variational adapter, applied to the constructed centered vector. -/
theorem form_rayleigh {V : Type*} [AddCommGroup V] [Module ℝ V]
    (M K : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (one u : V) (lambda b N : ℝ)
    (hsM : ∀ v w, M v w = M w v) (hsK : ∀ v w, K v w = K w v)
    (hconstant : ∀ v, K one v = 0) (hlambda : 0 ≤ lambda)
    (hA : 0 < M one one) (hM : 0 < M u u)
    (hI : (M one u)^2 ≤ M one one * M u u * b) (hb : b < 1)
    (hE : K u u ≤ M u u * N)
    (hvar : ∀ v, M one v = 0 → lambda * M v v ≤ K v v) :
    0 < SchurMass.form M one u u ∧ lambda ≤ N/(1-b) := by
  have hcenter := hvar (SchurMass.center M one u)
    (SchurMass.centered_orthogonal M one (ne_of_gt hA) u)
  rw [SchurMass.energy_center K M one hsK hconstant u] at hcenter
  have hc : lambda * (M u u - (M one u)^2 / M one one) ≤ K u u := by
    have he := SchurMass.form_apply M one hsM (ne_of_gt hA) u u
    rw [← pow_two] at he
    change lambda * SchurMass.form M one u u ≤ K u u at hcenter
    rwa [he] at hcenter
  have h := centered_rayleigh lambda (M one one) (M u u) (K u u) (M one u) b N
    hlambda hA hM hI hb hE hc
  rw [SchurMass.form_apply M one hsM (ne_of_gt hA),← pow_two]
  exact h

/-- Actual L2 values provide area, moments and centered square mass; spectrum/domain realization stays explicit. -/
theorem integral_rayleigh {V X : Type*} [AddCommGroup V] [Module ℝ V] [MeasurableSpace X]
    (vol : Measure X) (e : V →ₗ[ℝ] (X → ℝ)) (he : ∀ u, MemLp (e u) 2 vol)
    (K : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (one u : V) (hOne : ∀ᵐ x ∂vol, e one x = 1)
    (lambda b N : ℝ) (hlambda : 0 ≤ lambda)
    (hsK : ∀ v w, K v w = K w v) (hconstant : ∀ v, K one v = 0)
    (hA : 0 < vol.real Set.univ) (hM : 0 < ∫ x, (e u x)^2 ∂vol)
    (hI : (∫ x, e u x ∂vol)^2 ≤ vol.real Set.univ * (∫ x, (e u x)^2 ∂vol) * b)
    (hb : b < 1) (hE : K u u ≤ (∫ x, (e u x)^2 ∂vol)*N)
    (hvar : ∀ v, (∫ x, e v x ∂vol) = 0 → lambda*(∫ x, (e v x)^2 ∂vol) ≤ K v v) :
    0 < (∫ x, (e u x)^2 ∂vol) - (∫ x, e u x ∂vol)^2 / vol.real Set.univ ∧
      lambda ≤ N/(1-b) := by
  let M := MassWeak.mass vol e he
  have hT : M one one = vol.real Set.univ := SchurMass.total_mass vol e he one hOne
  have hD : M u u = ∫ x, (e u x)^2 ∂vol := MassWeak.mass_diag vol e he u
  have hF : M one u = ∫ x, e u x ∂vol := SchurMass.first_moment vol e he one hOne u
  have h := form_rayleigh M K one u lambda b N (MassWeak.mass_symm vol e he) hsK hconstant hlambda
    (by rwa [hT]) (by rwa [hD]) (by rwa [hT,hD,hF]) hb (by rwa [hD]) (by
      intro v hv
      rw [MassWeak.mass_diag]
      apply hvar v
      rwa [SchurMass.first_moment vol e he one hOne v] at hv)
  rwa [SchurMass.schur_integral vol e he one hOne (by rw [hT]; exact ne_of_gt hA) u] at h

theorem endpoint_lt_threshold : (3823719/1000000 : ℝ) < 3838882375554/1000000000000 := by norm_num

/-- Explicit collar budgets and one admitted centered trial imply the strict thin bound.
No embedded collar, Sobolev extension or surface spectrum is postulated by this statement. -/
theorem collar_budget_rayleigh (lambda ell A M E I : ℝ) (hlambda : 0 ≤ lambda)
    (hell : 0 < ell) (hmax : ell ≤ 31/20) (hA : A = 4*Real.pi) (hM : M = ell*width)
    (hI : I^2 ≤ ell^2*16*width^2*Real.cosh width/(4*width^2+Real.pi^2))
    (hE : E ≤ M*numerator Real.pi) (hvar : lambda*(M-I^2/A) ≤ E) :
    0 < M-I^2/A ∧ lambda < 3823719/1000000 := by
  have hp : 0 < 4*width^2+Real.pi^2 := by positivity
  have hnorm : (4*Real.pi)*(ell*width)*correction ell =
      ell^2*16*width^2*Real.cosh width/(4*width^2+Real.pi^2) := by
    dsimp [correction,baseDenominator]
    field_simp [Real.pi_ne_zero,ne_of_gt hp]
    <;> ring
  have hI' : I^2 ≤ A*M*correction ell := by rw [hA,hM,hnorm]; exact hI
  have hb : correction ell < 1 := by
    have h := denominator_pos ell hell.le hmax
    dsimp [denominator] at h
    linarith
  have h := centered_rayleigh lambda A M E I (correction ell) (numerator Real.pi) hlambda
    (by rw [hA]; positivity) (by rw [hM]; norm_num [width]; positivity) hI' hb hE hvar
  exact ⟨h.1,lt_of_le_of_lt h.2 (endpoint_bound ell hell.le hmax)⟩

/-- A nonconstant centered mass/energy model exercises nonzero first moment and area. -/
theorem centered_model : (10:ℝ)-2^2/4 = 9 ∧
    ∀ lambda : ℝ, 0 ≤ lambda → lambda*9 ≤ 18 → lambda ≤ 2 := by
  constructor
  · norm_num
  · intros; linarith

end Bolza.ThinPartCollar
