/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Batteries.Tactic.OpenPrivate
import Bolza.KYBall.KYNativeZDerivativeProofs
import Bolza.KYBall.KleinDiskCoframe
import Bolza.KYBall.OctagonTrialColumns
import Bolza.KYBall.KYNativeZMassTranslate
import Bolza.KYBall.KYNativeZMassRealGeometry

/-! The four derivative rows on the real square, where `w = conj z`, `bs = conj b`, `fs = conj f` and `J` is real.
`Column.value` is `KleinDiskCoframe.fullCoframe` of the real trial `diskTrial ∘ T`, thus of the native column
`OctagonTrialColumns.column (diskToKlein u) j` (`real_columns`), and the partner of each column is its conjugate.
`sgC_real`, `ru2C_real`, `q1C_real`, `alphaC_real` write each row as the cast of one explicit real integrand.
-/

noncomputable section
set_option autoImplicit false

namespace Bolza.KYBall.KYNativeZDerivativeRows

open Complex Filter Topology
open scoped ComplexConjugate BigOperators
open KleinDiskCoframe (diskToKlein fullCoframe)
open OctagonResidualTrial (coefficients polynomial)
open OctagonTrialColumns (trialZ trialZ_eq_polynomial column swapZX swapXY)
open KYNativeZEllipseDisk (root)
open KYNativeZMassComplex (turnPartner turn_partner translate_conj)
open KYNativeZMassComplexTrial (radial klein angle polynomialC polynomial_real polynomial_conj squareTrial)
open private translate turn diskTrial from Bolza.KYBall.KYNativeZMassSum
open private translate_in_disk from Bolza.KYBall.KYNativeZMassComplex

/-! ### Conjugation -/

theorem tables_conj (s w : ℂ) : tableC (conj s) (conj w) = conj (tableC s w) ∧
    tableS (conj s) (conj w) = conj (tableS s w) ∧ tableW (conj s) (conj w) = conj (tableW s w) := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp only [tableC, tableS, tableW, map_sub, map_mul, map_pow, map_div₀, map_ofNat, map_intCast, map_natCast, map_sum]

theorem radial_conj (x y : ℂ) : radial (conj x) (conj y) = conj (radial x y) := by
  simp only [radial, map_div₀, map_sub, map_add, map_mul, map_one]

theorem klein_conj (x y : ℂ) : klein (conj x) (conj y) = conj (klein x y) := by
  simp only [klein, map_div₀, map_add, map_mul, map_one, map_ofNat]

theorem angle_conj (x y : ℂ) : angle (conj x) (conj y) = conj (angle x y) := by
  simp only [angle, klein_conj, map_div₀, map_add, map_pow, map_ofNat]

theorem arguments_conj (x y : ℂ) : sideC (conj x) (conj y) = conj (sideC x y) ∧
    angle (conj x) (conj y) ^ 2 / 4 = conj (angle x y ^ 2 / 4) := by
  constructor
  · simp only [sideC, radial_conj, map_mul, map_sub, map_one, map_pow, conj_ofReal]
  · simp only [angle_conj, map_div₀, map_pow, map_ofNat]

theorem trialPoly_conj (x y : ℂ) : trialPoly (conj x) (conj y) = conj (trialPoly x y) := by
  rw [trialPoly, trialPoly, (arguments_conj x y).1, (arguments_conj x y).2, polynomial_conj]

theorem trialDeriv_conj (x y : ℂ) : trialDeriv (conj x) (conj y) = conj (trialDeriv x y) := by
  have hS (s w : ℂ) : polynomialS (conj s) (conj w) = conj (polynomialS s w) := by
    simp only [polynomialS, tables_conj, map_div₀, map_add, map_sub, map_mul, map_pow, map_one, map_ofNat]
  have hW (s w : ℂ) : polynomialW (conj s) (conj w) = conj (polynomialW s w) := by
    simp only [polynomialW, tables_conj, map_div₀, map_add, map_sub, map_mul, map_pow, map_one, map_ofNat]
  simp only [trialDeriv, (arguments_conj x y).1, (arguments_conj x y).2, hS, hW]
  simp only [trialPoly_conj, radial_conj, klein_conj, angle_conj, map_add, map_sub, map_mul, map_div₀, map_pow, map_one, map_ofNat, conj_ofReal]

/-! ### The radial factor on the real square -/

theorem radial_real {u : ℂ} (hu : ‖u‖ < 1) :
    ∃ e : ℝ, 0 < e ∧ e = (1 - normSq u) / (1 + normSq u) ∧ radial u (conj u) = (e : ℂ) := by
  have hn : normSq u < 1 := by
    rw [normSq_eq_norm_sq]; exact pow_lt_one₀ (norm_nonneg u) hu two_ne_zero
  refine ⟨_, div_pos (sub_pos.mpr hn) (add_pos_of_pos_of_nonneg one_pos (normSq_nonneg u)), rfl, ?_⟩
  rw [radial, mul_conj]
  push_cast
  rfl

theorem one_add_ne_zero (u : ℂ) : 1 + u * conj u ≠ 0 := by
  rw [mul_conj]
  exact_mod_cast (add_pos_of_pos_of_nonneg one_pos (normSq_nonneg u)).ne'

theorem root_ofReal {e : ℝ} (he : 0 ≤ e) : root (e : ℂ) = ((e ^ (2⁻¹ : ℝ) : ℝ) : ℂ) := by
  rw [root, ofReal_cpow he]
  push_cast
  rfl

/-- On the real square `root radial ^ 3 * trialPoly` is the real degree-52 trial itself, with its sign. -/
theorem trial_real {u : ℂ} (hu : ‖u‖ < 1) :
    root (radial u (conj u)) ^ 3 * trialPoly u (conj u) = (diskTrial u : ℂ) := by
  obtain ⟨e, he, hdef, hR⟩ := radial_real hu
  have hb : (1 + normSq u : ℝ) ≠ 0 := (add_pos_of_pos_of_nonneg one_pos (normSq_nonneg u)).ne'
  let p := diskToKlein u
  have hn : p.1 ^ 2 + p.2 ^ 2 = 1 - e ^ 2 := by
    have h : u.re ^ 2 + u.im ^ 2 = normSq u := by rw [normSq_apply]; ring
    simp only [p, diskToKlein, hdef]
    field_simp
    linear_combination 4 * h
  have hK : klein u (conj u) = (p.1 : ℂ) + (p.2 : ℂ) * I := by
    rw [klein, mul_conj]
    have hbC : (1 : ℂ) + (normSq u : ℂ) ≠ 0 := by exact_mod_cast hb
    simp only [p, diskToKlein]
    push_cast
    field_simp
    linear_combination -re_add_im u
  have hK' : klein (conj u) u = (p.1 : ℂ) - (p.2 : ℂ) * I := by
    have h := klein_conj u (conj u)
    rw [conj_conj, hK] at h
    rw [h]
    simp only [map_add, map_mul, conj_ofReal, conj_I]
    ring
  have hA : angle u (conj u) = ((p.1 ^ 4 - 6 * p.1 ^ 2 * p.2 ^ 2 + p.2 ^ 4 : ℝ) : ℂ) := by
    rw [angle, hK, hK']
    push_cast
    linear_combination (6 * (p.1 : ℂ) ^ 2 * (p.2 : ℂ) ^ 2 + (p.2 : ℂ) ^ 4 * (I ^ 2 - 1)) * I_sq
  have hS : sideC u (conj u) = ((Real.sqrt 2 * (p.1 ^ 2 + p.2 ^ 2) : ℝ) : ℂ) := by
    rw [sideC, hR, hn]; push_cast; rfl
  have hP : trialPoly u (conj u) = ((polynomial (Real.sqrt 2 * (p.1 ^ 2 + p.2 ^ 2))
      ((p.1 ^ 4 - 6 * p.1 ^ 2 * p.2 ^ 2 + p.2 ^ 4) ^ 2 / 4) : ℝ) : ℂ) := by
    rw [trialPoly, hS, hA, ← polynomial_real]; push_cast; rfl
  have hpow : (e ^ (2⁻¹ : ℝ)) ^ 3 = (1 - (p.1 ^ 2 + p.2 ^ 2)) ^ (3 / 4 : ℝ) := by
    rw [hn, sub_sub_cancel, ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul he.le, ← Real.rpow_mul he.le]
    norm_num
  change _ = ((trialZ p : ℝ) : ℂ)
  rw [trialZ_eq_polynomial, hP, hR, root_ofReal he.le, ← hpow]
  push_cast
  rfl

/-! ### The real coframe derivative -/

/-- A real function that is the trace of `F (u, conj u)` has the coframe derivative `(1 - |z|^2) * ∂₁ F`. -/
theorem fullCoframe_of_trace {F : ℂ × ℂ → ℂ} {f : ℂ → ℝ} {z D₁ D₂ : ℂ} (hF : DifferentiableAt ℂ F (z, conj z))
    (h₁ : HasDerivAt (fun x => F (x, conj z)) D₁ z) (h₂ : HasDerivAt (fun y => F (z, y)) D₂ (conj z))
    (hf : (fun u => F (u, conj u)) =ᶠ[𝓝 z] fun u => (f u : ℂ)) :
    fullCoframe f z = (1 - z * conj z) * D₁ := by
  have e₁ : fderiv ℂ F (z, conj z) (1, 0) = D₁ := by
    have h := hF.hasFDerivAt.comp_hasDerivAt z ((hasDerivAt_id z).prodMk (hasDerivAt_const z (conj z)))
    exact h.unique h₁
  have e₂ : fderiv ℂ F (z, conj z) (0, 1) = D₂ := by
    have h := hF.hasFDerivAt.comp_hasDerivAt (conj z) ((hasDerivAt_const (conj z) z).prodMk (hasDerivAt_id (conj z)))
    exact h.unique h₂
  have hG : HasFDerivAt (fun u : ℂ => F (u, conj u))
      (((fderiv ℂ F (z, conj z)).restrictScalars ℝ).comp
        ((ContinuousLinearMap.id ℝ ℂ).prod (conjCLE : ℂ →L[ℝ] ℂ))) z :=
    (hF.hasFDerivAt.restrictScalars ℝ).comp z ((hasFDerivAt_id z).prodMk (conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt)
  have hC := hG.congr_of_eventuallyEq hf.symm
  have hRe : (reCLM ∘ fun u : ℂ => (f u : ℂ)) = f := by
    funext u
    exact ofReal_re (f u)
  have hr := reCLM.hasFDerivAt.comp z hC
  rw [hRe] at hr
  have hu := (ofRealCLM.hasFDerivAt.comp z hr).unique hC
  have hv (v : ℂ) : ((fderiv ℝ f z v : ℝ) : ℂ) = v * D₁ + conj v * D₂ := by
    rw [hr.fderiv]
    refine (DFunLike.congr_fun hu v).trans ?_
    change fderiv ℂ F (z, conj z) (v, conj v) = _
    rw [show ((v, conj v) : ℂ × ℂ) = v • ((1, 0) : ℂ × ℂ) + conj v • ((0, 1) : ℂ × ℂ) by simp,
      map_add, map_smul, map_smul, e₁, e₂, smul_eq_mul, smul_eq_mul]
  rw [fullCoframe, hv, hv, mul_conj]
  push_cast
  simp only [map_one, conj_I]
  linear_combination -(1 - (normSq z : ℂ)) / 2 * (D₁ - D₂) * I_sq

theorem column_differentiableAt {x y : ℂ} (h : 1 + x * y ≠ 0) (hr : radial x y ∈ slitPlane) :
    DifferentiableAt ℂ (fun p : ℂ × ℂ => root (radial p.1 p.2) ^ 3 * trialPoly p.1 p.2) (x, y) := by
  have h' : 1 + y * x ≠ 0 := by rwa [mul_comm]
  have hx : DifferentiableAt ℂ (fun p : ℂ × ℂ => p.1) (x, y) := differentiableAt_fst
  have hy : DifferentiableAt ℂ (fun p : ℂ × ℂ => p.2) (x, y) := differentiableAt_snd
  have hm : DifferentiableAt ℂ (fun p : ℂ × ℂ => p.1 * p.2) (x, y) := hx.fun_mul hy
  have hm' : DifferentiableAt ℂ (fun p : ℂ × ℂ => p.2 * p.1) (x, y) := hy.fun_mul hx
  have hd : DifferentiableAt ℂ (fun p : ℂ × ℂ => 1 + p.1 * p.2) (x, y) := hm.const_add 1
  have hd' : DifferentiableAt ℂ (fun p : ℂ × ℂ => 1 + p.2 * p.1) (x, y) := hm'.const_add 1
  have hs : DifferentiableAt ℂ (fun p : ℂ × ℂ => 1 - p.1 * p.2) (x, y) := hm.const_sub 1
  have hi : DifferentiableAt ℂ (fun p : ℂ × ℂ => (1 + p.1 * p.2)⁻¹) (x, y) := (differentiableAt_inv h).comp (x, y) hd
  have hi' : DifferentiableAt ℂ (fun p : ℂ × ℂ => (1 + p.2 * p.1)⁻¹) (x, y) := (differentiableAt_inv h').comp (x, y) hd'
  have hR : DifferentiableAt ℂ (fun p : ℂ × ℂ => radial p.1 p.2) (x, y) := by
    simpa only [radial, div_eq_mul_inv] using hs.fun_mul hi
  have hK : DifferentiableAt ℂ (fun p : ℂ × ℂ => klein p.1 p.2) (x, y) := by
    simpa only [klein, div_eq_mul_inv] using (hx.const_mul 2).fun_mul hi
  have hK' : DifferentiableAt ℂ (fun p : ℂ × ℂ => klein p.2 p.1) (x, y) := by
    simpa only [klein, div_eq_mul_inv] using (hy.const_mul 2).fun_mul hi'
  have hA : DifferentiableAt ℂ (fun p : ℂ × ℂ => angle p.1 p.2 ^ 2 / 4) (x, y) := by
    simpa only [angle, div_eq_mul_inv] using
      ((((hK.fun_pow 4).fun_add (hK'.fun_pow 4)).mul_const (2 : ℂ)⁻¹).fun_pow 2).mul_const (4 : ℂ)⁻¹
  have hS : DifferentiableAt ℂ (fun p : ℂ × ℂ => sideC p.1 p.2) (x, y) :=
    ((hR.fun_pow 2).const_sub 1).const_mul (Real.sqrt 2 : ℂ)
  have hT : DifferentiableAt ℂ (fun p : ℂ × ℂ => tableC (sideC p.1 p.2) (angle p.1 p.2 ^ 2 / 4)) (x, y) :=
    DifferentiableAt.fun_sum fun j _ => DifferentiableAt.fun_sum fun i _ =>
      (((hS.sub_const (3 / 5)).fun_pow i).const_mul _).fun_mul (hA.fun_pow j)
  have hQ : DifferentiableAt ℂ (fun p : ℂ × ℂ =>
      ((1 - sideC p.1 p.2) * (2 - sideC p.1 p.2) ^ 2 + angle p.1 p.2 ^ 2 / 4) / 4000000000) (x, y) := by
    simpa only [div_eq_mul_inv] using
      (((hS.const_sub 1).fun_mul ((hS.const_sub 2).fun_pow 2)).fun_add hA).mul_const (4000000000 : ℂ)⁻¹
  exact ((hR.cpow_const hr).fun_pow 3).fun_mul (hQ.fun_mul hT)

theorem differentiableAt_pair {H : ℂ × ℂ → ℂ} {T U : ℂ → ℂ} {z w : ℂ} (hH : DifferentiableAt ℂ H (T z, U w))
    (hT : DifferentiableAt ℂ T z) (hU : DifferentiableAt ℂ U w) :
    DifferentiableAt ℂ (fun p : ℂ × ℂ => H (T p.1, U p.2)) (z, w) :=
  hH.comp (z, w) ((hT.comp (z, w) differentiableAt_fst).prodMk (hU.comp (z, w) differentiableAt_snd))

/-- `Column.value` is the full coframe derivative of the real trial `diskTrial ∘ T`. -/
theorem Frame.coframe {c : Column} {T U : ℂ → ℂ} {z : ℂ} (f : Frame c T U z (conj z))
    (hU : ∀ u, U (conj u) = conj (T u)) (hT : ‖T z‖ < 1) :
    fullCoframe (fun u => diskTrial (T u)) z = c.value := by
  obtain ⟨e, he, -, hR⟩ := radial_real hT
  have hr : radial (T z) (U (conj z)) ∈ slitPlane := by rw [hU, hR]; exact ofReal_mem_slitPlane.mpr he
  have hn : 1 + T z * U (conj z) ≠ 0 := by rw [hU]; exact one_add_ne_zero _
  have hr' : radial c.x c.y ∈ slitPlane := by rwa [f.x_eq, f.y_eq]
  have hn' : 1 + c.x * c.y ≠ 0 := by rwa [f.x_eq, f.y_eq]
  obtain ⟨D, hD, hDv⟩ := f.value hn' hr'
  obtain ⟨E, hE, -⟩ := f.values hn' hr'
  obtain ⟨A, hA, -⟩ := f.left
  obtain ⟨B, hB, -⟩ := f.right
  have hF := differentiableAt_pair (column_differentiableAt hn hr) hA.differentiableAt hB.differentiableAt
  rw [← hDv]
  refine fullCoframe_of_trace hF hD hE ?_
  filter_upwards [hA.continuousAt.norm.eventually_lt continuousAt_const hT] with u hu
  simp only [hU]
  exact trial_real hu

/-! ### The columns on the real square -/

/-- The partner of a column is its conjugate. -/
structure Trace (c : Column) : Prop where
  y_eq : c.y = conj c.x
  phases_eq : c.phases = conj c.phase
  disk : ‖c.x‖ < 1

namespace Trace
variable {c : Column}

theorem derivs (h : Trace c) : c.derivs = conj c.deriv := by
  rw [Column.derivs, Column.deriv, h.y_eq, h.phases_eq, map_mul, ← trialDeriv_conj, conj_conj]

theorem values (h : Trace c) : c.values = conj c.value := by
  obtain ⟨e, he, -, hR⟩ := radial_real h.disk
  rw [Column.values, Column.value, h.derivs, h.y_eq, hR, root_ofReal he.le, map_mul, conj_ofReal]

/-- The column square: the derivative of the square of the real trial. -/
theorem square (h : Trace c) : c.square = 2 * (diskTrial c.x : ℂ) * c.value := by
  have hs : root (radial c.x (conj c.x)) ^ 2 = radial c.x (conj c.x) := cpow_nat_inv_pow _ two_ne_zero
  rw [Column.square, Column.value, h.y_eq, ← trial_real h.disk]
  linear_combination -(2 * trialPoly c.x (conj c.x) * c.deriv) *
    (root (radial c.x (conj c.x)) ^ 2 + radial c.x (conj c.x)) * hs

theorem squares (h : Trace c) : c.squares = conj c.square := by
  have hs : root (radial c.x (conj c.x)) ^ 2 = radial c.x (conj c.x) := cpow_nat_inv_pow _ two_ne_zero
  rw [h.square, map_mul, map_mul, map_ofNat, conj_ofReal, ← h.values, Column.squares, Column.values, h.y_eq,
    ← trial_real h.disk]
  linear_combination -(2 * trialPoly c.x (conj c.x) * c.derivs) *
    (root (radial c.x (conj c.x)) ^ 2 + radial c.x (conj c.x)) * hs

theorem gradient (h : Trace c) (hp : c.phase * c.phases = 1) : c.gradient = (normSq c.value : ℂ) := by
  rw [gradient_eq hp, h.values, mul_conj]

end Trace

theorem shiftV_ne_zero {u : ℂ} (hu : ‖u‖ < 1) : 1 - shiftV * u ≠ 0 := by
  have h2 : Real.sqrt 2 < 2 := (Real.sqrt_lt' two_pos).mpr (by norm_num)
  have hv : ‖shiftV‖ ≤ 1 := by
    rw [shiftV, norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.sqrt_le_one.mpr (by linarith)
  intro h
  have h1 : ‖shiftV * u‖ = 1 := by rw [← sub_eq_zero.mp h, norm_one]
  rw [norm_mul] at h1
  nlinarith [norm_nonneg u, norm_nonneg shiftV]

theorem turn_norm (z : ℂ) : ‖turn z‖ = ‖z‖ := by
  have h : ((‖turn z‖ : ℂ)) ^ 2 = (‖z‖ : ℂ) ^ 2 := by
    rw [← mul_conj', ← mul_conj', ← turn_partner, turn_mul]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by exact_mod_cast h)

theorem translatePhase_conj (x y : ℂ) : translatePhase (conj x) (conj y) = conj (translatePhase x y) := by
  simp only [translatePhase, shiftV, map_div₀, map_sub, map_one, map_mul, conj_ofReal]

variable {z : ℂ}

theorem traceX (hz : ‖z‖ < 1) : Trace (columnX z (conj z)) := by
  refine ⟨translate_conj z, ?_, translate_in_disk hz⟩
  have h := translatePhase_conj z (conj z)
  rwa [conj_conj] at h

theorem traceY (hz : ‖z‖ < 1) : Trace (columnY z (conj z)) := by
  refine ⟨?_, ?_, translate_in_disk ((turn_norm z).trans_lt hz)⟩
  · simp only [columnY, turn_partner, translate_conj]
  · have h := translatePhase_conj (turn z) (conj (turn z))
    have h1 := turn_partner 1
    rw [map_one] at h1
    rw [conj_conj] at h
    simp only [columnY, turn_partner, map_mul, h1, ← h]

theorem traceZ (hz : ‖z‖ < 1) : Trace (columnZ z (conj z)) := ⟨rfl, (map_one _).symm, hz⟩

/-- The three real coframe derivatives, in the column order `X, Y, Z`. -/
def realX (z : ℂ) : ℂ := fullCoframe (fun u => diskTrial (translate u)) z
def realY (z : ℂ) : ℂ := fullCoframe (fun u => diskTrial (translate (turn u))) z
def realZ (z : ℂ) : ℂ := fullCoframe diskTrial z

theorem valueX (hz : ‖z‖ < 1) : (columnX z (conj z)).value = realX z :=
  ((frameX (shiftV_ne_zero hz) (shiftV_ne_zero (by rwa [norm_conj]))).coframe translate_conj
    (translate_in_disk hz)).symm

theorem valueY (hz : ‖z‖ < 1) : (columnY z (conj z)).value = realY z := by
  have ht : ‖turn z‖ < 1 := (turn_norm z).trans_lt hz
  refine ((frameY (shiftV_ne_zero ht) (shiftV_ne_zero ?_)).coframe (fun u => ?_) (translate_in_disk ht)).symm
  · rwa [turn_partner, norm_conj]
  · rw [turn_partner, translate_conj]

theorem valueZ (hz : ‖z‖ < 1) : (columnZ z (conj z)).value = realZ z :=
  (frameZ.coframe (fun _ => rfl) hz).symm

theorem fullCoframe_congr {f g : ℂ → ℝ} (h : f =ᶠ[𝓝 z] g) : fullCoframe f z = fullCoframe g z := by
  rw [fullCoframe, fullCoframe, h.fderiv_eq]

theorem trial_reflect (x y : ℝ) : trialZ (swapZX (x, -y)) = trialZ (swapZX (x, y)) := by
  have h2 (a : ℝ) : (-a) ^ 2 = a ^ 2 := by ring
  have h4 (a : ℝ) : (-a) ^ 4 = a ^ 4 := by ring
  simp only [trialZ_eq_polynomial, swapZX, OctagonTrialColumns.swapDenominator, mul_neg, neg_div, h2, h4]

/-- The three trials are the native columns at the Klein point of `u`. -/
theorem trial_columns {u : ℂ} (hu : ‖u‖ < 1) : diskTrial (translate u) = column (diskToKlein u) 0 ∧
    diskTrial (translate (turn u)) = column (diskToKlein u) 1 ∧ diskTrial u = column (diskToKlein u) 2 := by
  refine ⟨KYNativeZMassTranslate.trialZ_readout u hu, ?_, rfl⟩
  have ht : diskToKlein (turn u) = _ := (KYNativeZMassRealGeometry.turned_klein u).2
  refine (KYNativeZMassTranslate.trialZ_readout (turn u) ((turn_norm u).trans_lt hu)).trans ?_
  rw [ht, ← neg_sub, neg_div, trial_reflect]
  rfl

/-- `realX, realY, realZ` are the full coframe derivatives of the native columns. -/
theorem real_columns (hz : ‖z‖ < 1) : realX z = fullCoframe (fun u => column (diskToKlein u) 0) z ∧
    realY z = fullCoframe (fun u => column (diskToKlein u) 1) z ∧
    realZ z = fullCoframe (fun u => column (diskToKlein u) 2) z := by
  have h : ∀ᶠ u in 𝓝 z, ‖u‖ < 1 := continuous_norm.continuousAt.eventually_lt continuousAt_const hz
  exact ⟨fullCoframe_congr (h.mono fun _ hu => (trial_columns hu).1),
    fullCoframe_congr (h.mono fun _ hu => (trial_columns hu).2.1),
    fullCoframe_congr (h.mono fun _ hu => (trial_columns hu).2.2)⟩

/-- The coframe derivatives of the three trial squares. -/
def realX2 (z : ℂ) : ℂ := 2 * (diskTrial (translate z) : ℂ) * realX z
def realY2 (z : ℂ) : ℂ := 2 * (diskTrial (translate (turn z)) : ℂ) * realY z
def realZ2 (z : ℂ) : ℂ := 2 * (diskTrial z : ℂ) * realZ z

theorem squareX (hz : ‖z‖ < 1) : (columnX z (conj z)).square = realX2 z := by
  rw [(traceX hz).square, valueX hz]; rfl
theorem squareY (hz : ‖z‖ < 1) : (columnY z (conj z)).square = realY2 z := by
  rw [(traceY hz).square, valueY hz]; rfl
theorem squareZ (hz : ‖z‖ < 1) : (columnZ z (conj z)).square = realZ2 z := by
  rw [(traceZ hz).square, valueZ hz]; rfl

/-! ### The four rows -/

/-- Row `SG`: the field square times the sum of the three squared gradients. -/
theorem sgC_real (J : ℝ) (b f : ℂ) (hz : ‖z‖ < 1) :
    sgC J z (conj z) b (conj b) f (conj f) = ((J * (2 * normSq f * (1 + normSq b) ^ 2) *
      (normSq (realX z) + normSq (realY z) + normSq (realZ z)) : ℝ) : ℂ) := by
  have hw : ‖conj z‖ < 1 := by rwa [norm_conj]
  have ht : ‖turn z‖ < 1 := (turn_norm z).trans_lt hz
  have hp : ‖turnPartner (conj z)‖ < 1 := by rwa [turn_partner, norm_conj]
  rw [sgC, (traceX hz).gradient (phaseX (shiftV_ne_zero hz) (shiftV_ne_zero hw)),
    (traceY hz).gradient (phaseY (shiftV_ne_zero ht) (shiftV_ne_zero hp)), (traceZ hz).gradient phaseZ,
    valueX hz, valueY hz, valueZ hz, fieldSquare, mul_conj, mul_assoc 2 f, mul_conj]
  push_cast
  ring

/-- Row `RU2`: the three squared differences of the gradients of the trial squares. -/
theorem ru2C_real (J : ℝ) (hz : ‖z‖ < 1) :
    ru2C J z (conj z) = ((J * (normSq (realY2 z - realZ2 z) + normSq (realZ2 z - realX2 z) +
      normSq (realX2 z - realY2 z)) / 3 : ℝ) : ℂ) := by
  simp only [ru2C, (traceX hz).squares, (traceY hz).squares, (traceZ hz).squares, squareX hz, squareY hz, squareZ hz,
    ← map_sub, mul_conj]
  push_cast
  rfl

theorem fields_conj (b f : ℂ) : fieldXs b f = conj (fieldX (conj b) (conj f)) ∧
    fieldYs b f = conj (fieldY (conj b) (conj f)) ∧ fieldZs b f = conj (fieldZ (conj b) (conj f)) := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp only [fieldX, fieldY, fieldZ, fieldXs, fieldYs, fieldZs, map_mul, map_sub, map_add, map_pow, map_one,
      map_ofNat, conj_conj, conj_I]
  ring

/-- Row `Q1`: a real part. -/
theorem q1C_real (J : ℝ) (b f : ℂ) (hz : ‖z‖ < 1) :
    q1C J z (conj z) b (conj b) f (conj f) = ((-(2 * J / 3) *
      (fieldX (conj b) (conj f) * realX z * (realY2 z - realZ2 z) +
        fieldY (conj b) (conj f) * realY z * (realZ2 z - realX2 z) +
        fieldZ (conj b) (conj f) * realZ z * (realX2 z - realY2 z)).re : ℝ) : ℂ) := by
  simp only [q1C, (traceX hz).squares, (traceY hz).squares, (traceZ hz).squares, (traceX hz).values, (traceY hz).values,
    (traceZ hz).values, squareX hz, squareY hz, squareZ hz, valueX hz, valueY hz, valueZ hz, fields_conj b f]
  push_cast
  rw [re_eq_add_conj]
  simp only [map_add, map_mul, map_sub]
  ring

/-- Row `alpha`: an imaginary part. -/
theorem alphaC_real (J : ℝ) (b f : ℂ) (hz : ‖z‖ < 1) :
    alphaC J z (conj z) b (conj b) f (conj f) = ((2 * J / 3 *
      (fieldZ (conj b) (conj f) * realX z * realY z + fieldX (conj b) (conj f) * realY z * realZ z +
        fieldY (conj b) (conj f) * realZ z * realX z).im : ℝ) : ℂ) := by
  simp only [alphaC, (traceX hz).values, (traceY hz).values, (traceZ hz).values, valueX hz, valueY hz, valueZ hz,
    fields_conj b f]
  push_cast
  rw [im_eq_sub_conj]
  simp only [map_add, map_mul]
  field_simp
  ring

end Bolza.KYBall.KYNativeZDerivativeRows
#print axioms Bolza.KYBall.KYNativeZDerivativeRows.trial_real
#print axioms Bolza.KYBall.KYNativeZDerivativeRows.fullCoframe_of_trace
#print axioms Bolza.KYBall.KYNativeZDerivativeRows.Frame.coframe
#print axioms Bolza.KYBall.KYNativeZDerivativeRows.Trace.values
#print axioms Bolza.KYBall.KYNativeZDerivativeRows.Trace.squares
#print axioms Bolza.KYBall.KYNativeZDerivativeRows.valueX
#print axioms Bolza.KYBall.KYNativeZDerivativeRows.valueY
#print axioms Bolza.KYBall.KYNativeZDerivativeRows.valueZ
#print axioms Bolza.KYBall.KYNativeZDerivativeRows.real_columns
#print axioms Bolza.KYBall.KYNativeZDerivativeRows.sgC_real
#print axioms Bolza.KYBall.KYNativeZDerivativeRows.ru2C_real
#print axioms Bolza.KYBall.KYNativeZDerivativeRows.q1C_real
#print axioms Bolza.KYBall.KYNativeZDerivativeRows.alphaC_real
