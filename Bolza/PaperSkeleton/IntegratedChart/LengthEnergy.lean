/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.IntegratedChart.LengthHexagon
import Bolza.HyperbolicPolygons.FanCoverage
import Bolza.PaperSkeleton.SurfaceTheta.DoubleTrial.KleinNativeVolume
import Bolza.WPNativeBeltramiDifferential
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.LinearAlgebra.Complex.Determinant
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-! The derivative and the energy of the length map `nativeMap`: positive orientation, positive
determinant and one bound `k < 1` for the coefficient almost everywhere, and the integral of the
distortion as four integrals over `(0, 1)²`. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.IntegratedChart.LengthMap
open Real unitInterval HyperbolicPolygons.Coordinates HyperbolicPolygons.Lines HyperbolicPolygons.Hexagon HyperbolicPolygons.Area
open HyperbolicPants.Gluing SurfaceTheta.DoubleTrial.KleinDensity WPNativeBeltramiDifferential MeasureTheory
open scoped UpperHalfPlane Topology ENNReal NNReal

/-! ## The orientation of `native` -/

def det3 (X Y Z : Vec) : ℝ := X.1 * (Y.2.1 * Z.2.2 - Y.2.2 * Z.2.1) - X.2.1 * (Y.1 * Z.2.2 - Y.2.2 * Z.1) + X.2.2 * (Y.1 * Z.2.1 - Y.2.1 * Z.1)

theorem determinant_coord (x p q : ℍ) : ThinPartTriangleSquare.determinant x p q = 2 * x.im * p.im * q.im * det3 (coord x) (coord p) (coord q) := by
  have := x.im_ne_zero; have := p.im_ne_zero; have := q.im_ne_zero
  simp only [ThinPartTriangleSquare.determinant, ThinPartNativeHalfspaces.coordinates, det3, coord]; field_simp; ring

namespace HalfLengths
variable (H : HalfLengths)

theorem det3_comb (X Y Z : ℝ × (ℝ × ℝ)) (q q' s t s' t' u w : ℝ) :
    det3 (vec (q • (s • X + t • Y))) (vec (q • (s' • X + t' • Y))) (vec (q' • (u • Y + w • Z))) = q ^ 2 * q' * w * (s * t' - t * s') * det3 (vec X) (vec Y) (vec Z) := by
  simp only [det3, vec, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring

/-- **`native` has the positive orientation of main.** -/
theorem native_orientation : 0 < HyperbolicPolygons.FanCoverage.orientation H.native := by
  change 0 < ThinPartTriangleSquare.determinant (H.cuffPoint 0 0) (H.cuffPoint 0 1) (H.cuffPoint 1 0)
  rw [determinant_coord, coord_cuffPoint, coord_cuffPoint, coord_cuffPoint]
  have e : det3 (vec (H.N 0)) (vec (H.N 1)) (vec (H.N 2)) = H.τ * (H.g 0 + H.g 1 + H.g 2) := by
    rw [← H.cross_next 0, ← H.cross_next 1, ← H.cross_next 2]
    change det3 ((H.n 0).1, (H.n 0).2, H.τ) ((H.n 1).1, (H.n 1).2, H.τ) ((H.n 2).1, (H.n 2).2, H.τ) = H.τ * (cross (H.n 0) (H.n 1) + cross (H.n 1) (H.n 2) + cross (H.n 2) (H.n 0))
    simp only [det3, cross]; ring
  have s := sinh_pos_iff.mpr (H.pos 0); have s1 := sinh_pos_iff.mpr (H.pos 1); have c := one_lt_cosh.mpr (H.pos 0).ne'
  have G := add_pos (add_pos (H.g_pos 0) (H.g_pos 1)) (H.g_pos 2)
  rw [cuff, cuff, cuff]
  change 0 < _ * det3 (vec (_ • (_ • H.N 0 + _ • H.N 1))) (vec (_ • (_ • H.N 0 + _ • H.N 1))) (vec (_ • (_ • H.N 1 + _ • H.N 2)))
  rw [det3_comb, e]
  simp only [sub_zero, sub_self, mul_one, mul_zero, cosh_zero]
  have q : 0 < cosh (H.a 0) * cosh (H.a 0) - 1 := by nlinarith
  have := (H.cuffPoint 0 0).im_pos; have := (H.cuffPoint 0 1).im_pos; have := (H.cuffPoint 1 0).im_pos; have := H.τ_pos
  positivity

end HalfLengths

/-! ## The distortion of a real linear map of `ℂ` from its values on two vectors -/

/-- `|μ|² / (1 - |μ|²)` for the coefficient `μ` of `D`. -/
def distortion (D : ℂ →L[ℝ] ℂ) : ℝ := ‖antiPart D / linearPart D‖ ^ 2 / (1 - ‖antiPart D / linearPart D‖ ^ 2)

def cdot (z w : ℂ) : ℝ := z.re * w.re + z.im * w.im
def ccross (z w : ℂ) : ℝ := z.re * w.im - z.im * w.re

theorem realDet_eq (D : ℂ →L[ℝ] ℂ) : realDet D = (D 1).re * (D Complex.I).im - (D Complex.I).re * (D 1).im := by
  rw [realDet, ← LinearMap.det_toMatrix Complex.basisOneI, real_matrix, Matrix.det_fin_two]; simp

theorem distortion_eq {D : ℂ →L[ℝ] ℂ} {p q p' q' : ℂ} (hp : D p = p') (hq : D q = q') (h : 0 < ccross p q) (h' : 0 < ccross p' q') :
    realDet D = ccross p' q' / ccross p q ∧ 0 < realDet D ∧ ‖antiPart D / linearPart D‖ ^ 2 < 1 ∧
      distortion D = (cdot q' q' * cdot p p - 2 * cdot p' q' * cdot p q + cdot p' p' * cdot q q) / (4 * ccross p q * ccross p' q') - 1 / 2 := by
  have ex (z : ℂ) : D z = z.re • D 1 + z.im • D Complex.I := by
    conv_lhs => rw [show z = z.re • (1 : ℂ) + z.im • Complex.I by simp [Complex.real_smul]]
    rw [map_add, map_smul, map_smul]
  have dt := realDet_eq D
  set a := (D 1).re with ha; set b := (D Complex.I).re with hb; set c := (D 1).im with hc; set d := (D Complex.I).im with hd
  have p1 : p'.re = p.re * a + p.im * b := by rw [← hp, ex]; simp [ha, hb]
  have p2 : p'.im = p.re * c + p.im * d := by rw [← hp, ex]; simp [hc, hd]
  have q1 : q'.re = q.re * a + q.im * b := by rw [← hq, ex]; simp [ha, hb]
  have q2 : q'.im = q.re * c + q.im * d := by rw [← hq, ex]; simp [hc, hd]
  have k : ccross p' q' = (a * d - b * c) * ccross p q := by simp only [ccross, p1, p2, q1, q2]; ring
  have pos : 0 < a * d - b * c := by rw [k] at h'; exact (mul_pos_iff_of_pos_right h).mp h'
  have n1 : Complex.normSq (linearPart D) = ((a + d) ^ 2 + (c - b) ^ 2) / 4 := by
    simp [linearPart, Complex.normSq_apply, Complex.div_re, Complex.div_im, ← ha, ← hb, ← hc, ← hd]; ring
  have n2 : Complex.normSq (antiPart D) = ((a - d) ^ 2 + (c + b) ^ 2) / 4 := by
    simp [antiPart, Complex.normSq_apply, Complex.div_re, Complex.div_im, ← ha, ← hb, ← hc, ← hd]; ring
  have lp : 0 < Complex.normSq (linearPart D) := by rw [n1]; nlinarith [sq_nonneg (a - d), sq_nonneg (c + b)]
  have m : ‖antiPart D / linearPart D‖ ^ 2 = Complex.normSq (antiPart D) / Complex.normSq (linearPart D) := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_div]
  have lt : ‖antiPart D / linearPart D‖ ^ 2 < 1 := by rw [m, div_lt_one lp, n1, n2]; nlinarith
  refine ⟨by rw [dt, k]; field_simp, by rw [dt]; exact pos, lt, ?_⟩
  have fr : cdot q' q' * cdot p p - 2 * cdot p' q' * cdot p q + cdot p' p' * cdot q q = (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) * ccross p q ^ 2 := by
    simp only [cdot, ccross, p1, p2, q1, q2]; ring
  have df : Complex.normSq (linearPart D) - Complex.normSq (antiPart D) = a * d - b * c := by rw [n1, n2]; ring
  have : distortion D = Complex.normSq (antiPart D) / (a * d - b * c) := by
    rw [distortion, m, ← df]
    have : Complex.normSq (linearPart D) - Complex.normSq (antiPart D) ≠ 0 := by rw [df]; exact pos.ne'
    field_simp
  have h0 := h.ne'
  have sm : (a - d) ^ 2 + (c + b) ^ 2 = a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 - 2 * (a * d - b * c) := by ring
  rw [this, fr, k, n2, sm]
  generalize a * d - b * c = δ at pos
  field_simp; ring

/-! ## The four charts -/

def col (u v : ℝ × ℝ) : ℝ × ℝ →L[ℝ] ℝ × ℝ := (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight u + (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight v

theorem col_apply (u v t : ℝ × ℝ) : col u v t = t.1 • u + t.2 • v := rfl

theorem col_det (u v : ℝ × ℝ) : (col u v).det = cross u v := by
  change LinearMap.det (col u v).toLinearMap = _
  rw [← LinearMap.det_toMatrix (Module.Basis.finTwoProd ℝ), Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, col_apply, cross]; ring

theorem p_deriv_pos (H : HalfLengths) (i : Fin 3) (r : ℝ) : 0 < H.a i * sinh (H.a i) / (cosh (H.a i * (1 - r)) + cosh (H.a i * r)) ^ 2 :=
  div_pos (mul_pos (H.pos i) (sinh_pos_iff.mpr (H.pos i))) (pow_pos (H.den_pos i r) 2)

namespace HalfLengths
variable (H : HalfLengths)

/-- The index `none` is the central triangle. -/
def Z : Option (Fin 3) → ℝ × ℝ → ℝ × ℝ
  | some i, x => H.frame.trap i x.1 x.2
  | none, x => H.frame.tri x.1 x.2

/-- The weight of the second column. It is zero at the collapsed edge of the triangle. -/
def ω : Option (Fin 3) → ℝ × ℝ → ℝ
  | some _, _ => 1
  | none, x => x.1

def c (i : Fin 3) (x : ℝ × ℝ) : ℝ :=
  (1 - x.2) * H.frame.h * (H.a i * sinh (H.a i) / (cosh (H.a i * (1 - x.1)) + cosh (H.a i * x.1)) ^ 2) + x.2 * H.frame.k

def X : Option (Fin 3) → ℝ × ℝ → ℝ × ℝ
  | some i, x => (-H.c i x) • H.n i + H.c i x • H.n (i + 1)
  | none, x => (-H.frame.k) • H.n 0 + (H.frame.k * (1 - x.2)) • H.n 1 + (H.frame.k * x.2) • H.n 2

def Y : Option (Fin 3) → ℝ × ℝ → ℝ × ℝ
  | some i, x => (-H.frame.h * H.p i x.1 + H.frame.k * (1 - x.1)) • H.n i + (-H.frame.h * (1 - H.p i x.1) + H.frame.k * x.1) • H.n (i + 1)
  | none, _ => (-H.frame.k) • H.n 1 + H.frame.k • H.n 2

theorem p_contDiff (i : Fin 3) : ContDiff ℝ 1 (H.p i) := by
  have : ∀ r, cosh (H.a i * (1 - r)) + cosh (H.a i * r) ≠ 0 := fun r => (H.den_pos i r).ne'
  unfold p; fun_prop (disch := assumption)

theorem Z_contDiff (s : Option (Fin 3)) : ContDiff ℝ 1 (H.Z s) := by
  rcases s with _ | i
  · change ContDiff ℝ 1 fun x : ℝ × ℝ => (H.frame.k * (1 - x.1)) • H.n 0 + (H.frame.k * (x.1 * (1 - x.2))) • H.n 1 + (H.frame.k * (x.1 * x.2)) • H.n 2
    fun_prop
  · have := (H.p_contDiff i).comp (contDiff_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ))
    change ContDiff ℝ 1 fun x : ℝ × ℝ => ((1 - x.2) * H.frame.h * (H.p i ∘ Prod.fst) x + x.2 * H.frame.k * (1 - x.1)) • H.n i +
      ((1 - x.2) * H.frame.h * (1 - (H.p i ∘ Prod.fst) x) + x.2 * H.frame.k * x.1) • H.n (i + 1)
    fun_prop

theorem Z_deriv (s : Option (Fin 3)) (x : ℝ × ℝ) : HasFDerivAt (H.Z s) (col (H.X s x) (ω s x • H.Y s x)) x := by
  have f1 : HasFDerivAt (fun x : ℝ × ℝ => x.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) x := hasFDerivAt_fst
  have f2 : HasFDerivAt (fun x : ℝ × ℝ => x.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) x := hasFDerivAt_snd
  rcases s with _ | i
  · have a0 := ((f1.const_sub 1).const_mul H.frame.k).smul_const (H.n 0)
    have a1 := ((f1.mul (f2.const_sub 1)).const_mul H.frame.k).smul_const (H.n 1)
    have a2 := ((f1.mul f2).const_mul H.frame.k).smul_const (H.n 2)
    refine ((a0.add a1).add a2).congr_fderiv ?_
    refine ContinuousLinearMap.ext fun t => Prod.ext ?_ ?_ <;> simp [col, X, Y, ω] <;> ring
  · have dp := (H.p_hasDerivAt i x.1).comp_hasFDerivAt x f1
    have a0 := ((((f2.const_sub 1).mul_const H.frame.h).mul dp).add ((f2.mul_const H.frame.k).mul (f1.const_sub 1))).smul_const (H.n i)
    have a1 := ((((f2.const_sub 1).mul_const H.frame.h).mul (dp.const_sub 1)).add ((f2.mul_const H.frame.k).mul f1)).smul_const (H.n (i + 1))
    refine (a0.add a1).congr_fderiv ?_
    refine ContinuousLinearMap.ext fun t => Prod.ext ?_ ?_ <;> simp [col, X, Y, ω, c] <;> ring

theorem Z_strict (s : Option (Fin 3)) (x : ℝ × ℝ) : HasStrictFDerivAt (H.Z s) (col (H.X s x) (ω s x • H.Y s x)) x :=
  (H.Z_contDiff s).contDiffAt.hasStrictFDerivAt' (H.Z_deriv s x) one_ne_zero

theorem c_pos (i : Fin 3) {x : ℝ × ℝ} (h0 : 0 ≤ x.2) (h1 : x.2 ≤ 1) : 0 < H.c i x := by
  have k := H.frame.k_pos
  have A := mul_pos (k.trans H.frame.k_lt) (p_deriv_pos H i x.1)
  unfold c; rw [mul_assoc]
  rcases h1.eq_or_lt with e | h
  · rw [e]; linarith
  · exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr h) A) (mul_nonneg h0 k.le)

theorem cross_XY (s : Option (Fin 3)) (x : ℝ × ℝ) : cross (H.X s x) (H.Y s x) =
    s.elim (H.frame.k ^ 2 * (H.g 0 + H.g 1 + H.g 2)) fun i => H.c i x * (H.frame.h - H.frame.k) * H.g i := by
  rcases s with _ | i
  · change _ = H.frame.k ^ 2 * (H.g 0 + H.g 1 + H.g 2)
    rw [← H.cross_next 0, ← H.cross_next 1, ← H.cross_next 2]
    change _ = H.frame.k ^ 2 * (cross (H.n 0) (H.n 1) + cross (H.n 1) (H.n 2) + cross (H.n 2) (H.n 0))
    simp only [X, Y, cross, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
  · change cross ((-H.c i x) • H.n i + H.c i x • H.n (i + 1)) (_ • H.n i + _ • H.n (i + 1)) = H.c i x * _ * _
    rw [cross_comb, H.cross_next]; ring

theorem cross_pos (s : Option (Fin 3)) {x : ℝ × ℝ} (h0 : 0 ≤ x.2) (h1 : x.2 ≤ 1) : 0 < cross (H.X s x) (H.Y s x) := by
  rw [cross_XY]
  rcases s with _ | i
  · exact mul_pos (pow_pos H.frame.k_pos 2) (add_pos (add_pos (H.g_pos 0) (H.g_pos 1)) (H.g_pos 2))
  · exact mul_pos (mul_pos (H.c_pos i h0 h1) (sub_pos.mpr H.frame.k_lt)) (H.g_pos i)

theorem X_continuous (s : Option (Fin 3)) : Continuous (H.X s) := by
  rcases s with _ | i
  · change Continuous fun x : ℝ × ℝ => (-H.frame.k) • H.n 0 + (H.frame.k * (1 - x.2)) • H.n 1 + (H.frame.k * x.2) • H.n 2
    fun_prop
  · have : ∀ x : ℝ × ℝ, (cosh (H.a i * (1 - x.1)) + cosh (H.a i * x.1)) ^ 2 ≠ 0 := fun x => (pow_pos (H.den_pos i x.1) 2).ne'
    have hc : Continuous (H.c i) := by unfold c; fun_prop (disch := assumption)
    change Continuous fun x : ℝ × ℝ => (-H.c i x) • H.n i + H.c i x • H.n (i + 1)
    fun_prop

theorem Y_continuous (s : Option (Fin 3)) : Continuous (H.Y s) := by
  rcases s with _ | i
  · exact continuous_const
  · have := (H.p_contDiff i).continuous
    change Continuous fun x : ℝ × ℝ => (-H.frame.h * H.p i x.1 + H.frame.k * (1 - x.1)) • H.n i + (-H.frame.h * (1 - H.p i x.1) + H.frame.k * x.1) • H.n (i + 1)
    fun_prop

end HalfLengths

/-! ## The derivative of a map that is known in charts -/

/-- If `W ∘ P = Q` near `x` and the derivative of `P` is invertible, then `W` has a derivative at `P x`. -/
theorem deriv_of_charts {W : ℂ → ℂ} {P Q : ℝ × ℝ → ℂ} {P' Q' : ℝ × ℝ →L[ℝ] ℂ} {x : ℝ × ℝ} (hP : HasStrictFDerivAt P P' x) (hQ : HasFDerivAt Q Q' x)
    (he : ∀ᶠ y in 𝓝 x, W (P y) = Q y) (hd : 0 < ccross (P' (1, 0)) (P' (0, 1))) : ∃ D : ℂ →L[ℝ] ℂ, HasFDerivAt W D (P x) ∧ ∀ t, D (P' t) = Q' t := by
  have inj : Function.Injective P'.toLinearMap := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro t ht
    have ex : P' t = t.1 • P' (1, 0) + t.2 • P' (0, 1) := by
      rw [← map_smul, ← map_smul, ← map_add]; congr 1; ext <;> simp
    have ht' : t.1 • P' (1, 0) + t.2 • P' (0, 1) = 0 := ex.symm.trans ht
    have r := congrArg Complex.re ht'; have i := congrArg Complex.im ht'
    simp at r i
    unfold ccross at hd
    ext
    · refine (mul_eq_zero.mp (?_ : t.1 * _ = 0)).resolve_right hd.ne'
      linear_combination (P' (0, 1)).im * r - (P' (0, 1)).re * i
    · refine (mul_eq_zero.mp (?_ : t.2 * _ = 0)).resolve_right hd.ne'
      linear_combination (P' (1, 0)).re * i - (P' (1, 0)).im * r
  let e : (ℝ × ℝ) ≃L[ℝ] ℂ := (LinearEquiv.ofInjectiveOfFinrankEq P'.toLinearMap inj (by simp [Complex.finrank_real_complex])).toContinuousLinearEquiv
  have ee : (e : ℝ × ℝ →L[ℝ] ℂ) = P' := by ext <;> rfl
  have hP2 : HasStrictFDerivAt P (e : ℝ × ℝ →L[ℝ] ℂ) x := by rw [ee]; exact hP
  have t := hP2.localInverse_tendsto
  have fix := hP2.localInverse_apply_image
  refine ⟨Q'.comp (e.symm : ℂ →L[ℝ] ℝ × ℝ), ?_, fun t => ?_⟩
  · have hQ2 : HasFDerivAt Q Q' (hP2.localInverse P e x (P x)) := by rw [fix]; exact hQ
    refine (hQ2.comp (P x) hP2.to_localInverse.hasFDerivAt).congr_of_eventuallyEq ?_
    filter_upwards [t.eventually he, hP2.eventually_right_inverse] with y h1 h2
    rw [← h2]; simpa only [Function.comp, h2] using h1
  · change Q' (e.symm (P' t)) = _
    rw [← ee]; exact congrArg Q' (e.symm_apply_apply t)

/-! ## The chart into the upper half-plane -/

def toC : ℝ × ℝ →L[ℝ] ℂ := (Complex.equivRealProdCLM.symm : ℝ × ℝ →L[ℝ] ℂ)

theorem toC_re (p : ℝ × ℝ) : (toC p).re = p.1 := by simp [toC]
theorem toC_im (p : ℝ × ℝ) : (toC p).im = p.2 := by simp [toC]

theorem coe_lift (p : ℝ × ℝ) (hp : 0 < d p) : ((lift p hp : ℍ) : ℂ) = toC (coordinates p) :=
  Complex.ext (toC_re _).symm (toC_im _).symm

theorem d_eq (p : ℝ × ℝ) : d p = 1 - dot p p := by simp only [d, dot]; ring

theorem coordinates_strict {p : ℝ × ℝ} (hp : 0 < d p) : HasStrictFDerivAt coordinates (differential p) p := by
  refine ContDiffAt.hasStrictFDerivAt' (n := 1) ?_ (coordinates_hasFDerivAt p hp) one_ne_zero
  have h1 : ContDiffAt ℝ 1 (fun p : ℝ × ℝ => 1 - p.2) p := by fun_prop
  have h2 : ContDiffAt ℝ 1 (fun p : ℝ × ℝ => 1 - p.1 * p.1 - p.2 * p.2) p := by fun_prop
  have n := (denominator_pos p hp).ne'
  exact (contDiffAt_fst.div h1 n).prodMk ((h2.sqrt hp.ne').div h1 n)

theorem cross_map (L : ℝ × ℝ →L[ℝ] ℝ × ℝ) (u v : ℝ × ℝ) : cross (L u) (L v) = L.det * cross u v := by
  rw [← col_det, ← col_det]
  have : col (L u) (L v) = L.comp (col u v) := by
    refine ContinuousLinearMap.ext fun t => ?_
    rw [ContinuousLinearMap.comp_apply, col_apply, col_apply, map_add, map_smul, map_smul]
  rw [this]; exact LinearMap.det_comp _ _

/-- The height of the point with Klein coordinates `p`. -/
def height2 (p : ℝ × ℝ) : ℝ := (coordinates p).2 ^ 2

theorem height2_pos {p : ℝ × ℝ} (hp : 0 < d p) : 0 < height2 p := pow_pos (lift p hp).im_pos 2

theorem cdot_chart {p : ℝ × ℝ} (hp : 0 < d p) (u v : ℝ × ℝ) : cdot (toC (differential p u)) (toC (differential p v)) = height2 p * gram p u v := by
  have h := pullback_metric p u v hp
  rw [(coordinates_hasFDerivAt p hp).fderiv, ThinPartFermi.upperMetric, lift_im, div_eq_iff (pow_ne_zero 2 (lift p hp).im_ne_zero : (coordinates p).2 ^ 2 ≠ 0)] at h
  simp only [cdot, toC_re, toC_im]
  rw [h, gram, d_eq]; simp only [dot, height2]; ring

theorem ccross_chart {p : ℝ × ℝ} (hp : 0 < d p) (u v : ℝ × ℝ) :
    ccross (toC (differential p u)) (toC (differential p v)) = height2 p * (1 / (d p * √(d p)) * cross u v) := by
  have h : (differential p).det = 1 / (√(d p) * denominator p ^ 2) := by
    rw [← jacobian_det p hp, (coordinates_hasFDerivAt p hp).fderiv]
  have e : ccross (toC (differential p u)) (toC (differential p v)) = cross (differential p u) (differential p v) := by
    simp only [ccross, cross, toC_re, toC_im]
  have n := (denominator_pos p hp).ne'; have s := (sqrt_pos.mpr hp).ne'
  rw [e, cross_map, h, height2]; simp only [coordinates]; field_simp
  rw [sq_sqrt hp.le]; ring

/-! ## The closed squares -/

abbrev closedSq : Set (ℝ × ℝ) := Set.Icc 0 1 ×ˢ Set.Icc 0 1
abbrev openSq : Set (ℝ × ℝ) := Set.Ioo 0 1 ×ˢ Set.Ioo 0 1

theorem op_sq : openSq ⊆ closedSq := Set.prod_mono Set.Ioo_subset_Icc_self Set.Ioo_subset_Icc_self
theorem op_open : IsOpen openSq := isOpen_Ioo.prod isOpen_Ioo
theorem sq_compact : IsCompact closedSq := isCompact_Icc.prod isCompact_Icc

def param : Option (Fin 3) → {x : ℝ × ℝ // x ∈ closedSq} → Frame.Squares
  | some i, x => .inl (i, ⟨x.1.1, x.2.1⟩, ⟨x.1.2, x.2.2⟩)
  | none, x => .inr (⟨x.1.1, x.2.1⟩, ⟨x.1.2, x.2.2⟩)

theorem ω_pos (s : Option (Fin 3)) {x : ℝ × ℝ} (hx : x ∈ openSq) : 0 < HalfLengths.ω s x := by
  rcases s with _ | i
  · exact hx.1.1
  · exact one_pos

namespace HalfLengths
variable (H H' : HalfLengths)

theorem map_param (s : Option (Fin 3)) (x) : H.frame.map (param s x) = H.Z s x.1 := by rcases s with _ | i <;> rfl

theorem Z_mem (s : Option (Fin 3)) {x : ℝ × ℝ} (hx : x ∈ closedSq) : H.Z s x ∈ H.frame.hexagon := ⟨param s ⟨x, hx⟩, H.map_param s ⟨x, hx⟩⟩

theorem Z_d (s : Option (Fin 3)) {x : ℝ × ℝ} (hx : x ∈ closedSq) : 0 < d (H.Z s x) := H.d_pos (H.Z_mem s hx)

/-- The four charts of the closed hexagon in the upper half-plane. -/
def Φ (s : Option (Fin 3)) (x : ℝ × ℝ) : ℂ := toC (coordinates (H.Z s x))

theorem pointOf_param (s : Option (Fin 3)) (x) : (((H.pointOf (param s x)).1 : ℍ) : ℂ) = H.Φ s x.1 := by
  rw [Φ, ← H.map_param]; exact coe_lift _ (H.d_pos (H.frame.toHexagon (param s x)).2)

/-- The area density of the chart `s` for the weight `ω`. -/
def J (s : Option (Fin 3)) (x : ℝ × ℝ) : ℝ := 1 / (d (H.Z s x) * √(d (H.Z s x))) * cross (H.X s x) (H.Y s x)

def G (s : Option (Fin 3)) (x u v : ℝ × ℝ) : ℝ := gram (H.Z s x) u v

/-- `J_l tr(G_l⁻¹ G_B)` in the frame `X, Y`. -/
def num (s : Option (Fin 3)) (x : ℝ × ℝ) : ℝ :=
  (H'.G s x (H'.Y s x) (H'.Y s x) * H.G s x (H.X s x) (H.X s x) - 2 * H'.G s x (H'.X s x) (H'.Y s x) * H.G s x (H.X s x) (H.Y s x)
    + H'.G s x (H'.X s x) (H'.X s x) * H.G s x (H.Y s x) (H.Y s x)) / H'.J s x

/-- The distortion of the length map in the chart `s`. -/
def ρ (s : Option (Fin 3)) (x : ℝ × ℝ) : ℝ := num H H' s x / (4 * H.J s x) - 1 / 2

theorem J_pos (s : Option (Fin 3)) {x : ℝ × ℝ} (hx : x ∈ closedSq) : 0 < H.J s x := by
  have h := H.Z_d s hx
  exact mul_pos (one_div_pos.mpr (mul_pos h (sqrt_pos.mpr h))) (H.cross_pos s hx.2.1 hx.2.2)

def Φ' (s : Option (Fin 3)) (x : ℝ × ℝ) : ℝ × ℝ →L[ℝ] ℂ := toC.comp ((differential (H.Z s x)).comp (col (H.X s x) (ω s x • H.Y s x)))

theorem Φ_strict (s : Option (Fin 3)) {x : ℝ × ℝ} (hx : x ∈ closedSq) : HasStrictFDerivAt (H.Φ s) (H.Φ' s x) x :=
  toC.hasStrictFDerivAt.comp x ((coordinates_strict (H.Z_d s hx)).comp x (H.Z_strict s x))

theorem Φ'_one (s : Option (Fin 3)) (x : ℝ × ℝ) : H.Φ' s x (1, 0) = toC (differential (H.Z s x) (H.X s x)) ∧
    H.Φ' s x (0, 1) = toC (differential (H.Z s x) (ω s x • H.Y s x)) := by
  constructor <;> simp [Φ', col_apply]

variable {H H'}

/-- **The derivative of the length map** at the inner points of the four pieces. -/
theorem deriv_at {W : ℂ → ℂ} (hW : ∀ z : Piece H.native, W (z.1 : ℂ) = ((H.nativeMap H' z).1 : ℂ)) (s : Option (Fin 3)) {x : ℝ × ℝ} (hx : x ∈ openSq) :
    ∃ D : ℂ →L[ℝ] ℂ, HasFDerivAt W D (H.Φ s x) ∧ (∀ t, D (H.Φ' s x t) = H'.Φ' s x t) ∧ 0 < realDet D ∧ ‖antiPart D / linearPart D‖ ^ 2 < 1 ∧ distortion D = ρ H H' s x := by
  have hq := op_sq hx
  have w := ω_pos s hx
  have hd := H.Z_d s hq; have hd' := H'.Z_d s hq
  have cr (K : HalfLengths) (hd : 0 < d (K.Z s x)) : ccross (K.Φ' s x (1, 0)) (K.Φ' s x (0, 1)) = height2 (K.Z s x) * (ω s x * K.J s x) := by
    rw [(K.Φ'_one s x).1, (K.Φ'_one s x).2, ccross_chart hd, J]
    simp only [cross, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
  have cp (K : HalfLengths) (hd : 0 < d (K.Z s x)) : 0 < ccross (K.Φ' s x (1, 0)) (K.Φ' s x (0, 1)) := by
    rw [cr K hd]; exact mul_pos (height2_pos hd) (mul_pos w (K.J_pos s hq))
  have he : ∀ᶠ y in 𝓝 x, W (H.Φ s y) = H'.Φ s y := by
    filter_upwards [op_open.mem_nhds hx] with y hy
    rw [← H.pointOf_param s ⟨y, op_sq hy⟩, hW, nativeMap_apply, H'.pointOf_param]
  obtain ⟨D, h1, h2⟩ := deriv_of_charts (H.Φ_strict s hq) (H'.Φ_strict s hq).hasFDerivAt he (cp H hd)
  obtain ⟨-, k2, k3, k4⟩ := distortion_eq (h2 (1, 0)) (h2 (0, 1)) (cp H hd) (cp H' hd')
  refine ⟨D, h1, h2, k2, k3, k4.trans ?_⟩
  have a := (height2_pos hd).ne'; have a' := (height2_pos hd').ne'; have b := (H.J_pos s hq).ne'; have b' := (H'.J_pos s hq).ne'; have w' := w.ne'
  rw [cr H hd, cr H' hd']
  simp only [(H.Φ'_one s x).1, (H.Φ'_one s x).2, (H'.Φ'_one s x).1, (H'.Φ'_one s x).2, cdot_chart hd, cdot_chart hd']
  have g1 (z u v : ℝ × ℝ) (t : ℝ) : gram z u (t • v) = t * gram z u v := by simp only [gram, dot_smul_right]; ring
  have g2 (z u v : ℝ × ℝ) (t : ℝ) : gram z (t • u) v = t * gram z u v := by simp only [gram, dot, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
  simp only [g1, g2, ρ, num, G]
  field_simp
  try ring

end HalfLengths

instance : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure := by rw [Measure.volume_eq_prod]; infer_instance

namespace HalfLengths
variable (H H' : HalfLengths)

/-! ## The area formula -/

theorem Z_inj {s s' : Option (Fin 3)} {x x' : ℝ × ℝ} (hx : x ∈ openSq) (hx' : x' ∈ openSq) (e : H.Z s x = H.Z s' x') : s = s' ∧ x = x' := by
  have e' := (H.frame.map_eq_iff (param s ⟨x, op_sq hx⟩) (param s' ⟨x', op_sq hx'⟩)).mp (by rw [map_param, map_param]; exact e)
  have n {x : ℝ × ℝ} (hx : x ∈ openSq) : (⟨x.2, (op_sq hx).2⟩ : I) ≠ 1 := fun h => (hx.2.2).ne (congrArg Subtype.val h)
  rcases s with _ | i <;> rcases s' with _ | j <;> simp only [param, Frame.code, n hx, n hx', if_false, reduceCtorEq, Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq, Subtype.mk.injEq] at e'
  · have a := congrFun e' 0; have b := congrFun e' 2
    simp at a b
    refine ⟨rfl, Prod.ext a ?_⟩
    rw [a] at b; exact mul_left_cancel₀ hx'.1.1.ne' b
  · exact ⟨by rw [e'.1], Prod.ext e'.2.1 e'.2.2⟩

theorem hexagon_iUnion : H.frame.hexagon = ⋃ s, H.Z s '' closedSq := by
  ext z
  simp only [Set.mem_iUnion, Set.mem_image]
  constructor
  · rintro ⟨⟨i, r, v⟩ | ⟨r, v⟩, rfl⟩
    · exact ⟨some i, (r, v), ⟨r.2, v.2⟩, rfl⟩
    · exact ⟨none, (r, v), ⟨r.2, v.2⟩, rfl⟩
  · rintro ⟨s, x, hx, rfl⟩; exact H.Z_mem s hx

theorem hexagon_compact : IsCompact H.frame.hexagon := by
  rw [hexagon_iUnion]; exact isCompact_iUnion fun s => sq_compact.image (H.Z_contDiff s).continuous

theorem sq_diff : volume (closedSq \ openSq) = 0 := by
  have h : (openSq : Set (ℝ × ℝ)) =ᵐ[volume] closedSq := Measure.set_prod_ae_eq Ioo_ae_eq_Icc Ioo_ae_eq_Icc
  exact (ae_eq_set.mp h).2

/-- The boundary lines of the four pieces. -/
def cuts : Set (ℝ × ℝ) := ⋃ s, H.Z s '' (closedSq \ openSq)

theorem cuts_null : volume H.cuts = 0 :=
  measure_iUnion_null fun s => addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume
    ((H.Z_contDiff s).differentiable one_ne_zero).differentiableOn sq_diff

theorem hexagon_sub : H.frame.hexagon ⊆ (⋃ s, H.Z s '' openSq) ∪ H.cuts := by
  rw [hexagon_iUnion, cuts, ← Set.iUnion_union_distrib]
  refine Set.iUnion_mono fun s => ?_
  rw [← Set.image_union, Set.union_sdiff_cancel op_sq]

theorem hexagon_ae : H.frame.hexagon =ᵐ[volume] ⋃ s, H.Z s '' openSq := by
  refine ae_eq_set.mpr ⟨measure_mono_null (fun z hz => (H.hexagon_sub hz.1).resolve_left hz.2) H.cuts_null, ?_⟩
  rw [Set.sdiff_eq_empty.mpr, measure_empty]
  rw [hexagon_iUnion]; exact Set.iUnion_mono fun s => Set.image_mono op_sq

theorem coe_eq (z : ℍ) : (z : ℂ) = toC (coordinates (project z)) := by
  rw [← coe_lift _ (project_d_pos z), lift_project]

theorem region_measurable : MeasurableSet (HyperbolicPolygons.Area.region H.native) := by
  have : HyperbolicPolygons.Area.region H.native = project ⁻¹' H.frame.hexagon := Set.ext H.mem_region
  rw [this]; exact (H.hexagon_compact.isClosed.preimage project_continuous).measurableSet

/-- **The area formula of the four charts** for each nonnegative function. -/
theorem lintegral_region (g : ℂ → ℝ≥0∞) : ∫⁻ z in HyperbolicPolygons.Area.region H.native, g (z : ℂ) =
    ∑ s, ∫⁻ x in openSq, ENNReal.ofReal (ω s x * H.J s x) * g (H.Φ s x) := by
  have hm := H.hexagon_compact.isClosed.measurableSet
  have hs : H.frame.hexagon ⊆ {p : ℝ × ℝ | 0 < d p} := fun p hp => H.d_pos hp
  have a1 : ∫⁻ z in HyperbolicPolygons.Area.region H.native, g (z : ℂ) = ∫⁻ z : ℍ, H.frame.hexagon.indicator (fun p => g (toC (coordinates p))) (project z) := by
    rw [← lintegral_indicator H.region_measurable]
    refine lintegral_congr fun z => ?_
    by_cases h : z ∈ HyperbolicPolygons.Area.region H.native
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem ((H.mem_region z).mp h), ← coe_eq]
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem fun k => h ((H.mem_region z).mpr k)]
  have a2 : ∀ p : ℝ × ℝ, ENNReal.ofReal (1 / (d p * √(d p))) * H.frame.hexagon.indicator (fun p => g (toC (coordinates p))) p =
      H.frame.hexagon.indicator (fun p => ENNReal.ofReal (1 / (d p * √(d p))) * g (toC (coordinates p))) p := by
    intro p
    by_cases h : p ∈ H.frame.hexagon
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem h]
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h, mul_zero]
  have inj (s) : Set.InjOn (H.Z s) openSq := fun x hx y hy e => (H.Z_inj hx hy e).2
  have mo (s) : MeasurableSet (H.Z s '' openSq) := op_open.measurableSet.image_of_continuousOn_injOn (H.Z_contDiff s).continuous.continuousOn (inj s)
  have dis : Pairwise (Function.onFun Disjoint fun s => H.Z s '' openSq) := by
    intro s s' ne
    refine Set.disjoint_left.mpr ?_
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, e⟩
    exact ne (H.Z_inj hy hx e).1.symm
  rw [a1, SurfaceTheta.DoubleTrial.KleinNativeVolume.project_lintegral, lintegral_congr a2, setLIntegral_indicator hm, Set.inter_eq_left.mpr hs,
    setLIntegral_congr H.hexagon_ae, lintegral_iUnion mo dis, tsum_fintype]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul volume op_open.measurableSet (fun x _ => (H.Z_deriv s x).hasFDerivWithinAt) (inj s)]
  refine setLIntegral_congr_fun op_open.measurableSet fun x hx => ?_
  have w := ω_pos s hx; have q := op_sq hx; have hd := H.Z_d s q
  have e : |(col (H.X s x) (ω s x • H.Y s x)).det| = ω s x * cross (H.X s x) (H.Y s x) := by
    have : cross (H.X s x) (ω s x • H.Y s x) = ω s x * cross (H.X s x) (H.Y s x) := by simp only [cross, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
    rw [col_det, this, abs_of_pos (mul_pos w (H.cross_pos s q.2.1 q.2.2))]
  rw [e, ← mul_assoc, ← ENNReal.ofReal_mul (mul_pos w (H.cross_pos s q.2.1 q.2.2)).le]
  congr 2
  rw [J]; ring

/-- Almost each point of the closed hexagon is an inner point of one piece. -/
theorem ae_open : ∀ᵐ z : ℍ ∂(volume : Measure ℍ).restrict (HyperbolicPolygons.Area.region H.native), ∃ s, ∃ x ∈ openSq, (z : ℂ) = H.Φ s x := by
  rw [ae_restrict_iff' H.region_measurable]
  set N := toMeasurable volume H.cuts with hN
  have N0 : volume N = 0 := (measure_toMeasurable _).trans H.cuts_null
  have Nm : MeasurableSet N := measurableSet_toMeasurable _ _
  have key : ∀ᵐ z : ℍ, project z ∉ N := by
    refine measure_eq_zero_iff_ae_notMem.mp (?_ : volume (project ⁻¹' N) = 0)
    rw [← lintegral_indicator_one (Nm.preimage project_continuous.measurable)]
    have := SurfaceTheta.DoubleTrial.KleinNativeVolume.project_lintegral (N.indicator 1)
    refine this.trans ?_
    · refine lintegral_eq_zero_of_ae_eq_zero (ae_restrict_of_ae ?_)
      have : ∀ᵐ p ∂(volume : Measure (ℝ × ℝ)), p ∉ N := measure_eq_zero_iff_ae_notMem.mp N0
      filter_upwards [this] with p hp
      rw [Set.indicator_of_notMem hp]; exact mul_zero _
  filter_upwards [key] with z hz hr
  have h := (H.hexagon_sub ((H.mem_region z).mp hr)).resolve_right fun h => hz (subset_toMeasurable _ _ h)
  obtain ⟨s, x, hx, e⟩ := Set.mem_iUnion.mp h
  exact ⟨s, x, hx, by rw [coe_eq, ← e]; rfl⟩

end HalfLengths

namespace HalfLengths
variable (H H' : HalfLengths)

/-! ## The integral of the distortion and one bound for the coefficient -/

theorem ω_continuous (s : Option (Fin 3)) : Continuous (ω s) := by
  rcases s with _ | i
  · exact continuous_fst
  · exact continuous_const

theorem G_continuousOn (s : Option (Fin 3)) {u v : ℝ × ℝ → ℝ × ℝ} (hu : Continuous u) (hv : Continuous v) : ContinuousOn (fun x => H.G s x (u x) (v x)) closedSq := by
  have hz := (H.Z_contDiff s).continuous
  have n (x) (hx : x ∈ closedSq) : 1 - dot (H.Z s x) (H.Z s x) ≠ 0 := by rw [← d_eq]; exact (H.Z_d s hx).ne'
  have c {u v : ℝ × ℝ → ℝ × ℝ} (hu : Continuous u) (hv : Continuous v) : Continuous fun x => dot (u x) (v x) := by unfold dot; fun_prop
  have cd : Continuous fun x => 1 - dot (H.Z s x) (H.Z s x) := continuous_const.sub (c hz hz)
  exact ((c hu hv).continuousOn.div cd.continuousOn n).add (((c hz hu).mul (c hz hv)).continuousOn.div (cd.pow 2).continuousOn fun x hx => pow_ne_zero 2 (n x hx))

theorem J_continuousOn (s : Option (Fin 3)) : ContinuousOn (H.J s) closedSq := by
  have hz := (H.Z_contDiff s).continuous
  have hx := H.X_continuous s; have hy := H.Y_continuous s
  have cd : Continuous fun x => d (H.Z s x) := by unfold d; fun_prop
  have cc : Continuous fun x => cross (H.X s x) (H.Y s x) := by unfold cross; fun_prop
  exact (continuousOn_const.div (cd.mul cd.sqrt).continuousOn fun x hx => (mul_pos (H.Z_d s hx) (sqrt_pos.mpr (H.Z_d s hx))).ne').mul cc.continuousOn

theorem num_continuousOn (s : Option (Fin 3)) : ContinuousOn (num H H' s) closedSq := by
  have a (K : HalfLengths) := K.G_continuousOn s (K.X_continuous s) (K.X_continuous s)
  have b (K : HalfLengths) := K.G_continuousOn s (K.X_continuous s) (K.Y_continuous s)
  have c (K : HalfLengths) := K.G_continuousOn s (K.Y_continuous s) (K.Y_continuous s)
  exact ((((c H').mul (a H)).sub ((continuousOn_const.mul (b H')).mul (b H))).add ((a H').mul (c H))).div (H'.J_continuousOn s) fun x hx => (H'.J_pos s hx).ne'

/-- The distortion is bounded on the four closed squares. -/
theorem ρ_bound : ∃ M, 0 ≤ M ∧ ∀ s, ∀ x ∈ closedSq, ρ H H' s x ≤ M := by
  have c (s) : ContinuousOn (ρ H H' s) closedSq :=
    ((num_continuousOn H H' s).div (continuousOn_const.mul (H.J_continuousOn s)) fun x hx => (mul_pos four_pos (H.J_pos s hx)).ne').sub continuousOn_const
  choose M hM using fun s => sq_compact.bddAbove_image (c s)
  refine ⟨∑ s, |M s|, Finset.sum_nonneg fun _ _ => abs_nonneg _, fun s x hx => ?_⟩
  exact ((hM s (Set.mem_image_of_mem _ hx)).trans (le_abs_self _)).trans (Finset.single_le_sum (f := fun s => |M s|) (fun _ _ => abs_nonneg _) (Finset.mem_univ s))

variable {H H'}

/-- **One bound for the coefficient of the length map.** Almost everywhere on the hexagon each map `W` of the plane that is equal to `nativeMap` there
has a derivative with positive determinant and with `|μ| ≤ k < 1`. -/
theorem exists_coeff_bound : ∃ k : ℝ, 0 < k ∧ k < 1 ∧ ∀ W : ℂ → ℂ, (∀ z : Piece H.native, W (z.1 : ℂ) = ((H.nativeMap H' z).1 : ℂ)) →
    ∀ᵐ z : ℍ ∂(volume : Measure ℍ).restrict (HyperbolicPolygons.Area.region H.native), DifferentiableAt ℝ W z ∧ 0 < realDet (fderiv ℝ W z) ∧
      ‖antiPart (fderiv ℝ W z) / linearPart (fderiv ℝ W z)‖ ≤ k := by
  obtain ⟨M, M0, hM⟩ := ρ_bound H H'
  have q0 : 0 < (M + 1) / (M + 2) := by positivity
  have q1 : (M + 1) / (M + 2) < 1 := by rw [div_lt_one (by linarith)]; linarith
  refine ⟨√((M + 1) / (M + 2)), sqrt_pos.mpr q0, by rw [sqrt_lt' one_pos]; linarith, fun W hW => ?_⟩
  filter_upwards [H.ae_open] with z hz
  obtain ⟨s, x, hx, e⟩ := hz
  obtain ⟨D, h1, -, h3, h4, h5⟩ := deriv_at hW s hx
  rw [e, h1.fderiv]
  refine ⟨h1.differentiableAt, h3, le_sqrt_of_sq_le ?_⟩
  have := h5.trans_le (hM s x (op_sq hx))
  rw [distortion, div_le_iff₀ (sub_pos.mpr h4)] at this
  rw [le_div_iff₀ (by linarith)]
  nlinarith

theorem distortion_measurable (W : ℂ → ℂ) : Measurable fun z : ℍ => distortion (fderiv ℝ W z) := by
  have h : Measurable fun z : ℍ => fderiv ℝ W z := (measurable_fderiv ℝ W).comp UpperHalfPlane.measurable_coe
  have a : Continuous (antiPart) := by unfold antiPart; fun_prop
  have b : Continuous (linearPart) := by unfold linearPart; fun_prop
  have c := (((a.measurable.comp h).div (b.measurable.comp h)).norm).pow_const 2
  exact c.div (measurable_const.sub c)

/-- **The energy of the length map.** The integral of the distortion over the closed hexagon in the area of the upper half-plane is the sum of the
four integrals over the parameter squares. -/
theorem energy {W : ℂ → ℂ} (hW : ∀ z : Piece H.native, W (z.1 : ℂ) = ((H.nativeMap H' z).1 : ℂ)) :
    IntegrableOn (fun z : ℍ => distortion (fderiv ℝ W z)) (HyperbolicPolygons.Area.region H.native) ∧
      ∫ z : ℍ in HyperbolicPolygons.Area.region H.native, distortion (fderiv ℝ W z) = 1 / 4 * ∑ s, ∫ x in openSq, ω s x * (num H H' s x - 2 * H.J s x) := by
  set e : Option (Fin 3) → ℝ × ℝ → ℝ := fun s x => 1 / 4 * (ω s x * (num H H' s x - 2 * H.J s x)) with he
  have pt (s) (x) (hx : x ∈ openSq) : 0 ≤ distortion (fderiv ℝ W (H.Φ s x)) ∧ ω s x * H.J s x * distortion (fderiv ℝ W (H.Φ s x)) = e s x := by
    obtain ⟨D, h1, -, h3, h4, h5⟩ := deriv_at hW s hx
    rw [h1.fderiv]
    refine ⟨div_nonneg (sq_nonneg _) (sub_pos.mpr h4).le, ?_⟩
    have := (H.J_pos s (op_sq hx)).ne'
    rw [h5, he, ρ]; field_simp; ring
  have jp (s) (x) (hx : x ∈ openSq) : 0 ≤ ω s x * H.J s x := (mul_pos (ω_pos s hx) (H.J_pos s (op_sq hx))).le
  have e0 (s) (x) (hx : x ∈ openSq) : 0 ≤ e s x := by rw [← (pt s x hx).2]; exact mul_nonneg (jp s x hx) (pt s x hx).1
  have ei (s) : IntegrableOn (e s) openSq := by
    refine IntegrableOn.mono_set (ContinuousOn.integrableOn_compact sq_compact ?_) op_sq
    exact continuousOn_const.mul ((ω_continuous s).continuousOn.mul ((num_continuousOn H H' s).sub (continuousOn_const.mul (H.J_continuousOn s))))
  have ea (s) : 0 ≤ᵐ[volume.restrict openSq] e s := (ae_restrict_iff' op_open.measurableSet).mpr (ae_of_all _ (e0 s))
  have L : ∫⁻ z : ℍ in HyperbolicPolygons.Area.region H.native, ENNReal.ofReal (distortion (fderiv ℝ W z)) = ENNReal.ofReal (∑ s, ∫ x in openSq, e s x) := by
    rw [H.lintegral_region fun w => ENNReal.ofReal (distortion (fderiv ℝ W w)), ENNReal.ofReal_sum_of_nonneg fun s _ => integral_nonneg_of_ae (ea s)]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [ofReal_integral_eq_lintegral_ofReal (ei s) (ea s)]
    refine setLIntegral_congr_fun op_open.measurableSet fun x hx => ?_
    change ENNReal.ofReal _ * ENNReal.ofReal _ = ENNReal.ofReal _
    rw [← ENNReal.ofReal_mul (jp s x hx), (pt s x hx).2]
  have nn : 0 ≤ᵐ[(volume : Measure ℍ).restrict (HyperbolicPolygons.Area.region H.native)] fun z : ℍ => distortion (fderiv ℝ W z) := by
    filter_upwards [H.ae_open] with z hz
    obtain ⟨s, x, hx, h⟩ := hz
    change 0 ≤ distortion (fderiv ℝ W z)
    rw [h]; exact (pt s x hx).1
  have m := (distortion_measurable W).aestronglyMeasurable (μ := (volume : Measure ℍ).restrict (HyperbolicPolygons.Area.region H.native))
  refine ⟨⟨m, ?_⟩, ?_⟩
  · rw [hasFiniteIntegral_iff_ofReal nn, L]; exact ENNReal.ofReal_lt_top
  · rw [integral_eq_lintegral_of_nonneg_ae nn m, L, ENNReal.toReal_ofReal (Finset.sum_nonneg fun s _ => integral_nonneg_of_ae (ea s)), Finset.mul_sum]
    exact Finset.sum_congr rfl fun s _ => integral_const_mul _ _

end HalfLengths

end Bolza.PaperSkeleton.IntegratedChart.LengthMap

#print axioms Bolza.PaperSkeleton.IntegratedChart.LengthMap.HalfLengths.native_orientation
#print axioms Bolza.PaperSkeleton.IntegratedChart.LengthMap.distortion_eq
#print axioms Bolza.PaperSkeleton.IntegratedChart.LengthMap.HalfLengths.cross_pos
#print axioms Bolza.PaperSkeleton.IntegratedChart.LengthMap.deriv_of_charts
#print axioms Bolza.PaperSkeleton.IntegratedChart.LengthMap.HalfLengths.deriv_at
#print axioms Bolza.PaperSkeleton.IntegratedChart.LengthMap.HalfLengths.lintegral_region
#print axioms Bolza.PaperSkeleton.IntegratedChart.LengthMap.HalfLengths.ae_open
#print axioms Bolza.PaperSkeleton.IntegratedChart.LengthMap.HalfLengths.ρ_bound
#print axioms Bolza.PaperSkeleton.IntegratedChart.LengthMap.HalfLengths.exists_coeff_bound
#print axioms Bolza.PaperSkeleton.IntegratedChart.LengthMap.HalfLengths.energy
