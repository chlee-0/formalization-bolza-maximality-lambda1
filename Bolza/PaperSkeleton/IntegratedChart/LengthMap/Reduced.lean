/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.IntegratedChart.LengthGaussRule
import Bolza.PaperSkeleton.IntegratedChart.LengthTaylor.Block

/-! The reduced finite sum `Bolza.PaperSkeleton.IntegratedChart.LengthTaylor.total` of the block check is the Gauss sum `programRule` of the block program plus the reference area term. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.IntegratedChart.LengthMap
open Real KYBall.KYNativeZQuadrature SurfaceTheta.DoubleTrial.KleinDensity
namespace Reduced

/-! ## Algebra of one trapezoid. `s = 1/τ`, `P = t₀ θ`, `m² = y (T - y)` -/

section Algebra
variable {T y s m v r t₀ θ e : ℝ}

/-- the coefficients of the point on the two normals, divided by `s` -/
def al (T v r P : ℝ) : ℝ := (1 - v) * ((1 - P) / 2) + v * (1 - 1 / T) * (1 - r)
def be (T v r P : ℝ) : ℝ := (1 - v) * ((1 + P) / 2) + v * (1 - 1 / T) * r

theorem alg_W (hT : T ≠ 0) (h1 : T - 1 ≠ 0) (hs : s ^ 2 = 1 / (T - 1)) (ht : y * t₀ ^ 2 = y - 1) :
    1 - ((s * al T v r (t₀ * θ) + s * be T v r (t₀ * θ)) ^ 2 * T - 4 * (s * al T v r (t₀ * θ)) * (s * be T v r (t₀ * θ)) * y) =
    (1 - v) * (1 / (T - 1) * (y - 1) * (1 - θ * θ)) + (v * (1 / T + r * (1 - r) * (4 * ((1 - 1 / T) * ((1 - 1 / T) * (1 / (T - 1))) * y))) +
      v * (1 - v) * (1 / (T - 1) * (T - y) * (1 / T * (1 / T)) + 1 / (T - 1) * y * ((t₀ * θ - (2 * r - 1) * (1 - 1 / T)) * (t₀ * θ - (2 * r - 1) * (1 - 1 / T))))) := by
  have a : (s * al T v r (t₀ * θ) + s * be T v r (t₀ * θ)) ^ 2 * T - 4 * (s * al T v r (t₀ * θ)) * (s * be T v r (t₀ * θ)) * y =
      s ^ 2 * ((al T v r (t₀ * θ) + be T v r (t₀ * θ)) ^ 2 * T - 4 * al T v r (t₀ * θ) * be T v r (t₀ * θ) * y) := by ring
  rw [a, hs, ← sub_eq_zero]
  have k : ∀ z : ℝ, y * t₀ ^ 2 = y - 1 → z = -(θ ^ 2 * (1 - v) / (T - 1)) * (y * t₀ ^ 2 - (y - 1)) → z = 0 := fun z h e => by rw [e, h]; ring
  refine k _ ht ?_
  simp only [al, be]; field_simp; ring

theorem alg_sum (r : ℝ) : al T v r (t₀ * θ) + be T v r (t₀ * θ) = 1 - v * (1 / T) := by simp only [al, be]; ring

theorem alg_11 {c im : ℝ} (hT : T ≠ 0) (hs : s ^ 2 = 1 / (T - 1)) (hm : m ^ 2 = y * (T - y)) (hi : m * im = 1) (v : ℝ) :
    4 * (s * c) ^ 2 * y - (s * c * (s * (1 - v * (1 / T))) * (2 * m)) ^ 2 =
    2 * s ^ 2 * c * m / T * (c * ((2 * (y * T * im) - 2 * (y * T * im * (1 / (T - 1) * (T - y)))) + v * (4 * (y * T * im * (1 / (T - 1) * (T - y)) * (1 / T))) +
      v ^ 2 * (-2 * (y * T * im * (1 / (T - 1) * (T - y)) * (1 / T) * (1 / T))))) := by
  rw [← hs]
  have a : 2 * s ^ 2 * c * m / T * (c * ((2 * (y * T * im) - 2 * (y * T * im * (s ^ 2 * (T - y)))) + v * (4 * (y * T * im * (s ^ 2 * (T - y)) * (1 / T))) +
      v ^ 2 * (-2 * (y * T * im * (s ^ 2 * (T - y)) * (1 / T) * (1 / T))))) = 4 * s ^ 2 * c ^ 2 * y * (m * im) * (1 - s ^ 2 * (T - y) * (1 - v * (1 / T)) ^ 2) := by field_simp; ring
  rw [a, hi]; linear_combination -4 * s ^ 4 * c ^ 2 * (1 - v * (1 / T)) ^ 2 * hm

/-- the coefficients of `∂_v` divided by `s` -/
def ee (T r P : ℝ) : ℝ := -((1 - P) / 2) + (1 - 1 / T) * (1 - r)
def ff (T r P : ℝ) : ℝ := -((1 + P) / 2) + (1 - 1 / T) * r

theorem alg_z (hT : T ≠ 0) : 2 * (al T v r (t₀ * θ) * ff T r (t₀ * θ) - be T v r (t₀ * θ) * ee T r (t₀ * θ)) = (1 - 1 / T) * ((2 * r - 1) - t₀ * θ) := by
  simp only [al, be, ee, ff]; field_simp; ring

theorem alg_12 {c im : ℝ} (hT : T ≠ 0) (hs : s ^ 2 = 1 / (T - 1)) (hm : m ^ 2 = y * (T - y)) (hi : m * im = 1) :
    2 * y * (s * c) * (s * ff T r (t₀ * θ) - s * ee T r (t₀ * θ)) - (s * c * (s * (1 - v * (1 / T))) * (2 * m)) * (s ^ 2 * (al T v r (t₀ * θ) * ff T r (t₀ * θ) - be T v r (t₀ * θ) * ee T r (t₀ * θ)) * (2 * m)) =
    2 * s ^ 2 * c * m / T * (-(y * T * im) * (t₀ * θ - (2 * r - 1) * (1 - 1 / T)) + -(y * T * im * (1 / (T - 1) * (T - y)) * (1 - 1 / T)) * ((2 * r - 1) - t₀ * θ) * (1 - v * (1 / T))) := by
  rw [← hs]
  have a : 2 * s ^ 2 * c * m / T * (-(y * T * im) * (t₀ * θ - (2 * r - 1) * (1 - 1 / T)) + -(y * T * im * (s ^ 2 * (T - y)) * (1 - 1 / T)) * ((2 * r - 1) - t₀ * θ) * (1 - v * (1 / T))) =
      2 * s ^ 2 * c * y * (m * im) * (-(t₀ * θ - (2 * r - 1) * (1 - 1 / T)) - s ^ 2 * (T - y) * ((1 - 1 / T) * ((2 * r - 1) - t₀ * θ)) * (1 - v * (1 / T))) := by field_simp; ring
  have b : ff T r (t₀ * θ) - ee T r (t₀ * θ) = -(t₀ * θ - (2 * r - 1) * (1 - 1 / T)) := by simp only [ff, ee]; ring
  rw [a, hi, ← alg_z hT (v := v), ← b]
  linear_combination -4 * s ^ 4 * c * (1 - v * (1 / T)) * (al T v r (t₀ * θ) * ff T r (t₀ * θ) - be T v r (t₀ * θ) * ee T r (t₀ * θ)) * hm

theorem alg_22 {c im : ℝ} (hT : T ≠ 0) (hs : s ^ 2 = 1 / (T - 1)) (hm : m ^ 2 = y * (T - y)) (hi : m * im = 1) :
    c * (((s * ee T r (t₀ * θ) + s * ff T r (t₀ * θ)) ^ 2 * T - 4 * (s * ee T r (t₀ * θ)) * (s * ff T r (t₀ * θ)) * y) -
      (s ^ 2 * (al T v r (t₀ * θ) * ff T r (t₀ * θ) - be T v r (t₀ * θ) * ee T r (t₀ * θ)) * (2 * m)) ^ 2) =
    2 * s ^ 2 * c * m / T * (T * im / 2 * y * ((t₀ * θ - (2 * r - 1) * (1 - 1 / T)) * (t₀ * θ - (2 * r - 1) * (1 - 1 / T))) + T * im / 2 * (T - y) * (1 / T * (1 / T)) -
      T * im / 2 * y * ((T - y) * ((1 - 1 / T) * ((1 - 1 / T) * (1 / (T - 1))))) * (((2 * r - 1) - t₀ * θ) * ((2 * r - 1) - t₀ * θ))) := by
  rw [← hs]
  have a : 2 * s ^ 2 * c * m / T * (T * im / 2 * y * ((t₀ * θ - (2 * r - 1) * (1 - 1 / T)) * (t₀ * θ - (2 * r - 1) * (1 - 1 / T))) + T * im / 2 * (T - y) * (1 / T * (1 / T)) -
      T * im / 2 * y * ((T - y) * ((1 - 1 / T) * ((1 - 1 / T) * s ^ 2))) * (((2 * r - 1) - t₀ * θ) * ((2 * r - 1) - t₀ * θ))) =
      s ^ 2 * c * (m * im) * (y * (t₀ * θ - (2 * r - 1) * (1 - 1 / T)) ^ 2 + (T - y) * (1 / T) ^ 2 - y * (T - y) * s ^ 2 * ((1 - 1 / T) * ((2 * r - 1) - t₀ * θ)) ^ 2) := by field_simp; try ring
  have b : (ee T r (t₀ * θ) + ff T r (t₀ * θ)) ^ 2 * T - 4 * ee T r (t₀ * θ) * ff T r (t₀ * θ) * y = y * (t₀ * θ - (2 * r - 1) * (1 - 1 / T)) ^ 2 + (T - y) * (1 / T) ^ 2 := by simp only [ff, ee]; field_simp; ring
  rw [a, hi, ← alg_z hT (v := v), ← b]
  linear_combination -4 * s ^ 4 * c * (al T v r (t₀ * θ) * ff T r (t₀ * θ) - be T v r (t₀ * θ) * ee T r (t₀ * θ)) ^ 2 * hm

/-- the quotient of the products by the density, from the three products and the determinant `j` -/
theorem quotient {A B C W b₁ b₂ b₃ j x₁ x₂ x₃ : ℝ} (hW : 0 < W) (hj : j ≠ 0) (h1 : b₁ = j * x₁) (h2 : b₂ = j * x₂) (h3 : b₃ = j * x₃) :
    (A * (b₁ / W ^ 2) - 2 * B * (b₂ / W ^ 2) + C * (b₃ / W ^ 2)) / (1 / (W * √W) * j) = (A * x₁ - 2 * B * x₂ + C * x₃) * (1 / √W) := by
  have s := sqrt_pos.mpr hW; have q := sq_sqrt hW.le
  rw [h1, h2, h3]; generalize √W = w at *; subst q; field_simp

end Algebra

/-! ## Nodes -/

/-- The table entry of a trapezoid node: `A, B, C` are the products `YY, XY, XX` of the reference metric and `w` is the weight. -/
def trNode (A B C _r v w : ℝ) : Bolza.PaperSkeleton.IntegratedChart.LengthTaylor.Nv := ⟨[1 - v, v, v * (1 - v)],
  [A * (1 - v) * w, A * (1 - v) * v * w, A * (1 - v) * v ^ 2 * w, A * v * w, A * v ^ 2 * w, A * v ^ 3 * w, -2 * B * w, -2 * B * w, 2 * B * v * w], C * w⟩

/-- The table entry of a triangle node; `w` contains the factor `r`. -/
def tgNode (A B C r v w : ℝ) : Bolza.PaperSkeleton.IntegratedChart.LengthTaylor.Nv := ⟨[1, r * (1 - r) * (1 - v), r * (1 - r) * v, r ^ 2 * v * (1 - v)],
  [(A * (1 - v) + B) * w, (A * v - B) * w, (-A * v * (1 - v) - 2 * B * (v - 1 / 2) + C) * w, -A * (1 - v) ^ 2 * w, 2 * A * (1 - v) * v * w, -A * v ^ 2 * w,
   -2 * B * (1 - v) * w, 2 * B * v * w, 2 * B * (1 - v) * r * w, -2 * B * v * r * w, -C * w, 2 * C * r * w, -C * r ^ 2 * w], 0⟩

end Reduced

namespace HalfLengths
open Reduced
open Bolza.PaperSkeleton.IntegratedChart.LengthTaylor (th rW rX rB rC0 rE rF trVal tgVal ym zz)
variable (H : HalfLengths)

def yy (i : Fin 3) : ℝ := cosh (H.a i / 2) * cosh (H.a i / 2)

theorem x_yy (i) : H.x i = 4 * H.yy i := by
  have := cosh_two_mul (H.a i / 2); rw [show 2 * (H.a i / 2) = H.a i by ring, sinh_sq] at this
  rw [x, yy, this]; ring

theorem yy_pos (i) : 0 < H.yy i := mul_pos (cosh_pos _) (cosh_pos _)

theorem dot2 (i : Fin 3) (a b c e : ℝ) : dot (a • H.n i + b • H.n (i + 1)) (c • H.n i + e • H.n (i + 1)) = (a + b) * (c + e) * H.T - (a * e + b * c) * (2 * H.yy i) := by
  have h : dot (a • H.n i + b • H.n (i + 1)) (c • H.n i + e • H.n (i + 1)) =
      a * c * dot (H.n i) (H.n i) + (a * e + b * c) * dot (H.n i) (H.n (i + 1)) + b * e * dot (H.n (i + 1)) (H.n (i + 1)) := by
    simp only [dot, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
  rw [h, H.dot_self, H.dot_self, H.dot_next, x_yy]; ring

theorem g_sq (i) : H.g i ^ 2 = 4 * (H.yy i * (H.T - H.yy i)) := by
  have a := H.dot_self i; have b := H.dot_self (i + 1); have c := H.dot_next i; have e := H.cross_next i
  have l : cross (H.n i) (H.n (i + 1)) ^ 2 + dot (H.n i) (H.n (i + 1)) ^ 2 = dot (H.n i) (H.n i) * dot (H.n (i + 1)) (H.n (i + 1)) := by simp only [cross, dot]; ring
  rw [a, b, c, e, x_yy] at l; linear_combination l

theorem yT_pos (i) : 0 < H.yy i * (H.T - H.yy i) := by have := pow_pos (H.g_pos i) 2; rw [g_sq] at this; linarith

theorem g_eq (i) : H.g i = 2 * √(H.yy i * (H.T - H.yy i)) := by
  have p := H.yT_pos i
  rw [← sqrt_sq (H.g_pos i).le, g_sq, sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, sqrt_sq (by norm_num)]

private theorem t0_sq_mul_yy (i) : H.yy i * th (H.a i / 2) ^ 2 = H.yy i - 1 := by
  have c := (cosh_pos (H.a i / 2)).ne'; have e := cosh_sq (H.a i / 2)
  rw [yy, th]; field_simp; linarith

theorem th_tanh (u : ℝ) : th u = tanh u := by rw [th, tanh_eq_sinh_div_cosh]; ring

/-- The factor `c` of `∂_r`, divided by `s`. -/
def cc_real (i : Fin 3) (r v : ℝ) : ℝ := (1 - v) * rC0 (th (H.a i / 2)) (H.a i / 2) (H.a i * (r - 1 / 2)) + v * (1 - 1 / H.T)

theorem s_sq : (1 / H.τ) ^ 2 = 1 / (H.T - 1) := by rw [div_pow, one_pow, H.τ_sq]

private theorem k_eq_inv_tau_mul : H.frame.k = 1 / H.τ * (1 - 1 / H.T) := by
  have t := H.τ_pos.ne'; have T := H.T_pos.ne'; have e := H.τ_sq
  change H.τ / H.T = _; field_simp; linarith

section Trapezoid
variable (i : Fin 3) (x : ℝ × ℝ)

theorem c_cc : H.c i x = 1 / H.τ * H.cc_real i x.1 x.2 := by
  rw [c, dp_eq, k_eq_inv_tau_mul, cc_real, rC0, th_tanh, th_tanh]; change (1 - x.2) * (1 / H.τ) * _ + _ = _; ring

theorem X_some : H.X (some i) x = (-(1 / H.τ * H.cc_real i x.1 x.2)) • H.n i + (1 / H.τ * H.cc_real i x.1 x.2) • H.n (i + 1) := by rw [← c_cc]; rfl

theorem Y_some : H.Y (some i) x = (1 / H.τ * ee H.T x.1 (th (H.a i / 2) * th (H.a i * (x.1 - 1 / 2)))) • H.n i + (1 / H.τ * ff H.T x.1 (th (H.a i / 2) * th (H.a i * (x.1 - 1 / 2)))) • H.n (i + 1) := by
  have h : H.frame.h = 1 / H.τ := rfl
  simp only [Y, p_eq, k_eq_inv_tau_mul, h, ee, ff, th_tanh]; congr 2 <;> ring

theorem Z_some : H.Z (some i) x = (1 / H.τ * al H.T x.2 x.1 (th (H.a i / 2) * th (H.a i * (x.1 - 1 / 2)))) • H.n i + (1 / H.τ * be H.T x.2 x.1 (th (H.a i / 2) * th (H.a i * (x.1 - 1 / 2)))) • H.n (i + 1) := by
  have h : H.frame.h = 1 / H.τ := rfl; have p' : H.frame.p i x.1 = H.p i x.1 := rfl
  simp only [Z, Frame.trap, Frame.α, Frame.β, p', p_eq, k_eq_inv_tau_mul, h, al, be, th_tanh]
  change _ • H.n i + _ • H.n (i + 1) = _; congr 2 <;> ring

/-- `1 - |Z|²` of a trapezoid point is the combination of the four models. -/
theorem d_some : d (H.Z (some i) x) = Bolza.PaperSkeleton.IntegratedChart.LengthTaylor.dot [1 - x.2, x.2, x.2 * (1 - x.2)] (rW (H.yy i) H.T (th (H.a i / 2)) x.1 (H.a i * (x.1 - 1 / 2))) := by
  have h := alg_W (v := x.2) (r := x.1) (θ := th (H.a i * (x.1 - 1 / 2))) H.T_pos.ne' (sub_pos.mpr H.T_gt).ne' H.s_sq (t0_sq_mul_yy H i)
  rw [d_eq, Z_some, dot2]; simp only [Bolza.PaperSkeleton.IntegratedChart.LengthTaylor.dot, rW, rE]; linear_combination h

theorem j_some : cross (H.X (some i) x) (H.Y (some i) x) = 2 * (1 / H.τ) ^ 2 * H.cc_real i x.1 x.2 * √(H.yy i * (H.T - H.yy i)) / H.T := by
  have T0 := H.T_pos.ne'; rw [X_some, Y_some, cross_comb, H.cross_next, g_eq]; simp only [ee, ff]; field_simp; ring
theorem zx_some : cross (H.Z (some i) x) (H.X (some i) x) = 1 / H.τ * H.cc_real i x.1 x.2 * (1 / H.τ * (1 - x.2 * (1 / H.T))) * (2 * √(H.yy i * (H.T - H.yy i))) := by
  rw [X_some, Z_some, cross_comb, H.cross_next, g_eq, ← alg_sum (r := x.1) (t₀ := th (H.a i / 2)) (θ := th (H.a i * (x.1 - 1 / 2)))]; ring
theorem zy_some : cross (H.Z (some i) x) (H.Y (some i) x) = (1 / H.τ) ^ 2 * (al H.T x.2 x.1 (th (H.a i / 2) * th (H.a i * (x.1 - 1 / 2))) * ff H.T x.1 (th (H.a i / 2) * th (H.a i * (x.1 - 1 / 2))) - be H.T x.2 x.1 (th (H.a i / 2) * th (H.a i * (x.1 - 1 / 2))) * ee H.T x.1 (th (H.a i / 2) * th (H.a i * (x.1 - 1 / 2)))) * (2 * √(H.yy i * (H.T - H.yy i))) := by
  rw [Y_some, Z_some, cross_comb, H.cross_next, g_eq]; ring

theorem trap_value {x : ℝ × ℝ} (hx : x ∈ closedSq) (A B C w : ℝ) :
    trVal (rW (H.yy i) H.T (th (H.a i / 2)) x.1 (H.a i * (x.1 - 1 / 2))) (rX (H.yy i) H.T (th (H.a i / 2)) (H.a i / 2) x.1 (H.a i * (x.1 - 1 / 2)))
      [rC0 (th (H.a i / 2)) (H.a i / 2) (H.a i * (x.1 - 1 / 2)), 1 - 1 / H.T] (rB (H.yy i) H.T (th (H.a i / 2)) x.1 (H.a i * (x.1 - 1 / 2))) (trNode A B C x.1 x.2 w) =
    w * ((A * H.G (some i) x (H.X (some i) x) (H.X (some i) x) - 2 * B * H.G (some i) x (H.X (some i) x) (H.Y (some i) x) + C * H.G (some i) x (H.Y (some i) x) (H.Y (some i) x)) / H.J (some i) x) := by
  have T0 := H.T_pos.ne'; have hd := H.Z_d (some i) hx; have cp := H.cross_pos (some i) hx.2.1 hx.2.2; have m0 := sqrt_pos.mpr (H.yT_pos i)
  have hm := sq_sqrt (H.yT_pos i).le; have hi : √(H.yy i * (H.T - H.yy i)) * (1 / √(H.yy i * (H.T - H.yy i))) = 1 := mul_one_div_cancel m0.ne'
  have G (u v : ℝ × ℝ) : H.G (some i) x u v = (dot u v - cross (H.Z (some i) x) u * cross (H.Z (some i) x) v) / d (H.Z (some i) x) ^ 2 := by
    rw [gram_cross hd, G, mul_div_cancel_left₀ _ (pow_ne_zero 2 hd.ne')]
  have j := H.j_some i x; have zx := H.zx_some i x; have zy := H.zy_some i x
  have c0 : H.cc_real i x.1 x.2 ≠ 0 := by rintro e; rw [j, e] at cp; simp at cp
  have b1 := alg_11 (c := H.cc_real i x.1 x.2) T0 H.s_sq hm hi x.2
  have b2 := alg_12 (c := H.cc_real i x.1 x.2) (v := x.2) (r := x.1) (t₀ := th (H.a i / 2)) (θ := th (H.a i * (x.1 - 1 / 2))) T0 H.s_sq hm hi
  have b3 := alg_22 (c := H.cc_real i x.1 x.2) (v := x.2) (r := x.1) (t₀ := th (H.a i / 2)) (θ := th (H.a i * (x.1 - 1 / 2))) T0 H.s_sq hm hi
  have h1 := Eq.trans (a := dot (H.X (some i) x) (H.X (some i) x) - cross (H.Z (some i) x) (H.X (some i) x) * cross (H.Z (some i) x) (H.X (some i) x)) (by rw [zx, X_some, dot2]; ring) b1
  have h2 := Eq.trans (a := dot (H.X (some i) x) (H.Y (some i) x) - cross (H.Z (some i) x) (H.X (some i) x) * cross (H.Z (some i) x) (H.Y (some i) x)) (by rw [zx, zy, X_some, Y_some, dot2]; ring) b2
  have h3 := Eq.trans (a := H.cc_real i x.1 x.2 * (dot (H.Y (some i) x) (H.Y (some i) x) - cross (H.Z (some i) x) (H.Y (some i) x) * cross (H.Z (some i) x) (H.Y (some i) x))) (by rw [zy, Y_some, dot2]; ring) b3
  rw [← j] at h1 h2 h3
  have h4 : dot (H.Y (some i) x) (H.Y (some i) x) - cross (H.Z (some i) x) (H.Y (some i) x) * cross (H.Z (some i) x) (H.Y (some i) x) =
      cross (H.X (some i) x) (H.Y (some i) x) * (rB (H.yy i) H.T (th (H.a i / 2)) x.1 (H.a i * (x.1 - 1 / 2)) * (1 / H.cc_real i x.1 x.2)) := by
    rw [← mul_right_inj' c0, h3]; simp only [rB, rE, rF]; field_simp
  rw [G, G, G, J, quotient hd cp.ne' h1 h2 h4]; simp only [trVal, trNode]; rw [← H.d_some i x]; simp only [Bolza.PaperSkeleton.IntegratedChart.LengthTaylor.dot, rX, ym, zz, rE, rF]
  rw [show (1 - x.2) * rC0 (th (H.a i / 2)) (H.a i / 2) (H.a i * (x.1 - 1 / 2)) + (x.2 * (1 - 1 / H.T) + 0) = H.cc_real i x.1 x.2 by rw [cc_real]; ring]
  simp only [cc_real]; ring

end Trapezoid
/-! ## The triangle -/

theorem x_sum (a b : Fin 3 → ℝ) : dot (a 0 • H.n 0 + a 1 • H.n 1 + a 2 • H.n 2) (b 0 • H.n 0 + b 1 • H.n 1 + b 2 • H.n 2) =
    (a 0 + a 1 + a 2) * (b 0 + b 1 + b 2) * H.T - ((a 0 * b 1 + a 1 * b 0) * H.x 0 + (a 1 * b 2 + a 2 * b 1) * H.x 1 + (a 2 * b 0 + a 0 * b 2) * H.x 2) / 2 := by
  have e0 : dot (H.n 0) (H.n 1) = _ := H.dot_next 0; have e1 : dot (H.n 1) (H.n 2) = _ := H.dot_next 1; have e2 : dot (H.n 2) (H.n 0) = _ := H.dot_next 2
  have s0 := H.dot_self 0; have s1 := H.dot_self 1; have s2 := H.dot_self 2
  simp only [dot, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at *
  linear_combination a 0 * b 0 * s0 + a 1 * b 1 * s1 + a 2 * b 2 * s2 + (a 0 * b 1 + a 1 * b 0) * e0 + (a 1 * b 2 + a 2 * b 1) * e1 + (a 2 * b 0 + a 0 * b 2) * e2

theorem c_sum (a b : Fin 3 → ℝ) : cross (a 0 • H.n 0 + a 1 • H.n 1 + a 2 • H.n 2) (b 0 • H.n 0 + b 1 • H.n 1 + b 2 • H.n 2) =
    (a 0 * b 1 - a 1 * b 0) * H.g 0 + (a 1 * b 2 - a 2 * b 1) * H.g 1 + (a 2 * b 0 - a 0 * b 2) * H.g 2 := by
  have e0 : cross (H.n 0) (H.n 1) = _ := H.cross_next 0; have e1 : cross (H.n 1) (H.n 2) = _ := H.cross_next 1; have e2 : cross (H.n 2) (H.n 0) = _ := H.cross_next 2
  rw [← e0, ← e1, ← e2]; simp only [cross, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring

theorem k_sq_eq_k2R : H.frame.k ^ 2 = Bolza.PaperSkeleton.IntegratedChart.LengthTaylor.k2R H.T := by rw [k_eq_inv_tau_mul, mul_pow, s_sq, Bolza.PaperSkeleton.IntegratedChart.LengthTaylor.k2R]; ring

theorem gR_eq : H.g 0 = Bolza.PaperSkeleton.IntegratedChart.LengthTaylor.gR (1 / √H.Δ) (H.x 0) (H.x 1) (H.x 2) ∧ H.g 1 = Bolza.PaperSkeleton.IntegratedChart.LengthTaylor.gR (1 / √H.Δ) (H.x 1) (H.x 2) (H.x 0) ∧ H.g 2 = Bolza.PaperSkeleton.IntegratedChart.LengthTaylor.gR (1 / √H.Δ) (H.x 2) (H.x 0) (H.x 1) := by
  have s := (sqrt_pos.mpr H.Δ_pos).ne'
  refine ⟨?_, ?_, ?_⟩ <;> · rw [g, Bolza.PaperSkeleton.IntegratedChart.LengthTaylor.gR]; simp only [zero_add, show (1 : Fin 3) + 1 = 2 from rfl, show (1 : Fin 3) + 2 = 0 from rfl, show (2 : Fin 3) + 1 = 0 from rfl, show (2 : Fin 3) + 2 = 1 from rfl]; field_simp

private theorem g_sum_scaled : 2 * (1 / √H.Δ) * (H.g 0 + H.g 1 + H.g 2) = 1 := by
  have s := sqrt_pos.mpr H.Δ_pos; have q := sq_sqrt H.Δ_pos.le
  have a : 2 * √H.Δ * H.g 0 = H.x 0 * (H.x 1 + H.x 2 - H.x 0) := H.g_mul 0
  have b : 2 * √H.Δ * H.g 1 = H.x 1 * (H.x 2 + H.x 0 - H.x 1) := H.g_mul 1
  have c : 2 * √H.Δ * H.g 2 = H.x 2 * (H.x 0 + H.x 1 - H.x 2) := H.g_mul 2
  field_simp; refine mul_left_cancel₀ s.ne' ?_; have D : H.Δ = 2 * H.x 0 * H.x 1 + 2 * H.x 1 * H.x 2 + 2 * H.x 2 * H.x 0 - H.x 0 ^ 2 - H.x 1 ^ 2 - H.x 2 ^ 2 := rfl
  rw [← sq, q]; linear_combination a + b + c - D

section Triangle
variable (x : ℝ × ℝ)

theorem X_none : H.X none x = (![-H.frame.k, H.frame.k * (1 - x.2), H.frame.k * x.2] : Fin 3 → ℝ) 0 • H.n 0 + (![-H.frame.k, H.frame.k * (1 - x.2), H.frame.k * x.2] : Fin 3 → ℝ) 1 • H.n 1 +
    (![-H.frame.k, H.frame.k * (1 - x.2), H.frame.k * x.2] : Fin 3 → ℝ) 2 • H.n 2 := rfl
theorem Y_none : H.Y none x = (![0, -H.frame.k, H.frame.k] : Fin 3 → ℝ) 0 • H.n 0 + (![0, -H.frame.k, H.frame.k] : Fin 3 → ℝ) 1 • H.n 1 + (![0, -H.frame.k, H.frame.k] : Fin 3 → ℝ) 2 • H.n 2 := by
  change (-H.frame.k) • H.n 1 + H.frame.k • H.n 2 = (0 : ℝ) • H.n 0 + (-H.frame.k) • H.n 1 + H.frame.k • H.n 2; rw [zero_smul, zero_add]
theorem Z_none : H.Z none x = (![H.frame.k * (1 - x.1), H.frame.k * (x.1 * (1 - x.2)), H.frame.k * (x.1 * x.2)] : Fin 3 → ℝ) 0 • H.n 0 +
    (![H.frame.k * (1 - x.1), H.frame.k * (x.1 * (1 - x.2)), H.frame.k * (x.1 * x.2)] : Fin 3 → ℝ) 1 • H.n 1 + (![H.frame.k * (1 - x.1), H.frame.k * (x.1 * (1 - x.2)), H.frame.k * (x.1 * x.2)] : Fin 3 → ℝ) 2 • H.n 2 := rfl

/-- `1 - |Z|²` of a triangle point is the combination of the four models. -/
theorem d_none : d (H.Z none x) = Bolza.PaperSkeleton.IntegratedChart.LengthTaylor.dot [1, x.1 * (1 - x.1) * (1 - x.2), x.1 * (1 - x.1) * x.2, x.1 ^ 2 * x.2 * (1 - x.2)] (Bolza.PaperSkeleton.IntegratedChart.LengthTaylor.tW H.T (H.x 0) (H.x 1) (H.x 2)) := by
  have T := H.T_pos.ne'; have t := (sub_pos.mpr H.T_gt).ne'
  have e : 1 - Bolza.PaperSkeleton.IntegratedChart.LengthTaylor.k2R H.T * H.T = 1 / H.T := by rw [Bolza.PaperSkeleton.IntegratedChart.LengthTaylor.k2R]; field_simp; ring
  rw [d_eq, Z_none, x_sum]; simp only [Bolza.PaperSkeleton.IntegratedChart.LengthTaylor.dot, Bolza.PaperSkeleton.IntegratedChart.LengthTaylor.tW, Matrix.cons_val]; rw [← k_sq_eq_k2R] at *; linear_combination e

theorem tri_value {x : ℝ × ℝ} (hx : x ∈ closedSq) (A B C w : ℝ) :
    tgVal (Bolza.PaperSkeleton.IntegratedChart.LengthTaylor.tW H.T (H.x 0) (H.x 1) (H.x 2)) (Bolza.PaperSkeleton.IntegratedChart.LengthTaylor.tX H.T (1 / √H.Δ) (H.x 0) (H.x 1) (H.x 2)) (tgNode A B C x.1 x.2 w) =
    w * ((A * H.G none x (H.X none x) (H.X none x) - 2 * B * H.G none x (H.X none x) (H.Y none x) + C * H.G none x (H.Y none x) (H.Y none x)) / H.J none x) := by
  have hd := H.Z_d none hx; have cp := H.cross_pos none hx.2.1 hx.2.2; have hS := g_sum_scaled H
  have G (u v : ℝ × ℝ) : H.G none x u v = (dot u v - cross (H.Z none x) u * cross (H.Z none x) v) / d (H.Z none x) ^ 2 := by
    rw [gram_cross hd, G, mul_div_cancel_left₀ _ (pow_ne_zero 2 hd.ne')]
  have j : cross (H.X none x) (H.Y none x) = H.frame.k ^ 2 * (H.g 0 + H.g 1 + H.g 2) := H.cross_XY none x
  have zx : cross (H.Z none x) (H.X none x) = H.frame.k ^ 2 * ((1 - x.2) * H.g 0 - x.2 * H.g 2) := by
    rw [X_none, Z_none, c_sum]; simp only [Matrix.cons_val]; ring
  have zy : cross (H.Z none x) (H.Y none x) = H.frame.k ^ 2 * (x.1 * (H.g 0 + H.g 2 + H.g 1) - (H.g 0 + H.g 2)) := by
    rw [Y_none, Z_none, c_sum]; simp only [Matrix.cons_val]; ring
  have h1 : dot (H.X none x) (H.X none x) - cross (H.Z none x) (H.X none x) * cross (H.Z none x) (H.X none x) = cross (H.X none x) (H.Y none x) *
      (2 * (1 / √H.Δ) * ((1 - x.2) * H.x 0 + x.2 * H.x 2 - x.2 * (1 - x.2) * H.x 1 - H.frame.k ^ 2 * ((1 - x.2) * H.g 0 - x.2 * H.g 2) ^ 2)) := by
    rw [zx, j, X_none, x_sum]; simp only [Matrix.cons_val]
    linear_combination -H.frame.k ^ 2 * ((1 - x.2) * H.x 0 + x.2 * H.x 2 - x.2 * (1 - x.2) * H.x 1 - H.frame.k ^ 2 * ((1 - x.2) * H.g 0 - x.2 * H.g 2) ^ 2) * hS
  have h2 : dot (H.X none x) (H.Y none x) - cross (H.Z none x) (H.X none x) * cross (H.Z none x) (H.Y none x) = cross (H.X none x) (H.Y none x) *
      (2 * (1 / √H.Δ) * ((H.x 2 - H.x 0 - (1 - 2 * x.2) * H.x 1) / 2 - H.frame.k ^ 2 * ((1 - x.2) * H.g 0 - x.2 * H.g 2) * (x.1 * (H.g 0 + H.g 2 + H.g 1) - (H.g 0 + H.g 2)))) := by
    rw [zx, zy, j, X_none, Y_none, x_sum]; simp only [Matrix.cons_val]
    linear_combination -H.frame.k ^ 2 * ((H.x 2 - H.x 0 - (1 - 2 * x.2) * H.x 1) / 2 - H.frame.k ^ 2 * ((1 - x.2) * H.g 0 - x.2 * H.g 2) * (x.1 * (H.g 0 + H.g 2 + H.g 1) - (H.g 0 + H.g 2))) * hS
  have h3 : dot (H.Y none x) (H.Y none x) - cross (H.Z none x) (H.Y none x) * cross (H.Z none x) (H.Y none x) = cross (H.X none x) (H.Y none x) *
      (2 * (1 / √H.Δ) * (H.x 1 - H.frame.k ^ 2 * (x.1 * (H.g 0 + H.g 2 + H.g 1) - (H.g 0 + H.g 2)) ^ 2)) := by
    rw [zy, j, Y_none, x_sum]; simp only [Matrix.cons_val]
    linear_combination -H.frame.k ^ 2 * (H.x 1 - H.frame.k ^ 2 * (x.1 * (H.g 0 + H.g 2 + H.g 1) - (H.g 0 + H.g 2)) ^ 2) * hS
  rw [G, G, G, J, quotient hd cp.ne' h1 h2 h3]; simp only [tgVal, tgNode]; rw [← H.d_none x]
  simp only [Bolza.PaperSkeleton.IntegratedChart.LengthTaylor.dot, Bolza.PaperSkeleton.IntegratedChart.LengthTaylor.tX]; rw [← H.gR_eq.1, ← H.gR_eq.2.1, ← H.gR_eq.2.2, k_sq_eq_k2R]; ring

end Triangle

/-! ## The reference metric and the sum -/

/-- The metric of the reference surface is the same in the three trapezoids. -/
theorem ref_G (i : Fin 3) {x : ℝ × ℝ} (hx : x ∈ closedSq) : bolza.G (some i) x (bolza.X (some i) x) (bolza.X (some i) x) = bolza.G (some 0) x (bolza.X (some 0) x) (bolza.X (some 0) x) ∧
    bolza.G (some i) x (bolza.X (some i) x) (bolza.Y (some i) x) = bolza.G (some 0) x (bolza.X (some 0) x) (bolza.Y (some 0) x) ∧
    bolza.G (some i) x (bolza.Y (some i) x) (bolza.Y (some i) x) = bolza.G (some 0) x (bolza.Y (some 0) x) (bolza.Y (some 0) x) := by
  have G (i : Fin 3) (u v : ℝ × ℝ) : bolza.G (some i) x u v = (dot u v - cross (bolza.Z (some i) x) u * cross (bolza.Z (some i) x) v) / d (bolza.Z (some i) x) ^ 2 := by
    have hd := bolza.Z_d (some i) hx
    rw [gram_cross hd, HalfLengths.G, mul_div_cancel_left₀ _ (pow_ne_zero 2 hd.ne')]
  have ha : bolza.a i = bolza.a 0 := rfl
  refine ⟨?_, ?_, ?_⟩ <;>
  · rw [G, G, d_some, d_some]; simp only [X_some, Y_some, Z_some, dot2, cross_comb, cross_next, g_eq, cc_real, yy, ha]

end HalfLengths

namespace Reduced
open HalfLengths
variable {n : ℕ} (nd wg : Fin n → ℝ)

/-- the parameter points and the weights -/
def pt (i j : Fin n) : ℝ × ℝ := ((1 + nd i) / 2, (1 + nd j) / 2)
def wt (i j : Fin n) : ℝ := wg i / 2 * (wg j / 2)

/-- The table of the trapezoids; one table is sufficient for the three pieces. -/
def tR : List (ℝ × List Bolza.PaperSkeleton.IntegratedChart.LengthTaylor.Nv) := List.ofFn fun i => ((1 + nd i) / 2, List.ofFn fun j =>
  trNode (bolza.G (some 0) (pt nd i j) (bolza.Y (some 0) (pt nd i j)) (bolza.Y (some 0) (pt nd i j))) (bolza.G (some 0) (pt nd i j) (bolza.X (some 0) (pt nd i j)) (bolza.Y (some 0) (pt nd i j)))
    (bolza.G (some 0) (pt nd i j) (bolza.X (some 0) (pt nd i j)) (bolza.X (some 0) (pt nd i j))) (pt nd i j).1 (pt nd i j).2 (wt wg i j))

/-- The table of the triangle. -/
def gR : List (List Bolza.PaperSkeleton.IntegratedChart.LengthTaylor.Nv) := List.ofFn fun i => List.ofFn fun j =>
  tgNode (bolza.G none (pt nd i j) (bolza.Y none (pt nd i j)) (bolza.Y none (pt nd i j))) (bolza.G none (pt nd i j) (bolza.X none (pt nd i j)) (bolza.Y none (pt nd i j)))
    (bolza.G none (pt nd i j) (bolza.X none (pt nd i j)) (bolza.X none (pt nd i j))) (pt nd i j).1 (pt nd i j).2 (wt wg i j * (pt nd i j).1)

/-- The Gauss sum of the reference area term `2 ω J`. -/
def refSum : ℝ := ∑ s, ∑ i, ∑ j, wt wg i j * (2 * (ω s (pt nd i j) * bolza.J s (pt nd i j)))

variable {nd} (hn : ∀ i, nd i ∈ Set.Icc (-1 : ℝ) 1)
include hn in
theorem pt_mem (i j : Fin n) : pt nd i j ∈ closedSq := by
  have h (i) : (1 + nd i) / 2 ∈ Set.Icc (0 : ℝ) 1 := by have a := hn i; constructor <;> linarith [a.1, a.2]
  exact ⟨h i, h j⟩

theorem ch4_eq (H : HalfLengths) (i) : Bolza.PaperSkeleton.IntegratedChart.LengthTaylor.ch4 (H.len i) = H.yy i := by rw [Bolza.PaperSkeleton.IntegratedChart.LengthTaylor.ch4, len, yy, show 2 * H.a i / 4 = H.a i / 2 by ring]
theorem dY_eq (H : HalfLengths) : Bolza.PaperSkeleton.IntegratedChart.LengthTaylor.dY (H.yy 0) (H.yy 1) (H.yy 2) = H.Δ := by rw [Bolza.PaperSkeleton.IntegratedChart.LengthTaylor.dY, Δ, x_yy, x_yy, x_yy]; ring
theorem tY_eq (H : HalfLengths) : Bolza.PaperSkeleton.IntegratedChart.LengthTaylor.tY (H.yy 0) (H.yy 1) (H.yy 2) = H.T := by rw [Bolza.PaperSkeleton.IntegratedChart.LengthTaylor.tY, dY_eq, T, x_yy, x_yy, x_yy]; ring

include hn in
theorem trF_eq (H : HalfLengths) (k : Fin 3) : Bolza.PaperSkeleton.IntegratedChart.LengthTaylor.trF H.T (H.len k) (tR nd wg) = ∑ i, ∑ j, wt wg i j * HalfLengths.num bolza H (some k) (pt nd i j) := by
  rw [Bolza.PaperSkeleton.IntegratedChart.LengthTaylor.trF, tR, List.map_ofFn, List.sum_ofFn]; refine Finset.sum_congr rfl fun i _ => ?_
  rw [Function.comp_apply, Bolza.PaperSkeleton.IntegratedChart.LengthTaylor.trSum, List.map_ofFn, List.sum_ofFn]; refine Finset.sum_congr rfl fun j _ => ?_
  obtain ⟨e1, e2, e3⟩ := ref_G k (pt_mem hn i j)
  rw [Function.comp_apply, ← e1, ← e2, ← e3, ch4_eq, show Bolza.PaperSkeleton.IntegratedChart.LengthTaylor.th4 (H.len k) = Bolza.PaperSkeleton.IntegratedChart.LengthTaylor.th (H.a k / 2) by rw [Bolza.PaperSkeleton.IntegratedChart.LengthTaylor.th4, Bolza.PaperSkeleton.IntegratedChart.LengthTaylor.th, len, show 2 * H.a k / 4 = H.a k / 2 by ring],
    show H.len k / 4 = H.a k / 2 by rw [len]; ring, show H.len k * (2 * ((1 + nd i) / 2) - 1) / 4 = H.a k * ((pt nd i j).1 - 1 / 2) by rw [len, pt]; ring]
  refine (H.trap_value k (pt_mem hn i j) _ _ _ _).trans ?_
  rw [HalfLengths.num]; ring

include hn in
theorem tgF_eq (H : HalfLengths) : Bolza.PaperSkeleton.IntegratedChart.LengthTaylor.tgF H.T (1 / √H.Δ) (H.x 0) (H.x 1) (H.x 2) (gR nd wg) = ∑ i, ∑ j, wt wg i j * (ω none (pt nd i j) * HalfLengths.num bolza H none (pt nd i j)) := by
  rw [Bolza.PaperSkeleton.IntegratedChart.LengthTaylor.tgF, gR, List.map_ofFn, List.sum_ofFn]; refine Finset.sum_congr rfl fun i _ => ?_
  rw [Function.comp_apply, List.map_ofFn, List.sum_ofFn]; refine Finset.sum_congr rfl fun j _ => ?_
  rw [Function.comp_apply]; refine (H.tri_value (pt_mem hn i j) _ _ _ _).trans ?_
  rw [HalfLengths.num, ω]; ring

include hn in
theorem total_sum (H : HalfLengths) : Bolza.PaperSkeleton.IntegratedChart.LengthTaylor.total H.len (tR nd wg) (gR nd wg) =
    (∑ s, ∑ i, ∑ j, wg i / 2 * (wg j / 2) * Program.q H.len s ((1 + nd i) / 2, (1 + nd j) / 2)) + refSum nd wg := by
  have h (s) : ∑ i, ∑ j, wt wg i j * (ω s (pt nd i j) * HalfLengths.num bolza H s (pt nd i j)) =
      (∑ i, ∑ j, wg i / 2 * (wg j / 2) * Program.q H.len s ((1 + nd i) / 2, (1 + nd j) / 2)) + ∑ i, ∑ j, wt wg i j * (2 * (ω s (pt nd i j) * bolza.J s (pt nd i j))) := by
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun j _ => ?_
    have e := program_q H s (pt_mem hn i j); rw [pt] at e; rw [e, wt, pt]; ring
  rw [refSum, ← Finset.sum_add_distrib, ← Finset.sum_congr rfl fun s _ => h s, Fintype.sum_option, Fin.sum_univ_three]
  simp only [Bolza.PaperSkeleton.IntegratedChart.LengthTaylor.total, ch4_eq, tY_eq, dY_eq, ← x_yy]
  rw [trF_eq wg hn, trF_eq wg hn, trF_eq wg hn, tgF_eq wg hn]; simp only [show ∀ i x, ω (some i) x = 1 from fun _ _ => rfl, one_mul]; ring

/-- **The reduced sum of the block check is the Gauss sum of the program plus the Gauss sum of the reference area term.**
The tables may have the nodes in each order `σ`. -/
theorem total_eq (H : HalfLengths) (Q : Rule n) (σ : Equiv.Perm (Fin n)) :
    Bolza.PaperSkeleton.IntegratedChart.LengthTaylor.total H.len (tR (Q.nodes ∘ σ) (Q.weights ∘ σ)) (gR (Q.nodes ∘ σ) (Q.weights ∘ σ)) = programRule H.len Q Q + refSum (Q.nodes ∘ σ) (Q.weights ∘ σ) := by
  rw [total_sum (nd := Q.nodes ∘ σ) (Q.weights ∘ σ) (fun i => Q.nodes_mem (σ i)), programRule_eq]
  apply congrArg (fun value : ℝ => value + refSum (Q.nodes ∘ σ) (Q.weights ∘ σ))
  refine Finset.sum_congr rfl fun s _ => ?_
  symm; rw [← Equiv.sum_comp σ]; refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Equiv.sum_comp σ]; rfl

end Reduced
end Bolza.PaperSkeleton.IntegratedChart.LengthMap
#print axioms Bolza.PaperSkeleton.IntegratedChart.LengthMap.Reduced.total_eq
