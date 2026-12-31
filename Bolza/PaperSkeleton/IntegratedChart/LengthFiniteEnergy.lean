/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.IntegratedChart.LengthMapSewn
import Mathlib.Analysis.SpecialFunctions.Arcosh

/-! `lengthSum bolza H`: the energy of the length map from the hexagon with cuffs `(h, h, h)`,
`h = 2 arcosh (1 + √2)`, summed over the four hexagons of the surface. The integrand of the length
energy `q` of the block program is the integrand of `lengthSum`, as an identity of functions.
The section `Program` is the text of the program (`frame`, `piece_chart`, `densities`,
`Engine.forms`). -/

noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.IntegratedChart.LengthMap
open Real MeasureTheory SurfaceTheta.DoubleTrial.KleinDensity

/-! ## The program -/

namespace Program
variable (l : Fin 3 → ℝ)

def a (i : Fin 3) : ℝ := l i / 2
def w (i : Fin 3) : ℝ := cosh (a l i / 2)
def c (i : Fin 3) : ℝ := cosh (a l i)
def x₀ : ℝ := (w l 2 ^ 2 - w l 1 ^ 2) / w l 0
def d₀ : ℝ := √(4 * w l 2 ^ 2 - (x₀ l + w l 0) ^ 2)
def y₀ : ℝ := (w l 1 ^ 2 + w l 2 ^ 2 - w l 0 ^ 2) / d₀ l
def n : Fin 3 → ℝ × ℝ := ![(-w l 0, -y₀ l), (w l 0, -y₀ l), (x₀ l, d₀ l - y₀ l)]
def R2 : ℝ := w l 0 ^ 2 + y₀ l ^ 2
def sig : ℝ := √(R2 l - 1)
def A (i : Fin 3) : ℝ × ℝ := (1 / (sig l * (1 + c l i))) • (c l i • n l i + n l (i + 1))
def B (i : Fin 3) : ℝ × ℝ := (1 / (sig l * (1 + c l i))) • (n l i + c l i • n l (i + 1))
def M (i : Fin 3) : ℝ × ℝ := (sig l / R2 l) • n l i

def th (i : Fin 3) (r : ℝ) : ℝ := tanh (a l i * (r - 1 / 2))
def t (i : Fin 3) (r : ℝ) : ℝ := 1 / 2 + th l i r / (2 * tanh (a l i / 2))
def tp (i : Fin 3) (r : ℝ) : ℝ := a l i * (1 - th l i r ^ 2) / (2 * tanh (a l i / 2))
def C (i : Fin 3) (r : ℝ) : ℝ × ℝ := A l i + t l i r • (B l i - A l i)

/-- `none` is piece 3 of the program, the triangle. -/
def X : Option (Fin 3) → ℝ × ℝ → ℝ × ℝ
  | some i, x => ((1 - x.2) * tp l i x.1) • (B l i - A l i) + x.2 • (M l (i + 1) - M l i)
  | none, x => (M l 1 - M l 0) + x.2 • (M l 2 - M l 1)
def Y : Option (Fin 3) → ℝ × ℝ → ℝ × ℝ
  | some i, x => M l i + x.1 • (M l (i + 1) - M l i) - C l i x.1
  | none, _ => M l 2 - M l 1
def Z : Option (Fin 3) → ℝ × ℝ → ℝ × ℝ
  | some i, x => C l i x.1 + x.2 • Y l (some i) x
  | none, x => M l 0 + x.1 • X l none x
def om : Option (Fin 3) → ℝ × ℝ → ℝ
  | some _, _ => 1
  | none, x => x.1

variable (s : Option (Fin 3)) (x : ℝ × ℝ)
def W : ℝ := 1 - dot (Z l s x) (Z l s x)
def J : ℝ := cross (X l s x) (Y l s x)
def B11 : ℝ := dot (X l s x) (X l s x) - cross (Z l s x) (X l s x) * cross (Z l s x) (X l s x)
def B12 : ℝ := dot (X l s x) (Y l s x) - cross (Z l s x) (X l s x) * cross (Z l s x) (Y l s x)
def B22 : ℝ := dot (Y l s x) (Y l s x) - cross (Z l s x) (Y l s x) * cross (Z l s x) (Y l s x)
def k : ℝ := 1 / (J l s x * √(W l s x))
def C11 : ℝ := k l s x * B22 l s x
def C12 : ℝ := -k l s x * B12 l s x
def C22 : ℝ := k l s x * B11 l s x
/-- `J / W ** 1.5` -/
def Jl : ℝ := J l s x / (W l s x * √(W l s x))

/-- `H_REF` -/
def hRef : ℝ := 2 * arcosh (1 + √2)
/-- `[H_REF] * 3` -/
def ref : Fin 3 → ℝ := fun _ => hRef

/-- The integrand of `q` in `Engine.forms`. -/
def q : ℝ := om s x * (-((C11 l s x - C11 ref s x) * (C22 l s x - C22 ref s x) - (C12 l s x - C12 ref s x) * (C12 l s x - C12 ref s x))) * Jl ref s x

/-- The exact value that the program approximates with a product rule. -/
def energy : ℝ := ∑ s, ∫ x in openSq, q l s x
end Program

/-! ## Rotations -/

def rot (α β : ℝ) (p : ℝ × ℝ) : ℝ × ℝ := (α * p.1 - β * p.2, β * p.1 + α * p.2)

theorem rot_add (α β : ℝ) (p q : ℝ × ℝ) : rot α β (p + q) = rot α β p + rot α β q := by ext <;> simp [rot] <;> ring
theorem rot_smul (α β t : ℝ) (p : ℝ × ℝ) : rot α β (t • p) = t • rot α β p := by ext <;> simp [rot] <;> ring
theorem rot_dot {α β : ℝ} (h : α ^ 2 + β ^ 2 = 1) (p q : ℝ × ℝ) : dot (rot α β p) (rot α β q) = dot p q := by
  simp only [dot, rot]; linear_combination (p.1 * q.1 + p.2 * q.2) * h
theorem rot_cross {α β : ℝ} (h : α ^ 2 + β ^ 2 = 1) (p q : ℝ × ℝ) : cross (rot α β p) (rot α β q) = cross p q := by
  simp only [cross, rot]; linear_combination (p.1 * q.2 - p.2 * q.1) * h

/-- Two vectors with the same products with `u` and `u'` correspond under the rotation from `u` to `u'`. -/
theorem rot_unique {u u' v v' : ℝ × ℝ} {T : ℝ} (hT : 0 < T) (_ : dot u u = T) (h' : dot u' u' = T) (hd : dot u' v' = dot u v) (hc : cross u' v' = cross u v) :
    v' = rot (dot u u' / T) (cross u u' / T) v := by
  simp only [dot, cross] at *
  have e1 : T * v'.1 = (u.1 * u'.1 + u.2 * u'.2) * v.1 - (u.1 * u'.2 - u.2 * u'.1) * v.2 := by
    linear_combination -v'.1 * h' + u'.1 * hd - u'.2 * hc
  have e2 : T * v'.2 = (u.1 * u'.2 - u.2 * u'.1) * v.1 + (u.1 * u'.1 + u.2 * u'.2) * v.2 := by
    linear_combination -v'.2 * h' + u'.2 * hd + u'.1 * hc
  have := hT.ne'
  ext
  · simp only [rot]; field_simp; linear_combination e1
  · simp only [rot]; field_simp; linear_combination e2

/-! ## The program frame is the frame of `HalfLengths` up to a rotation -/

namespace HalfLengths
variable (H : HalfLengths)

/-- The cuff lengths `l = 2 a`. -/
def len (i : Fin 3) : ℝ := 2 * H.a i

theorem prog_a (i : Fin 3) : Program.a H.len i = H.a i := by unfold Program.a len; ring

theorem prog_w (i : Fin 3) : 4 * Program.w H.len i ^ 2 = H.x i := by
  have := cosh_two_mul (H.a i / 2)
  rw [show 2 * (H.a i / 2) = H.a i by ring, sinh_sq] at this
  rw [Program.w, prog_a, HalfLengths.x, this]; ring

theorem w_pos (i : Fin 3) : 0 < Program.w H.len i := cosh_pos _

theorem prog_d : Program.d₀ H.len = √H.Δ / (4 * Program.w H.len 0) := by
  have w0 := H.w_pos 0
  have e : 4 * Program.w H.len 2 ^ 2 - (Program.x₀ H.len + Program.w H.len 0) ^ 2 = H.Δ / (4 * Program.w H.len 0) ^ 2 := by
    rw [Program.x₀, Δ, ← prog_w, ← prog_w, ← prog_w]; field_simp; ring
  rw [Program.d₀, e, sqrt_div H.Δ_pos.le, sqrt_sq (by positivity)]

theorem prog_y : 2 * Program.w H.len 0 * Program.y₀ H.len = H.g 0 := by
  have w0 := H.w_pos 0; have s := sqrt_pos.mpr H.Δ_pos
  rw [Program.y₀, prog_d, g, ← prog_w, ← prog_w, ← prog_w]; simp only [zero_add]
  field_simp; try ring

theorem prog_R2 : Program.R2 H.len = H.T := by
  have w0 := H.w_pos 0; have y := H.prog_y; have t := H.T_mul; have g0 := H.g_g 0 0
  simp only [zero_add] at g0
  have x0 := H.prog_w 0
  have D := H.Δ_pos
  have e : 4 * Program.w H.len 0 ^ 2 * Program.R2 H.len = H.x 0 ^ 2 / 4 + H.g 0 * H.g 0 := by
    rw [Program.R2, ← y, ← x0]; ring
  rw [x0] at e
  have X := H.x_gt 0
  have : 4 * H.Δ * H.x 0 * (Program.R2 H.len - H.T) = 0 := by
    have t' : H.T * H.Δ = H.x 0 * H.x 1 * H.x 2 := t
    have g0' : 4 * H.Δ * (H.g 0 * H.g 0) = H.x 0 * (H.x 1 + H.x 2 - H.x 0) * (H.x 0 * (H.x 1 + H.x 2 - H.x 0)) := H.g_g 0 0
    have hD : H.Δ = 2 * H.x 0 * H.x 1 + 2 * H.x 1 * H.x 2 + 2 * H.x 2 * H.x 0 - H.x 0 ^ 2 - H.x 1 ^ 2 - H.x 2 ^ 2 := rfl
    linear_combination 4 * H.Δ * e + g0' - 4 * H.x 0 * t' + H.x 0 ^ 2 * hD
  have h := (mul_eq_zero.mp this).resolve_left (by positivity)
  linarith

theorem prog_sig : Program.sig H.len = H.τ := by rw [Program.sig, prog_R2]; rfl

theorem prog_dot0 : dot (Program.n H.len 0) (Program.n H.len 0) = H.T := by
  rw [← prog_R2]; change -_ * -_ + -_ * -_ = _; rw [Program.R2]; ring

theorem prog_n : ∃ α β : ℝ, α ^ 2 + β ^ 2 = 1 ∧ ∀ i, Program.n H.len i = rot α β (H.n i) := by
  have w0 := H.w_pos 0; have T := H.T_pos; have y := H.prog_y; have R := H.prog_R2
  have x0 := H.prog_w 0; have x1 := H.prog_w 1; have x2 := H.prog_w 2
  have hx : Program.x₀ H.len * Program.w H.len 0 = Program.w H.len 2 ^ 2 - Program.w H.len 1 ^ 2 := div_mul_cancel₀ _ w0.ne'
  have s := sqrt_pos.mpr H.Δ_pos; have ss := sq_sqrt H.Δ_pos.le
  have dp : 0 < Program.d₀ H.len := by rw [prog_d]; positivity
  have hy : Program.y₀ H.len * Program.d₀ H.len = Program.w H.len 1 ^ 2 + Program.w H.len 2 ^ 2 - Program.w H.len 0 ^ 2 := div_mul_cancel₀ _ dp.ne'
  have hd : 4 * Program.w H.len 0 * Program.d₀ H.len = √H.Δ := by rw [prog_d]; field_simp
  have R' : Program.w H.len 0 ^ 2 + Program.y₀ H.len ^ 2 = H.T := R
  have key (i : Fin 3) (h1 : dot (Program.n H.len 0) (Program.n H.len i) = dot (H.n 0) (H.n i)) (h2 : cross (Program.n H.len 0) (Program.n H.len i) = cross (H.n 0) (H.n i)) :=
    rot_unique T (H.dot_self 0) H.prog_dot0 h1 h2
  refine ⟨dot (H.n 0) (Program.n H.len 0) / H.T, cross (H.n 0) (Program.n H.len 0) / H.T, ?_, ?_⟩
  · have a := H.dot_self 0; have b := H.prog_dot0
    simp only [dot, cross] at *; field_simp
    linear_combination ((Program.n H.len 0).1 * (Program.n H.len 0).1 + (Program.n H.len 0).2 * (Program.n H.len 0).2) * a + H.T * b
  · have n0 : Program.n H.len 0 = (-Program.w H.len 0, -Program.y₀ H.len) := rfl
    have n1 : Program.n H.len 1 = (Program.w H.len 0, -Program.y₀ H.len) := rfl
    have n2 : Program.n H.len 2 = (Program.x₀ H.len, Program.d₀ H.len - Program.y₀ H.len) := rfl
    have e0 := key 0 (by rw [prog_dot0, dot_self]) (by simp only [cross]; ring)
    have e1 := key 1 (by
      rw [show dot (H.n 0) (H.n 1) = H.T - H.x 0 / 2 from H.dot_next 0, n0, n1]
      simp only [dot]; linear_combination R' - x0 / 2) (by
      rw [show cross (H.n 0) (H.n 1) = H.g 0 from H.cross_next 0, n0, n1]
      simp only [cross]; linear_combination y)
    have e2 := key 2 (by
      rw [dot_comm (H.n 0), show dot (H.n 2) (H.n 0) = H.T - H.x 2 / 2 from H.dot_next 2, n0, n2]
      simp only [dot]; linear_combination R' - hx - hy - x2 / 2) (by
      have c : cross (H.n 0) (H.n 2) = -H.g 2 := by rw [← show cross (H.n 2) (H.n 0) = H.g 2 from H.cross_next 2]; simp only [cross]; ring
      have g2 : 2 * √H.Δ * H.g 2 = H.x 2 * (H.x 0 + H.x 1 - H.x 2) := H.g_mul 2
      have hD : H.Δ = 2 * H.x 0 * H.x 1 + 2 * H.x 1 * H.x 2 + 2 * H.x 2 * H.x 0 - H.x 0 ^ 2 - H.x 1 ^ 2 - H.x 2 ^ 2 := rfl
      rw [← x0, ← x1, ← x2] at g2 hD
      rw [c, n0, n2]; simp only [cross]
      apply mul_left_cancel₀ (mul_pos (mul_pos four_pos w0) dp).ne'
      linear_combination 4 * (Program.w H.len 0 ^ 2 + Program.w H.len 0 * Program.x₀ H.len) * hy
        + 4 * (Program.w H.len 1 ^ 2 + Program.w H.len 2 ^ 2 - Program.w H.len 0 ^ 2) * hx
        + (H.g 2 - (4 * Program.w H.len 0 * Program.d₀ H.len + √H.Δ) / 4) * hd - ss / 4 - hD / 4 + g2 / 2)
    intro i; fin_cases i
    exacts [e0, e1, e2]

/-! ## The charts -/

theorem half_pos (i : Fin 3) : 0 < sinh (H.a i / 2) ∧ 0 < cosh (H.a i / 2) := ⟨sinh_pos_iff.mpr (by have := H.pos i; linarith), cosh_pos _⟩

/-- `p` in the form of the program. -/
theorem p_eq (i : Fin 3) (r : ℝ) : H.p i r = 1 / 2 - tanh (H.a i / 2) * tanh (H.a i * (r - 1 / 2)) / 2 := by
  have h1 : H.a i * (1 - r) = H.a i / 2 - H.a i * (r - 1 / 2) := by ring
  have h2 : H.a i * r = H.a i / 2 + H.a i * (r - 1 / 2) := by ring
  have c1 := (cosh_pos (H.a i / 2)).ne'; have c2 := (cosh_pos (H.a i * (r - 1 / 2))).ne'
  rw [p, h1, h2, cosh_sub, cosh_add, tanh_eq_sinh_div_cosh, tanh_eq_sinh_div_cosh]
  field_simp; ring

theorem dp_eq (i : Fin 3) (r : ℝ) : H.a i * sinh (H.a i) / (cosh (H.a i * (1 - r)) + cosh (H.a i * r)) ^ 2 =
    H.a i * tanh (H.a i / 2) * (1 - tanh (H.a i * (r - 1 / 2)) ^ 2) / 2 := by
  have h1 : H.a i * (1 - r) = H.a i / 2 - H.a i * (r - 1 / 2) := by ring
  have h2 : H.a i * r = H.a i / 2 + H.a i * (r - 1 / 2) := by ring
  have h3 : sinh (H.a i) = 2 * sinh (H.a i / 2) * cosh (H.a i / 2) := by rw [← sinh_two_mul]; congr 1; ring
  have c1 := (cosh_pos (H.a i / 2)).ne'; have c2 := (cosh_pos (H.a i * (r - 1 / 2))).ne'
  have e := cosh_sq (H.a i * (r - 1 / 2))
  rw [h1, h2, h3, cosh_sub, cosh_add, tanh_eq_sinh_div_cosh, tanh_eq_sinh_div_cosh]
  generalize cosh (H.a i * (r - 1 / 2)) = C at *; generalize sinh (H.a i * (r - 1 / 2)) = S at *
  have q : 1 - (S / C) ^ 2 = 1 / C ^ 2 := by field_simp; linarith
  rw [q]; field_simp; ring

theorem charts : ∃ α β : ℝ, α ^ 2 + β ^ 2 = 1 ∧ ∀ s x, Program.X H.len s x = rot α β (H.X s x) ∧ Program.Y H.len s x = rot α β (H.Y s x) ∧
    Program.Z H.len s x = rot α β (H.Z s x) := by
  obtain ⟨α, β, h, hn⟩ := H.prog_n
  have t0 := H.τ_pos.ne'
  have hM (i) : Program.M H.len i = H.frame.k • rot α β (H.n i) := by rw [Program.M, prog_sig, prog_R2, hn]; rfl
  refine ⟨α, β, h, fun s x => ?_⟩
  rcases s with _ | i
  · have hX : Program.X H.len none x = rot α β (H.X none x) := by
      simp only [Program.X, X, hM, rot_add, rot_smul]; module
    refine ⟨hX, ?_, ?_⟩
    · simp only [Program.Y, Y, hM, rot_add, rot_smul]; module
    · have e : H.Z none x = (H.frame.k * (1 - x.1)) • H.n 0 + (H.frame.k * (x.1 * (1 - x.2))) • H.n 1 + (H.frame.k * (x.1 * x.2)) • H.n 2 := rfl
      rw [e]; simp only [Program.Z, hX, hM]; simp only [X, rot_add, rot_smul]; module
  · have hc : Program.c H.len i = cosh (H.a i) := by rw [Program.c, prog_a]
    have hc' : 1 + cosh (H.a i) = 2 * cosh (H.a i / 2) ^ 2 := by
      have := cosh_two_mul (H.a i / 2); rw [show 2 * (H.a i / 2) = H.a i by ring, sinh_sq] at this; linarith
    have s1 := (H.half_pos i).1.ne'; have c1 := (H.half_pos i).2.ne'; have e := cosh_sq (H.a i / 2)
    have T0 : tanh (H.a i / 2) ≠ 0 := by rw [tanh_eq_sinh_div_cosh]; exact div_ne_zero s1 c1
    have cc : 1 + cosh (H.a i) ≠ 0 := by rw [hc']; positivity
    have hq : cosh (H.a i) - 1 = (1 + cosh (H.a i)) * tanh (H.a i / 2) ^ 2 := by
      rw [show cosh (H.a i) - 1 = 2 * cosh (H.a i / 2) ^ 2 - 2 by linarith, hc', tanh_eq_sinh_div_cosh]; field_simp; linarith
    have hC (r : ℝ) : Program.C H.len i r = (H.frame.h * H.p i r) • rot α β (H.n i) + (H.frame.h * (1 - H.p i r)) • rot α β (H.n (i + 1)) := by
      have k1 : (cosh (H.a i) - Program.t H.len i r * (cosh (H.a i) - 1)) / (1 + cosh (H.a i)) = H.p i r := by
        rw [Program.t, Program.th, prog_a, p_eq, div_eq_iff cc]
        have : (1 / 2 + tanh (H.a i * (r - 1 / 2)) / (2 * tanh (H.a i / 2))) * (cosh (H.a i) - 1) =
            (cosh (H.a i) - 1) / 2 + (1 + cosh (H.a i)) * tanh (H.a i / 2) * tanh (H.a i * (r - 1 / 2)) / 2 := by
          rw [add_mul]; congr 1
          · ring
          · rw [hq]; field_simp
        rw [this]; ring
      have k2 : (1 + Program.t H.len i r * (cosh (H.a i) - 1)) / (1 + cosh (H.a i)) = 1 - H.p i r := by rw [← k1]; field_simp; ring
      have hh : H.frame.h = 1 / H.τ := rfl
      rw [← k2, ← k1, hh, Program.C, Program.A, Program.B, prog_sig, hc, hn, hn]
      match_scalars <;> (field_simp; try ring)
    have hB (r : ℝ) : Program.tp H.len i r • (Program.B H.len i - Program.A H.len i) =
        (-(H.frame.h * (H.a i * sinh (H.a i) / (cosh (H.a i * (1 - r)) + cosh (H.a i * r)) ^ 2))) • rot α β (H.n i) +
        (H.frame.h * (H.a i * sinh (H.a i) / (cosh (H.a i * (1 - r)) + cosh (H.a i * r)) ^ 2)) • rot α β (H.n (i + 1)) := by
      have k1 : Program.tp H.len i r * (cosh (H.a i) - 1) / (1 + cosh (H.a i)) = H.a i * tanh (H.a i / 2) * (1 - tanh (H.a i * (r - 1 / 2)) ^ 2) / 2 := by
        rw [Program.tp, Program.th, prog_a, hq]; field_simp
      have hh : H.frame.h = 1 / H.τ := rfl
      rw [dp_eq, ← k1, hh, Program.A, Program.B, prog_sig, hc, hn, hn]
      match_scalars <;> (field_simp; try ring)
    have hY : Program.Y H.len (some i) x = rot α β (H.Y (some i) x) := by
      simp only [Program.Y, hC, hM, Y, rot_add, rot_smul]; module
    refine ⟨?_, hY, ?_⟩
    · simp only [Program.X, mul_smul, hB, hM, X, HalfLengths.c, rot_add, rot_smul]; module
    · simp only [Program.Z, hY, hC]; simp only [Y, Z, Frame.trap, Frame.α, Frame.β, rot_add, rot_smul]
      simp only [show H.frame.p = H.p from rfl, show H.frame.n = H.n from rfl]; module

/-! ## The densities -/

theorem prog_W (s : Option (Fin 3)) (x : ℝ × ℝ) : Program.W H.len s x = d (H.Z s x) := by
  obtain ⟨α, β, h, e⟩ := H.charts
  rw [Program.W, (e s x).2.2, rot_dot h, d_eq]

theorem prog_J (s : Option (Fin 3)) (x : ℝ × ℝ) : Program.J H.len s x = cross (H.X s x) (H.Y s x) := by
  obtain ⟨α, β, h, e⟩ := H.charts
  rw [Program.J, (e s x).1, (e s x).2.1, rot_cross h]

theorem prog_Jl (s : Option (Fin 3)) (x : ℝ × ℝ) : Program.Jl H.len s x = H.J s x := by
  rw [Program.Jl, prog_W, prog_J, J]; ring

/-- The program writes the Klein metric with cross products. -/
theorem gram_cross {z : ℝ × ℝ} (hz : 0 < d z) (u v : ℝ × ℝ) : dot u v - cross z u * cross z v = d z ^ 2 * gram z u v := by
  rw [d_eq] at *; have := hz.ne'
  rw [gram]; field_simp; simp only [dot, cross]; ring

theorem prog_C (s : Option (Fin 3)) {x : ℝ × ℝ} (hx : x ∈ closedSq) : Program.C11 H.len s x = H.G s x (H.Y s x) (H.Y s x) / H.J s x ∧
    Program.C12 H.len s x = -(H.G s x (H.X s x) (H.Y s x) / H.J s x) ∧ Program.C22 H.len s x = H.G s x (H.X s x) (H.X s x) / H.J s x := by
  have hd := H.Z_d s hx; have sd := sqrt_pos.mpr hd; have sq := sq_sqrt hd.le; have c := H.cross_pos s hx.2.1 hx.2.2
  have k (g : ℝ) : 1 / (cross (H.X s x) (H.Y s x) * √(d (H.Z s x))) * (d (H.Z s x) ^ 2 * g) = g / H.J s x := by
    rw [J]; have := hd.ne'; have := sd.ne'; have := c.ne'; field_simp; try (rw [sq])
  obtain ⟨α, β, h, e⟩ := H.charts
  refine ⟨?_, ?_, ?_⟩
  · rw [Program.C11, Program.k, Program.B22, prog_J, prog_W, (e s x).2.1, (e s x).2.2, rot_dot h, rot_cross h, gram_cross hd, k]; rfl
  · rw [Program.C12, Program.k, Program.B12, prog_J, prog_W, (e s x).1, (e s x).2.1, (e s x).2.2, rot_dot h, rot_cross h, rot_cross h, gram_cross hd, neg_mul, k]; rfl
  · rw [Program.C22, Program.k, Program.B11, prog_J, prog_W, (e s x).1, (e s x).2.2, rot_dot h, rot_cross h, gram_cross hd, k]; rfl

theorem G_det (s : Option (Fin 3)) {x : ℝ × ℝ} (hx : x ∈ closedSq) :
    H.G s x (H.X s x) (H.X s x) * H.G s x (H.Y s x) (H.Y s x) - H.G s x (H.X s x) (H.Y s x) ^ 2 = H.J s x ^ 2 := by
  have hd := H.Z_d s hx; have sd := sqrt_pos.mpr hd; have sq := sq_sqrt hd.le
  have g := gram_det (z := H.Z s x) (by rw [d_eq] at hd; linarith) (H.X s x) (H.Y s x)
  rw [← d_eq] at g
  rw [G, G, G, g, J]; have := hd.ne'; have := sd.ne'; field_simp; rw [sq]

theorem G_self (s : Option (Fin 3)) {x : ℝ × ℝ} (hx : x ∈ closedSq) : 0 < H.G s x (H.X s x) (H.X s x) := by
  have hd := H.Z_d s hx; have c := H.cross_pos s hx.2.1 hx.2.2; have hd' := hd; rw [d_eq] at hd'
  have p : 0 < dot (H.X s x) (H.X s x) := by
    by_contra h; simp only [dot, not_lt] at h
    have a : (H.X s x).1 = 0 := by nlinarith [mul_self_nonneg (H.X s x).1, mul_self_nonneg (H.X s x).2]
    have b : (H.X s x).2 = 0 := by nlinarith [mul_self_nonneg (H.X s x).1, mul_self_nonneg (H.X s x).2]
    rw [cross, a, b] at c; simp at c
  rw [G, gram]; exact add_pos_of_pos_of_nonneg (div_pos p hd') (div_nonneg (mul_self_nonneg _) (sq_nonneg _))

end HalfLengths

/-! ## The energy of the finite comparison -/

theorem arcosh_ref : 0 < arcosh (1 + √2) ∧ arcosh (1 + √2) ≤ 1.755 := by
  have s : 0 < √2 := sqrt_pos.mpr two_pos
  have s' : √2 < 1.4143 := by rw [sqrt_lt' (by norm_num)]; norm_num
  refine ⟨arcosh_pos (by linarith), ?_⟩
  rw [← arcosh_cosh (show (0 : ℝ) ≤ 1.755 by norm_num)]
  have c : 1 + √2 ≤ cosh 1.755 := by
    have e := cosh_two_mul (1.755 / 2 : ℝ)
    rw [show (2 : ℝ) * (1.755 / 2) = 1.755 by norm_num, cosh_sq] at e
    have m : (1.755 / 2 : ℝ) ≤ sinh (1.755 / 2) := self_le_sinh_iff.mpr (by norm_num)
    rw [e]; nlinarith
  exact (arcosh_le_arcosh (by linarith) (cosh_pos _)).mpr c

/-- The hexagon with cuffs `(h, h, h)`. -/
def bolza : HalfLengths := ⟨fun _ => arcosh (1 + √2), fun _ => arcosh_ref.1, fun _ => arcosh_ref.2⟩

theorem bolza_len : bolza.len = Program.ref := rfl

/-- **The integrand of `q` in the block program is the integrand of `lengthSum`.** -/
theorem program_q (H : HalfLengths) (s : Option (Fin 3)) {x : ℝ × ℝ} (hx : x ∈ closedSq) :
    Program.q H.len s x = HalfLengths.ω s x * (HalfLengths.num bolza H s x - 2 * bolza.J s x) := by
  obtain ⟨a1, a2, a3⟩ := H.prog_C s hx; obtain ⟨b1, b2, b3⟩ := bolza.prog_C s hx
  have d1 := H.G_det s hx; have d2 := bolza.G_det s hx; have j1 := (H.J_pos s hx).ne'; have j2 := (bolza.J_pos s hx).ne'
  have o : Program.om s x = HalfLengths.ω s x := by cases s <;> rfl
  rw [Program.q, o, mul_assoc, a1, a2, a3, ← bolza_len, b1, b2, b3, HalfLengths.prog_Jl, HalfLengths.num]
  congr 1
  generalize H.J s x = j at *; generalize bolza.J s x = j' at *
  field_simp
  linear_combination -j' ^ 2 * d1 - j ^ 2 * d2

theorem program_energy (H : HalfLengths) : Program.energy H.len = lengthSum bolza H :=
  Finset.sum_congr rfl fun s _ => setIntegral_congr_fun op_open.measurableSet fun _ hx => program_q H s (op_sq hx)

/-- The integrand is nonnegative. -/
theorem num_ge (H H' : HalfLengths) (s : Option (Fin 3)) {x : ℝ × ℝ} (hx : x ∈ closedSq) : 2 * H.J s x ≤ HalfLengths.num H H' s x := by
  have d1 := H.G_det s hx; have d2 := H'.G_det s hx; have j1 := H.J_pos s hx; have j2 := H'.J_pos s hx; have g1 := H.G_self s hx; have g2 := H'.G_self s hx
  rw [HalfLengths.num, le_div_iff₀ j2]
  refine le_of_mul_le_mul_left ?_ (mul_pos g1 g2)
  generalize H.J s x = j at *; generalize H'.J s x = j' at *
  generalize H.G s x (H.X s x) (H.X s x) = a at *; generalize H.G s x (H.X s x) (H.Y s x) = b at *; generalize H.G s x (H.Y s x) (H.Y s x) = c at *
  generalize H'.G s x (H'.X s x) (H'.X s x) = a' at *; generalize H'.G s x (H'.X s x) (H'.Y s x) = b' at *; generalize H'.G s x (H'.Y s x) (H'.Y s x) = c' at *
  have : a * a' * (c' * a - 2 * b' * b + a' * c) = (a * b' - a' * b) ^ 2 + (a * j') ^ 2 + (a' * j) ^ 2 := by linear_combination a ^ 2 * d2 + a' ^ 2 * d1
  rw [this]; nlinarith [sq_nonneg (a * b' - a' * b), sq_nonneg (a * j' - a' * j)]

/-- `lengthSum` is four times the energy of the length map on one hexagon. -/
theorem lengthSum_eq (H : HalfLengths) {W : ℂ → ℂ} (hW : ∀ z : HyperbolicPants.Gluing.Piece bolza.native, W (z.1 : ℂ) = ((bolza.nativeMap H z).1 : ℂ)) :
    ∫ z : UpperHalfPlane in HyperbolicPolygons.Area.region bolza.native, distortion (fderiv ℝ W z) = 1 / 4 * lengthSum bolza H := (HalfLengths.energy hW).2

theorem lengthSum_bolza : lengthSum bolza bolza = 0 := by
  refine Finset.sum_eq_zero fun s _ => (setIntegral_congr_fun op_open.measurableSet fun x hx => ?_).trans (integral_zero _ _)
  have d := bolza.G_det s (op_sq hx); have j := (bolza.J_pos s (op_sq hx)).ne'
  have : HalfLengths.num bolza bolza s x = 2 * bolza.J s x := by rw [HalfLengths.num, div_eq_iff j]; linear_combination 2 * d
  simp only [this, sub_self, mul_zero]

/-- The energy for all lengths, for `Problem.lengthEnergy`: the exact value of the program where the length map exists, and `1` where some cuff is
longer than `3.51`. -/
def lengthEnergy (l : Fin 3 → ℝ) : ℝ := open Classical in if ∀ i, l i ≤ 3.51 then Program.energy l else 1

def ofLen (l : Fin 3 → ℝ) (h0 : ∀ i, 0 < l i) (h1 : ∀ i, l i ≤ 3.51) : HalfLengths :=
  ⟨fun i => l i / 2, fun i => half_pos (h0 i), fun i => by have := h1 i; norm_num at this ⊢; linarith⟩

theorem ofLen_len (l : Fin 3 → ℝ) (h0 : ∀ i, 0 < l i) (h1 : ∀ i, l i ≤ 3.51) : (ofLen l h0 h1).len = l :=
  funext fun i => by change 2 * (l i / 2) = l i; ring

theorem lengthEnergy_eq (l : Fin 3 → ℝ) (h0 : ∀ i, 0 < l i) (h1 : ∀ i, l i ≤ 3.51) : lengthEnergy l = lengthSum bolza (ofLen l h0 h1) := by
  rw [lengthEnergy, _root_.ite_eq_left h1, ← program_energy, ofLen_len]

theorem lengthEnergy_long (l : Fin 3 → ℝ) (h : ∃ i, 3.51 < l i) : lengthEnergy l = 1 := by
  obtain ⟨i, h⟩ := h; exact _root_.ite_eq_right fun k => absurd (k i) (not_le.mpr h)

theorem lengthEnergy_nonneg (l : Fin 3 → ℝ) (h0 : ∀ i, 0 < l i) : 0 ≤ lengthEnergy l := by
  by_cases h : ∀ i, l i ≤ 3.51
  · rw [lengthEnergy_eq l h0 h]; exact lengthSum_nonneg bolza _
  · push Not at h; rw [lengthEnergy_long l h]; exact zero_le_one

end Bolza.PaperSkeleton.IntegratedChart.LengthMap

#print axioms Bolza.PaperSkeleton.IntegratedChart.LengthMap.HalfLengths.charts
#print axioms Bolza.PaperSkeleton.IntegratedChart.LengthMap.HalfLengths.prog_C
#print axioms Bolza.PaperSkeleton.IntegratedChart.LengthMap.program_q
#print axioms Bolza.PaperSkeleton.IntegratedChart.LengthMap.program_energy
#print axioms Bolza.PaperSkeleton.IntegratedChart.LengthMap.num_ge
#print axioms Bolza.PaperSkeleton.IntegratedChart.LengthMap.lengthSum_eq
#print axioms Bolza.PaperSkeleton.IntegratedChart.LengthMap.lengthSum_bolza
#print axioms Bolza.PaperSkeleton.IntegratedChart.LengthMap.lengthEnergy_eq
#print axioms Bolza.PaperSkeleton.IntegratedChart.LengthMap.lengthEnergy_long
#print axioms Bolza.PaperSkeleton.IntegratedChart.LengthMap.lengthEnergy_nonneg
