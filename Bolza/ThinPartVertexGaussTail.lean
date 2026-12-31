/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThinPartVertexGaussModes

/-! The ordinary32/15 even-mode estimate summed with the exact shifted n-point exponent. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Bolza.ThinPartVertexGaussTail
open Set Real MeasureTheory
open ThinPartVertexGaussModes (mode rule)

def modeError (N : ℕ) (x w : Fin N → ℝ) (k : ℕ) : ℝ :=
  (∫ t in (-1:ℝ)..1,mode k t)-rule N x w (mode k)

def factor (n : ℕ) (rho : ℝ) : ℝ :=
  (64/15:ℝ)*(rho⁻¹)^(2*n)/(1-(rho⁻¹)^2)

/-- This is the actual signed-integer exponent; natural subtraction would be incorrect. -/
theorem factor_shifted (n : ℕ) (rho : ℝ) (hr : 1<rho) :
    factor n rho=(64/15:ℝ)*rho^(2-2*(n:ℤ))/(rho^2-1) := by
  have h0 : rho≠0 := by linarith
  have hd : rho^2-1≠0 := by nlinarith
  rw [show (2-2*(n:ℤ))=((2:ℕ):ℤ)-((2*n:ℕ):ℤ) by push_cast;ring,zpow_sub₀ h0]
  simp only [zpow_natCast]
  unfold factor
  simp only [inv_pow]
  field_simp

theorem geometric_majorant (n : ℕ) (rho M : ℝ) (hr : 1<rho) :
    HasSum (fun j : ℕ => (64/15:ℝ)*M*(rho⁻¹)^(2*(n+j))) (M*factor n rho) := by
  have hp : 0<rho⁻¹ := inv_pos.mpr (by linarith)
  have hlt : rho⁻¹<1 := (inv_lt_one₀ (by linarith)).2 hr
  have hsq : |(rho⁻¹)^2|<1 := by
    rw [abs_of_nonneg (sq_nonneg _)]
    nlinarith
  have h := (hasSum_geometric_of_abs_lt_one hsq).mul_left ((64/15:ℝ)*M*(rho⁻¹)^(2*n))
  convert h using 1
  · funext j
    rw [Nat.mul_add,pow_add,pow_mul]
    ring
  · unfold factor
    ring

theorem term_majorant (N n : ℕ) (x w : Fin N → ℝ) (hw : ∀ i,0≤w i) (hs : ∑ i,w i=2)
    (hn : 2≤n) (rho M : ℝ) (hr : 1<rho) (hM : 0≤M) (a : ℕ → ℝ)
    (ha : ∀ j,|a (2*(n+j))|≤2*M*(rho⁻¹)^(2*(n+j))) (j : ℕ) :
    ‖a (2*(n+j))*modeError N x w (2*(n+j))‖≤(64/15:ℝ)*M*(rho⁻¹)^(2*(n+j)) := by
  rw [Real.norm_eq_abs,abs_mul]
  have hmode := ThinPartVertexGaussModes.even_mode_error N x w hw hs (n+j) (by omega)
  have h := mul_le_mul (ha j) hmode (abs_nonneg _) (by positivity)
  change |a (2*(n+j))| *|modeError N x w (2*(n+j))|≤_ at h
  convert h using 1;ring

/-- Summability is derived before any use of the infinite error sum. -/
theorem tail_summable (N n : ℕ) (x w : Fin N → ℝ) (hw : ∀ i,0≤w i) (hs : ∑ i,w i=2)
    (hn : 2≤n) (rho M : ℝ) (hr : 1<rho) (hM : 0≤M) (a : ℕ → ℝ)
    (ha : ∀ j,|a (2*(n+j))|≤2*M*(rho⁻¹)^(2*(n+j))) :
    Summable (fun j : ℕ => a (2*(n+j))*modeError N x w (2*(n+j))) :=
  Summable.of_norm_bounded (geometric_majorant n rho M hr).summable
    (term_majorant N n x w hw hs hn rho M hr hM a ha)

theorem tail_bound (N n : ℕ) (x w : Fin N → ℝ) (hw : ∀ i,0≤w i) (hs : ∑ i,w i=2)
    (hn : 2≤n) (rho M : ℝ) (hr : 1<rho) (hM : 0≤M) (a : ℕ → ℝ)
    (ha : ∀ j,|a (2*(n+j))|≤2*M*(rho⁻¹)^(2*(n+j))) :
    |∑' j : ℕ,a (2*(n+j))*modeError N x w (2*(n+j))|≤M*factor n rho := by
  have hf := tail_summable N n x w hw hs hn rho M hr hM a ha
  simpa only [Real.norm_eq_abs] using hf.hasSum.norm_le_of_bounded
    (geometric_majorant n rho M hr) (term_majorant N n x w hw hs hn rho M hr hM a ha)

/-- The source's corrected constant differs by a factor rho^2 from the unshifted one. -/
theorem n_two_model : factor 2 2=16/45 ∧
    (64/15:ℝ)*(2:ℝ)^(-4:ℤ)/((2:ℝ)^2-1)=4/45 ∧
    factor 2 2=4*((64/15:ℝ)*(2:ℝ)^(-4:ℤ)/((2:ℝ)^2-1)) := by
  norm_num [factor]

end Bolza.ThinPartVertexGaussTail
