/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.IntegratedChart.TrialSlices.Basis
import Bolza.PaperSkeleton.IntegratedChart.TrialSlices.Quadrature

/-! The whole quadratic form for a fixed coefficient vector, and the mean rows. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.IntegratedChart.TrialSlices.Integrands

open LengthMap Complex Set Reference Quadrature
open Density (HC oc oc_real c_an j_an densities_real)
open Basis (CB CB_real CB_an CB_co CB_le bB)
open TrialRows (Piece)
open KYFiniteReplay.Analytic (Basis)
open scoped BigOperators
open private rowPair from Bolza.PaperSkeleton.IntegratedChart.TrialRows

/-- The real cofactors in the scaled frame and the real volume density.
Their restrictions to the closed square agree with the numerical program. -/
def cof (H : HalfLengths) (s : Piece) (x : ℝ × ℝ) : ℝ × ℝ × ℝ × ℝ :=
  (H.G s x (H.Y s x) (H.Y s x) / H.J s x,
    -(H.G s x (H.X s x) (H.Y s x) / H.J s x),
    H.G s x (H.X s x) (H.X s x) / H.J s x, H.J s x)

theorem cof_program (H : HalfLengths) (s : Piece) {x : ℝ × ℝ} (hx : x ∈ closedSq) :
    Program.C11 H.len s x = (cof H s x).1 ∧
      Program.C12 H.len s x = (cof H s x).2.1 ∧
      Program.C22 H.len s x = (cof H s x).2.2.1 ∧
      Program.Jl H.len s x = (cof H s x).2.2.2 :=
  ⟨(H.prog_C s hx).1, (H.prog_C s hx).2.1, (H.prog_C s hx).2.2, H.prog_Jl s x⟩

section
variable {n : ℕ} (b : Fin n → Basis) (y : Fin n → ℝ)
/-- `2ω[(∂f)ᵀ C ∂f - Λ J f²]` for `f = ∑ y_i b_i` -/
def gR (H : HalfLengths) (s : Piece) (x : ℝ × ℝ) : ℝ :=
  2 * Program.om s x * ((cof H s x).1 * (∑ i, y i * (TrialRows.basisJet s x (b i)).2.1) ^ 2 + 2 * (cof H s x).2.1 * ((∑ i, y i * (TrialRows.basisJet s x (b i)).2.1) * ∑ i, y i * (TrialRows.basisJet s x (b i)).2.2) +
    (cof H s x).2.2.1 * (∑ i, y i * (TrialRows.basisJet s x (b i)).2.2) ^ 2 - 383818 / 100000 * (cof H s x).2.2.2 * (∑ i, y i * (TrialRows.basisJet s x (b i)).1) ^ 2)
def gC (H : HalfLengths) (s : Piece) (r v : ℂ) : ℂ :=
  2 * oc s r * ((HC H s r v).c (HC H s r v).v (HC H s r v).v * (∑ i, (y i : ℂ) * (CB (b i) s r v).x) ^ 2 + 2 * -(HC H s r v).c (HC H s r v).u (HC H s r v).v * ((∑ i, (y i : ℂ) * (CB (b i) s r v).x) * ∑ i, (y i : ℂ) * (CB (b i) s r v).y) +
    (HC H s r v).c (HC H s r v).u (HC H s r v).u * (∑ i, (y i : ℂ) * (CB (b i) s r v).y) ^ 2 - 383818 / 100000 * (HC H s r v).j * (∑ i, (y i : ℂ) * (CB (b i) s r v).f) ^ 2)
/-- `2ω J b` -/
def mR (b : Basis) (H : HalfLengths) (s : Piece) (x : ℝ × ℝ) : ℝ := 2 * Program.om s x * (cof H s x).2.2.2 * (TrialRows.basisJet s x b).1
def mC (b : Basis) (H : HalfLengths) (s : Piece) (r v : ℂ) : ℂ := 2 * oc s r * (HC H s r v).j * (CB b s r v).f
/-- `2ω J` -/
def aR (H : HalfLengths) (s : Piece) (x : ℝ × ℝ) : ℝ := 2 * Program.om s x * (cof H s x).2.2.2

theorem om_co (s : Piece) : Continuous (Program.om s) := by cases s; exacts [continuous_fst, continuous_const]
theorem cof_co (H : HalfLengths) (s : Piece) : ContinuousOn (fun x => (cof H s x).1) closedSq ∧ ContinuousOn (fun x => (cof H s x).2.1) closedSq ∧ ContinuousOn (fun x => (cof H s x).2.2.1) closedSq ∧ ContinuousOn (fun x => (cof H s x).2.2.2) closedSq := by
  have J := H.J_continuousOn s; have J0 (x) (hx : x ∈ closedSq) := (H.J_pos s hx).ne'; have X := H.X_continuous s; have Y := H.Y_continuous s
  exact ⟨(H.G_continuousOn s Y Y).div J J0, ((H.G_continuousOn s X Y).div J J0).neg, (H.G_continuousOn s X X).div J J0, J⟩
theorem jet_co_real (b : Basis) (s : Piece) : Continuous (fun x => (TrialRows.basisJet s x b).1) ∧ Continuous (fun x => (TrialRows.basisJet s x b).2.1) ∧ Continuous fun x => (TrialRows.basisJet s x b).2.2 := by
  have h := CB_co b s
  refine ⟨(continuous_re.comp h.f).congr fun x => ?_, (continuous_re.comp h.x).congr fun x => ?_, (continuous_re.comp h.y).congr fun x => ?_⟩ <;> · simp only [Function.comp_apply, CB_real, CJ.of, ofReal_re]
theorem aR_co (H : HalfLengths) (s : Piece) : ContinuousOn (aR H s) closedSq := (continuous_const.mul (om_co s)).continuousOn.mul (cof_co H s).2.2.2
theorem real_parts (H : HalfLengths) (s : Piece) {x : ℝ × ℝ} (hx : x ∈ closedSq) : (HC H s x.1 x.2).c (HC H s x.1 x.2).v (HC H s x.1 x.2).v = ((cof H s x).1 : ℂ) ∧ -(HC H s x.1 x.2).c (HC H s x.1 x.2).u (HC H s x.1 x.2).v = ((cof H s x).2.1 : ℂ) ∧
    (HC H s x.1 x.2).c (HC H s x.1 x.2).u (HC H s x.1 x.2).u = ((cof H s x).2.2.1 : ℂ) ∧ (HC H s x.1 x.2).j = ((cof H s x).2.2.2 : ℂ) := by
  obtain ⟨c11, c12, c22, j⟩ := cof_program H s hx
  simpa only [c11, c12, c22, j] using densities_real H s hx

theorem gfam (H : HalfLengths) : Fam H (gR b y H) (gC b y H) where
  co s := by
    obtain ⟨c1, c2, c3, c4⟩ := cof_co H s
    have F : Continuous fun x => ∑ i, y i * (TrialRows.basisJet s x (b i)).1 := continuous_finsetSum _ fun i _ => continuous_const.mul (jet_co_real (b i) s).1
    have X : Continuous fun x => ∑ i, y i * (TrialRows.basisJet s x (b i)).2.1 := continuous_finsetSum _ fun i _ => continuous_const.mul (jet_co_real (b i) s).2.1
    have Y : Continuous fun x => ∑ i, y i * (TrialRows.basisJet s x (b i)).2.2 := continuous_finsetSum _ fun i _ => continuous_const.mul (jet_co_real (b i) s).2.2
    exact (continuous_const.mul (om_co s)).continuousOn.mul ((((c1.mul (X.pow 2).continuousOn).add ((continuousOn_const.mul c2).mul (X.mul Y).continuousOn)).add (c3.mul (Y.pow 2).continuousOn)).sub ((continuousOn_const.mul c4).mul (F.pow 2).continuousOn))
  re s x hx := by
    obtain ⟨c1, c2, c3, c4⟩ := real_parts H s hx
    rw [gC, c1, c2, c3, c4, oc_real, gR]; simp only [CB_real, CJ.of]; push_cast; rfl
  an s r v w ho hA hE W0 D0 := by
    have B (i : Fin n) := CB_an (b i) s hE
    have F := Finset.analyticAt_fun_sum Finset.univ fun i _ => (analyticAt_const (v := (y i : ℂ))).mul (B i).f
    have X := Finset.analyticAt_fun_sum Finset.univ fun i _ => (analyticAt_const (v := (y i : ℂ))).mul (B i).x
    have Y := Finset.analyticAt_fun_sum Finset.univ fun i _ => (analyticAt_const (v := (y i : ℂ))).mul (B i).y
    exact (analyticAt_const.mul ho).mul ((((c_an hA W0 D0 hA.2.2 hA.2.2).mul (X.pow 2)).add ((analyticAt_const.mul (c_an hA W0 D0 hA.2.1 hA.2.2).neg).mul (X.mul Y))).add ((c_an hA W0 D0 hA.2.1 hA.2.1).mul (Y.pow 2)) |>.sub
      ((analyticAt_const.mul (j_an hA W0)).mul (F.pow 2)))
theorem mfam (b : Basis) (H : HalfLengths) : Fam H (mR b H) (mC b H) where
  co s := (aR_co H s).mul (jet_co_real b s).1.continuousOn
  re s x hx := by rw [mC, (real_parts H s hx).2.2.2, oc_real, mR]; simp only [CB_real, CJ.of]; push_cast; rfl
  an s r v w ho hA hE W0 D0 := ((analyticAt_const.mul ho).mul (j_an hA W0)).mul (CB_an b s hE).f

variable {H : HalfLengths}

theorem lin_le {a : Fin n → ℂ} {t : Fin n → ℝ} (h : ∀ i, ‖a i‖ ≤ t i) : ‖∑ i, (y i : ℂ) * a i‖ ^ 2 ≤ (∑ i, y i ^ 2) * ∑ i, t i ^ 2 := by
  have e : ‖∑ i, (y i : ℂ) * a i‖ ≤ ∑ i, |y i| * t i := (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => by rw [norm_mul, norm_real, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_left (h i) (abs_nonneg _))
  refine (pow_le_pow_left₀ (norm_nonneg _) e 2).trans ((Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans_eq ?_)
  simp only [sq_abs]
/-- the bound of the form in a cell -/
theorem gC_le {s : Piece} {r v : ℂ} {t : Fin 3 → ℝ × ℝ × ℝ} {o c j S : ℝ} (h : Cell H s r v t o c j)
    (hS : 2 * o * (2 * c * (∑ i, (bB t (b i)).2.1 ^ 2 + ∑ i, (bB t (b i)).2.2 ^ 2) + 383818 / 100000 * j * ∑ i, (bB t (b i)).1 ^ 2) ≤ S) : ‖gC b y H s r v‖ ≤ S * ∑ i, y i ^ 2 := by
  have B (i : Fin n) := CB_le (b i) h.e1
  have hF := lin_le y fun i => (B i).f; have hX := lin_le y fun i => (B i).x; have hY := lin_le y fun i => (B i).y
  have N0 : 0 ≤ ∑ i, y i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have o0 := (norm_nonneg _).trans h.o1; have c0 := (norm_nonneg _).trans h.c1; have j0 := (norm_nonneg _).trans h.j1
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hS N0)
  rw [gC]
  generalize (∑ i, (y i : ℂ) * (CB (b i) s r v).f) = F at *; generalize (∑ i, (y i : ℂ) * (CB (b i) s r v).x) = X at *; generalize (∑ i, (y i : ℂ) * (CB (b i) s r v).y) = Y at *
  generalize (∑ i, y i ^ 2) = N at *; generalize (∑ i, (bB t (b i)).1 ^ 2) = SF at *; generalize (∑ i, (bB t (b i)).2.1 ^ 2) = SX at *; generalize (∑ i, (bB t (b i)).2.2 ^ 2) = SY at *
  have k1 : ‖(HC H s r v).c (HC H s r v).v (HC H s r v).v * X ^ 2‖ ≤ c * ‖X‖ ^ 2 := by rw [norm_mul, norm_pow]; exact mul_le_mul_of_nonneg_right h.c1 (sq_nonneg _)
  have k2 : ‖2 * -(HC H s r v).c (HC H s r v).u (HC H s r v).v * (X * Y)‖ ≤ 2 * c * (‖X‖ * ‖Y‖) := by
    rw [norm_mul, norm_mul, norm_neg, norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num]; exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h.c2 two_pos.le) (by positivity)
  have k3 : ‖(HC H s r v).c (HC H s r v).u (HC H s r v).u * Y ^ 2‖ ≤ c * ‖Y‖ ^ 2 := by rw [norm_mul, norm_pow]; exact mul_le_mul_of_nonneg_right h.c3 (sq_nonneg _)
  have k4 : ‖383818 / 100000 * (HC H s r v).j * F ^ 2‖ ≤ 383818 / 100000 * j * ‖F‖ ^ 2 := by
    rw [norm_mul, norm_mul, norm_pow, show ‖(383818 / 100000 : ℂ)‖ = 383818 / 100000 by simp]; exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h.j1 (by norm_num)) (sq_nonneg _)
  rw [norm_mul, norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num, mul_assoc (2 * o)]
  refine mul_le_mul (mul_le_mul_of_nonneg_left h.o1 two_pos.le) ?_ (norm_nonneg _) (by positivity)
  refine (norm_sub_le _ _).trans ((add_le_add ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add k1 k2)) k3)) k4).trans ?_)
  have a1 := mul_le_mul_of_nonneg_left (add_le_add hX hY) (by positivity : 0 ≤ 2 * c)
  have a2 := mul_le_mul_of_nonneg_left hF (by positivity : 0 ≤ 383818 / 100000 * j)
  have a3 := mul_nonneg c0 (sq_nonneg (‖X‖ - ‖Y‖))
  linarith
theorem mC_le {b : Basis} {s : Piece} {r v : ℂ} {t : Fin 3 → ℝ × ℝ × ℝ} {o c j S : ℝ} (h : Cell H s r v t o c j) (hS : 2 * o * j * (bB t b).1 ≤ S) : ‖mC b H s r v‖ ≤ S := by
  have o0 := (norm_nonneg _).trans h.o1; have j0 := (norm_nonneg _).trans h.j1
  refine le_trans ?_ hS
  rw [mC, norm_mul, norm_mul, norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num]
  exact mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left h.o1 two_pos.le) h.j1 (norm_nonneg _) (by positivity)) (CB_le b h.e1).f (norm_nonneg _) (by positivity)
end

/-- The real even-mean integrand is the literal pinned TrialRows integrand. -/
theorem mR_eq_meanEntry (i : Fin 5) (H : HalfLengths) (s : Piece) (x : ℝ × ℝ) :
    mR (.inl i) H s x = TrialRows.meanEntry H.len i s x := by
  simp only [mR, TrialRows.meanEntry, H.prog_Jl, cof]

/-- Polarization reads each same-parity entry from the same real form. This
also applies when the two indices coincide. -/
theorem quadraticEntry_polarization (H : HalfLengths)
    (e : KYFiniteReplay.Analytic.MatrixEntry) (s : Piece) {x : ℝ × ℝ}
    (hx : x ∈ closedSq) :
    let (i, j) := rowPair e
    2 * TrialRows.quadraticEntry H.len e s x =
      gR (![i, j] : Fin 2 → Basis) (fun _ => 1) H s x -
      gR (fun _ : Fin 1 => i) (fun _ => 1) H s x -
      gR (fun _ : Fin 1 => j) (fun _ => 1) H s x := by
  rcases he : rowPair e with ⟨i, j⟩
  obtain ⟨c11, c12, c22, jvol⟩ := cof_program H s hx
  simp only [TrialRows.quadraticEntry, gR, he, Fin.sum_univ_two, Fin.sum_univ_one,
    Matrix.cons_val_zero, Matrix.cons_val_one, one_mul, c11, c12, c22, jvol]
  ring

end Bolza.PaperSkeleton.IntegratedChart.TrialSlices.Integrands
