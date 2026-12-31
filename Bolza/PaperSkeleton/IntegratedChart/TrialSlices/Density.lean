/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.IntegratedChart.LengthSliceTrapezoid

/-! The cofactors, volume density and piece weight in the complex length chart. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.IntegratedChart.TrialSlices.Density

open LengthMap Complex
abbrev Piece := Option (Fin 3)
abbrev C2 := ℂ × ℂ

variable (H : HalfLengths)
def HC : Piece → ℂ → ℂ → Cols
  | none, r, v => H.tri r v
  | some j, r, v => H.trp j r v
def oc : Piece → ℂ → ℂ
  | none, r => r
  | some _, _ => 1
theorem HC_real (s : Piece) (x : ℝ × ℝ) : HC H s x.1 x.2 = H.cols s x := by
  rcases s with _ | j
  · exact H.tri_real x.1 x.2
  · exact H.trp_real j x.1 x.2
theorem oc_real (s : Piece) (x : ℝ × ℝ) : oc s x.1 = (Program.om s x : ℂ) := by cases s <;> simp [oc, Program.om]
theorem c_an {A : ℂ → Cols} {p q : ℂ → C2} {w : ℂ} (hA : Cols.Analytic A w) (W0 : 0 < (A w).W.re) (D0 : (A w).D ≠ 0) (hp : AnalyticAt ℂ p w) (hq : AnalyticAt ℂ q w) : AnalyticAt ℂ (fun t => (A t).c (p t) (q t)) w := by
  have W : AnalyticAt ℂ (fun t => (A t).W) w := analyticAt_const.sub (analytic_dotC hA.1 hA.1)
  have R : AnalyticAt ℂ (fun t => LengthMap.rt (A t).W) w := W.cpow analyticAt_const (mem_slitPlane_iff.mpr (Or.inl W0))
  have D : AnalyticAt ℂ (fun t => (A t).D) w := analytic_crossC hA.2.1 hA.2.2
  exact (((analytic_dotC hp hq).mul R).add (((analytic_dotC hA.1 hp).mul (analytic_dotC hA.1 hq)).div R (rt_ne W0))).div D D0
theorem j_an {A : ℂ → Cols} {w : ℂ} (hA : Cols.Analytic A w) (W0 : 0 < (A w).W.re) : AnalyticAt ℂ (fun t => (A t).j) w := by
  have W : AnalyticAt ℂ (fun t => (A t).W) w := analyticAt_const.sub (analytic_dotC hA.1 hA.1)
  have R : AnalyticAt ℂ (fun t => LengthMap.rt (A t).W) w := W.cpow analyticAt_const (mem_slitPlane_iff.mpr (Or.inl W0))
  exact (analytic_crossC hA.2.1 hA.2.2).div (W.mul R) (mul_ne_zero (ne_of_re W0) (rt_ne W0))

/-- The complex densities have exactly the real program's cofactor signs
and volume normalization. -/
theorem densities_real (H : HalfLengths) (s : Piece) {x : ℝ × ℝ} (hx : x ∈ closedSq) :
    let A := HC H s x.1 x.2
    A.c A.v A.v = (Program.C11 H.len s x : ℂ) ∧
      -A.c A.u A.v = (Program.C12 H.len s x : ℂ) ∧
      A.c A.u A.u = (Program.C22 H.len s x : ℂ) ∧
      A.j = (Program.Jl H.len s x : ℂ) := by
  dsimp only
  rw [HC_real]
  obtain ⟨c11, c12, c22⟩ := H.prog_C s hx
  rw [c11, c12, c22, H.prog_Jl]
  exact ⟨H.cols_c s hx _ _, by
    change -(H.cols s x).c (up _) (up _) = _
    rw [H.cols_c s hx, Complex.ofReal_neg],
    H.cols_c s hx _ _, H.cols_j s hx⟩

end Bolza.PaperSkeleton.IntegratedChart.TrialSlices.Density
