/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.FrameRealizeColumns

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Bolza.KYBall.FrameRealizeGram

open MeasureTheory SpectralTrace MarkedFrameTypes FrameRealizeColumns
open NativeTraceCovariance (axes trialSign)
open BolzaTriangleGeometryQuotient (deckQuotient)
open BolzaTriangleGeometryDeckAction (curveDeckAction)
open BolzaTriangleGeometryIndex (reduceDeck)
open NativeOctahedralRowsRepresentation (rho hgen)
open scoped InnerProductSpace ENNReal

local notation "B" => SigmaLiftBase.markedComparison

private theorem gram_generator (T : Intertwiner) (g : GeneratorTransport.Generator)
    (i j : Fin 3) :
    inner ℝ (column T i) (column T j) =
      trialSign g i * trialSign g j * inner ℝ (column T (axes g i)) (column T (axes g j)) := by
  obtain ⟨lift, _, hlift, _, _⟩ := NativeDeckLift.exists_native_lifts B
  let d := (lift g)⁻¹
  let L : ColumnSpace →ₗᵢ[ℝ] ColumnSpace :=
    Lp.compMeasurePreservingₗᵢ (E := ℝ) (p := 2) ℝ (curveDeckAction B d⁻¹)
      (NativeDeckLiftVolume.deck_measurePreserving B d⁻¹)
  have hrow (k : Fin 3) : L (column T k) = trialSign g k • column T (axes g k) := by
    have ht := DFunLike.congr_fun (T.isIntertwining' d) (Pi.basisFun ℝ (Fin 3) k)
    change T (rho B (reduceDeck (lift g)⁻¹) (Pi.basisFun ℝ (Fin 3) k)) = L (column T k) at ht
    rw [hgen B g (lift g) (hlift g) k, map_smul] at ht
    exact ht.symm
  calc
    _ = inner ℝ (L (column T i)) (L (column T j)) := (L.inner_map_map _ _).symm
    _ = _ := by
      simp only [hrow, real_inner_smul_left, real_inner_smul_right]
      ac_rfl

private theorem opposite_half_turn (i j : Fin 3) (hij : i ≠ j) :
    trialSign .reciprocal i * trialSign .reciprocal j = -1 ∨
    trialSign .negation i * trialSign .negation j = -1 := by
  fin_cases i <;> fin_cases j
  all_goals
    first
    | exact (hij rfl).elim
    | norm_num [trialSign, axes, SphereGeneratorAction.matrix, Octahedral.turnX,
        Octahedral.turnZ]

private theorem offdiag (T : Intertwiner) (i j : Fin 3) (hij : i ≠ j) :
    inner ℝ (column T i) (column T j) = 0 := by
  let c := inner ℝ (column T i) (column T j)
  change c = 0
  rcases opposite_half_turn i j hij with hr | hn
  · have he := gram_generator T .reciprocal i j
    change c = (trialSign .reciprocal i * trialSign .reciprocal j) * c at he
    rw [hr, neg_one_mul] at he
    linarith only [he]
  · have he := gram_generator T .negation i j
    change c = (trialSign .negation i * trialSign .negation j) * c at he
    rw [hn, neg_one_mul] at he
    linarith only [he]

private theorem diag (T : Intertwiner) (i : Fin 3) :
    ‖column T i‖ = ‖column T 0‖ := by
  have hc (j : Fin 3) := gram_generator T .cycle j j
  have h0 := hc 0
  have h1 := hc 1
  norm_num [trialSign, axes, SphereGeneratorAction.matrix, Octahedral.cycle,
    real_inner_self_eq_norm_sq] at h0 h1
  fin_cases i
  · rfl
  · exact h1
  · exact h0.symm

/-- Two half turns kill the mixed entries and the cycle matches the diagonal. -/
theorem exists_common_scale (T : Intertwiner) (hT : T ≠ 0) :
    ∃ a : ℝ, 0 < a ∧ Orthonormal ℝ (fun i => a • column T i) := by
  have hp : 0 < ‖column T 0‖ := by
    by_contra! hn
    have hz : ‖column T 0‖ = 0 := le_antisymm hn (norm_nonneg _)
    apply hT
    apply Representation.IntertwiningMap.ext
    apply (Pi.basisFun ℝ (Fin 3)).ext
    intro i
    change column T i = 0
    exact norm_eq_zero.mp ((diag T i).trans hz)
  let a := ‖column T 0‖⁻¹
  have ha : 0 < a := inv_pos.mpr hp
  refine ⟨a, ha, ⟨?_, ?_⟩⟩
  · intro i
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos ha, diag]
    exact inv_mul_cancel₀ hp.ne'
  · intro i j hij
    rw [real_inner_smul_left, real_inner_smul_right, offdiag T i j hij, mul_zero, mul_zero]

end Bolza.KYBall.FrameRealizeGram
