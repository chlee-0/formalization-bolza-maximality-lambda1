/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.IntegratedChart.LengthSeamLipschitz
import Bolza.PaperSkeleton.ThetaChart.MarkingAE
import Bolza.PeakMarkedChart.Deck

noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.IntegratedChart.LengthLiftRegularity

open Set Model
open PeakMarkedChart.Deck (Lift exists_deck_for_lift)
open MetricPants.DeckSeamLocalFiniteness (translateFamily)
open LengthSeamLipschitz (lipschitz_of_deck_tiles)
open scoped UpperHalfPlane Topology

/-- The lift has the same Lipschitz constant as its restrictions to the
placed tiles. Equivariance transfers those bounds to all deck translates. -/
theorem lift_lipschitz_of_tiles {ι : Type*} [Finite ι] {X Y : Surface}
    {e : X.carrier ≃ₜ Y.carrier} (F : Lift e) (T : ι → Set ℍ)
    (hT : ∀ i, IsCompact (T i))
    (hcover : ∀ z : ℍ, ∃ (g : X.group) (i : ι) (p : ℍ), p ∈ T i ∧
      (g : ℍ ≃ᵢ ℍ) p = z)
    {C : NNReal} (hC : ∀ i, LipschitzOnWith C F.map (T i)) :
    LipschitzWith C F.map := by
  refine lipschitz_of_deck_tiles X ⊤ T hT ?_ F.map.continuous ?_
  · intro z
    obtain ⟨g, i, p, hp, rfl⟩ := hcover z
    exact ⟨⟨i, ⟨g, Subgroup.mem_top _⟩⟩, p, hp, rfl⟩
  · rintro ⟨i, g⟩
    obtain ⟨d, hd⟩ := exists_deck_for_lift F g.val
    apply LipschitzOnWith.of_dist_le_mul
    rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩
    change dist (F.map ((g.val : ℍ ≃ᵢ ℍ) p)) (F.map ((g.val : ℍ ≃ᵢ ℍ) q)) ≤
      (C : ℝ) * dist ((g.val : ℍ ≃ᵢ ℍ) p) ((g.val : ℍ ≃ᵢ ℍ) q)
    rw [← hd p, ← hd q, (d : ℍ ≃ᵢ ℍ).dist_eq, (g.val : ℍ ≃ᵢ ℍ).dist_eq]
    exact (hC i).dist_le_mul p hp q hq

/-- A two-sided intrinsic distance bound gives the planar regularity
condition used by the native marking theorem. -/
theorem locally_lipschitz_expression (U : ℍ ≃ₜ ℍ) {C D : NNReal}
    (hC : LipschitzWith C U) (hD : LipschitzWith D U.symm) :
    ∀ z : ℍ, ∃ K, ∃ s ∈ 𝓝 (z : ℂ),
      LipschitzOnWith K (WPNativeQuadraticPullback.upperExpression U) s := by
  let k : ℝ := (C : ℝ) + (D : ℝ) + 1
  have hk : 1 ≤ k := by dsimp [k]; linarith [C.coe_nonneg, D.coe_nonneg]
  have hCk : (C : ℝ) ≤ k := by dsimp [k]; linarith [D.coe_nonneg]
  have hDk : (D : ℝ) ≤ k := by dsimp [k]; linarith [C.coe_nonneg]
  have h : ThetaChart.MarkingSign.LocalBound k U := by
    intro z
    refine ⟨1, zero_lt_one, fun u _ v _ => ⟨?_, ?_⟩⟩
    · have hd := hD.dist_le_mul (U u) (U v)
      rw [U.symm_apply_apply, U.symm_apply_apply] at hd
      exact hd.trans (mul_le_mul_of_nonneg_right hDk dist_nonneg)
    · exact (hC.dist_le_mul u v).trans (mul_le_mul_of_nonneg_right hCk dist_nonneg)
  intro z
  obtain ⟨r, K, hr, hK⟩ := ThetaChart.MarkingAE.exists_lipschitz_ball hk h z
  exact ⟨K, Metric.ball (z : ℂ) r, Metric.ball_mem_nhds _ hr, hK⟩

end Bolza.PaperSkeleton.IntegratedChart.LengthLiftRegularity

#print axioms Bolza.PaperSkeleton.IntegratedChart.LengthLiftRegularity.lift_lipschitz_of_tiles
#print axioms Bolza.PaperSkeleton.IntegratedChart.LengthLiftRegularity.locally_lipschitz_expression
