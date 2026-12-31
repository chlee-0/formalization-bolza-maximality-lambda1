/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.AreaResponseVarianceRotations
import Bolza.KYBall.AreaResponseVarianceMember
import Bolza.KYBall.AreaResponseAperture

noncomputable section

namespace Bolza.KYBall.AreaResponseVarianceCovariance

open GluedCurve MeasureTheory WPNativeBolzaEvaluation
open AreaResponseVarianceMoments AreaResponseVarianceMember AreaResponseVarianceRotations
open scoped BigOperators ENNReal

private abbrev weighted (G : Geometry) (i j : Fin 3) : Space → ℝ :=
  entry (Inputs.S G) Budgets.round i j

private theorem round_meas (i : Fin 3) : Measurable (fun p => Budgets.round p i) :=
  ((PiLp.continuous_apply (p := 2) (β := fun _ : Fin 3 => ℝ) i).comp
    (continuous_subtypeVal.comp SphereMarking.surface_continuous)).measurable

private theorem round_bound (p : Space) (i : Fin 3) : |Budgets.round p i| ≤ 1 := by
  have h := Finset.single_le_sum (f := fun j => Budgets.round p j ^ 2)
    (fun j _ => sq_nonneg (Budgets.round p j)) (Finset.mem_univ i)
  rw [AreaResponseAperture.round_unit] at h
  apply (sq_le_sq₀ (abs_nonneg _) zero_le_one).mp
  simpa only [sq_abs, one_pow] using h

private theorem weighted_integrable {G : Geometry} {A : ThinPartAmbientL2.Cover G.group G.disjoint}
    (P : Inputs.Frame G A) (bounds : Inputs.Bounds P) (i j : Fin 3) :
    Integrable (weighted G i j) (BolzaSpectralInput.nativeVolume G) := by
  have hs := s_memLp P bounds
  have hmeas : AEStronglyMeasurable (weighted G i j) (BolzaSpectralInput.nativeVolume G) :=
    (hs.aestronglyMeasurable.pow 2).mul ((round_meas i).mul (round_meas j)).aestronglyMeasurable
  apply hs.integrable_sq.mono' hmeas
  exact ae_of_all _ fun p => by
    simp only [weighted, entry, norm_mul, Real.norm_eq_abs, abs_pow, sq_abs]
    calc
      _ ≤ Inputs.S G p ^ 2 * (1 * 1) :=
        mul_le_mul_of_nonneg_left (mul_le_mul (round_bound p i) (round_bound p j)
          (abs_nonneg _) zero_le_one) (sq_nonneg _)
      _ = _ := by ring

private theorem round_rotate (g : GeneratorTransport.Generator) (p : Space) (i : Fin 3) :
    Budgets.round (g.homeomorph p) i =
      SphereGeneratorAction.ambient g (SphereMarking.surface p).val i := by
  have h := congrArg (fun z : SphereMarking.Sphere => z.val i) (SphereGeneratorAction.actual_action g p)
  exact h

private theorem change_variables (G : Geometry) (g : GeneratorTransport.Generator)
    (i j : Fin 3) :
    (∫ p, weighted G i j (g.homeomorph p) ∂BolzaSpectralInput.nativeVolume G) =
      ∫ p, weighted G i j p ∂BolzaSpectralInput.nativeVolume G := by
  rw [AreaResponseMemberData.volume_eq_atlas G]
  exact (T3NativeWPGenerators.native_measurePreserving G g).integral_comp
    g.homeomorph.measurableEmbedding (weighted G i j)

private theorem zero_offdiag (G : Geometry) (i j : Fin 3) (hij : i ≠ j) :
    ∫ p, weighted G i j p ∂BolzaSpectralInput.nativeVolume G = 0 := by
  let g : GeneratorTransport.Generator :=
    if i = 0 ∨ j = 0 then .reciprocal else .negation
  have he (p : Space) : weighted G i j (g.homeomorph p) = -weighted G i j p := by
    simp only [weighted, entry, rotate_invariant, round_rotate]
    fin_cases i <;> fin_cases j <;> norm_num [Fin.ext_iff] at hij <;>
      norm_num [g, SphereGeneratorAction.ambient, Budgets.round, Fin.ext_iff] <;> ring
    all_goals
      apply Or.inl
      rfl
  have h := change_variables G g i j
  simp only [he, integral_neg] at h
  linarith only [h]

private theorem diagonal_cycle (G : Geometry) (i : Fin 3) :
    (∫ p, weighted G (i + 2) (i + 2) p ∂BolzaSpectralInput.nativeVolume G) =
      ∫ p, weighted G i i p ∂BolzaSpectralInput.nativeVolume G := by
  have he (p : Space) : weighted G i i (GeneratorTransport.Generator.cycle.homeomorph p) =
      weighted G (i + 2) (i + 2) p := by
    simp only [weighted, entry, rotate_invariant, round_rotate]
    fin_cases i <;> rfl
  simpa only [he] using change_variables G .cycle i i

private theorem diag_equal (G : Geometry) (i : Fin 3) :
    (∫ p, weighted G i i p ∂BolzaSpectralInput.nativeVolume G) =
      ∫ p, weighted G 0 0 p ∂BolzaSpectralInput.nativeVolume G := by
  have h20 : (∫ p, weighted G 2 2 p ∂BolzaSpectralInput.nativeVolume G) =
      ∫ p, weighted G 0 0 p ∂BolzaSpectralInput.nativeVolume G := diagonal_cycle G 0
  have h12 : (∫ p, weighted G 1 1 p ∂BolzaSpectralInput.nativeVolume G) =
      ∫ p, weighted G 2 2 p ∂BolzaSpectralInput.nativeVolume G := diagonal_cycle G 2
  fin_cases i
  · rfl
  · exact h12.trans h20
  · exact h20

/-- The scalar covariance in KY follows from the actual two half-turns
and the actual cyclic permutation, on the same native measure. -/
theorem moments {G : Geometry} {A : ThinPartAmbientL2.Cover G.group G.disjoint}
    (P : Inputs.Frame G A) (bounds : Inputs.Bounds P) :
    Moments (BolzaSpectralInput.nativeVolume G) (Inputs.S G) Budgets.round := by
  let μ := BolzaSpectralInput.nativeVolume G
  have hi := weighted_integrable P bounds
  have hsum : (∫ p, Inputs.S G p ^ 2 ∂μ) =
      ∑ i : Fin 3, ∫ p, weighted G i i p ∂μ := by
    rw [← integral_finsetSum _ (fun i _ => hi i i)]
    apply integral_congr_ae
    exact ae_of_all _ fun p => by
      simp only [weighted, entry, ← Finset.mul_sum, ← pow_two, AreaResponseAperture.round_unit,
        mul_one]
  refine ⟨hi, ?_⟩
  intro i j
  split_ifs with hij
  · subst j
    have hdiag : (∑ j : Fin 3, ∫ p, weighted G j j p ∂μ) =
        ∑ _ : Fin 3, ∫ p, weighted G 0 0 p ∂μ :=
      Finset.sum_congr rfl (fun j _ => diag_equal G j)
    rw [diag_equal G i, hsum, hdiag, Fin.sum_univ_three]
    ring
  · exact zero_offdiag G i j hij

end Bolza.KYBall.AreaResponseVarianceCovariance
