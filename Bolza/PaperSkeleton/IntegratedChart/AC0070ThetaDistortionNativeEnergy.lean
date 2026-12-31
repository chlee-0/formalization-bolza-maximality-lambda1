/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.IntegratedChart.AC0070ThetaDistortionRange
import Bolza.PaperSkeleton.IntegratedChart.AC0070ThetaDistortionShear
import Bolza.PaperSkeleton.IntegratedChart.AC0070ThetaDistortionVolume
import Bolza.PaperSkeleton.IntegratedChart.LengthTile
import Bolza.PaperSkeleton.BersDraft.CutTopologySideArea
import Mathlib.Tactic.Linarith

/-! The native energy estimate for one composable pair of lifts, with
the remaining density identities expressed on the intermediate surface. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.IntegratedChart.AC0070ThetaDistortionNativeEnergy

open MeasureTheory Set
open PaperSkeleton.Model (Surface)
open PaperSkeleton.Theta (Point)
open PaperSkeleton.KYGlobal.ShortestMatching (distortionTest)
open KYFiniteReplay.Order22PhysicalComparison (tests)
open ThetaChart.ProjectiveDeckCovariance (coeff)
open LengthMap (EnergyOn)
open AC0070ThetaDistortionRange (strict_test)
open AC0070ThetaDistortionShear (shearCoefficient shear_bound)
open AC0070ThetaDistortionVolume (projection_measurePreserving twist_measurePreserving)
open scoped BigOperators UpperHalfPlane

private theorem integral_pull {X : Surface} {A : Set ℍ} {π : ℍ → X.carrier}
    (hπ : MeasurePreserving π (volume.restrict A) (PaperSkeleton.Model.volume X))
    {f : X.carrier → ℝ} (hf : Integrable f (PaperSkeleton.Model.volume X)) :
    (∫ z in A, f (π z)) = ∫ x, f x ∂PaperSkeleton.Model.volume X := by
  have ha : AEStronglyMeasurable f (Measure.map π (volume.restrict A)) := by
    rw [hπ.map_eq]
    exact hf.aestronglyMeasurable
  rw [← integral_map hπ.aemeasurable ha, hπ.map_eq]

private theorem integrable_push {X : Surface} {A : Set ℍ} {π : ℍ → X.carrier}
    (hπ : MeasurePreserving π (volume.restrict A) (PaperSkeleton.Model.volume X))
    {f : X.carrier → ℝ} (hf : Measurable f)
    {g : ℍ → ℝ} (hg : IntegrableOn g A)
    (h : ∀ᵐ z ∂(volume : Measure ℍ).restrict A, g z = f (π z)) :
    Integrable f (PaperSkeleton.Model.volume X) := by
  rw [← hπ.map_eq]
  exact (integrable_map_measure hf.aestronglyMeasurable hπ.aemeasurable).mpr (hg.congr h)

private theorem length_density_nonneg {X : Surface} {A : Set ℍ} {L : ℍ ≃ₜ ℍ} {k q : ℝ}
    (hk : k < 1) (hL : EnergyOn k q L A)
    (hπ : MeasurePreserving X.projection (volume.restrict A) (PaperSkeleton.Model.volume X))
    {δ : X.carrier → ℝ} (hδ : Measurable δ)
    (h : ∀ᵐ z ∂(volume : Measure ℍ).restrict A,
      CalibrationSum.distortion (coeff L) z = δ (X.projection z)) :
    ∀ᵐ x ∂PaperSkeleton.Model.volume X, 0 ≤ δ x := by
  rw [← hπ.map_eq, ae_map_iff hπ.aemeasurable (measurableSet_le measurable_const hδ)]
  filter_upwards [hL.1, h] with z hz hzδ
  rw [← hzδ]
  have hNorm : ‖coeff L (z : ℂ)‖ ≤ 1 := hz.2.2.trans hk.le
  have hSq : ‖coeff L (z : ℂ)‖ ^ 2 ≤ 1 := by
    simpa only [one_pow] using pow_le_pow_left₀ (norm_nonneg _) hNorm 2
  exact div_nonneg (sq_nonneg _) (sub_nonneg.mpr hSq)

private theorem composition_density_integrable {Y : Surface}
    [IsFiniteMeasure (PaperSkeleton.Model.volume Y)]
    {δ ε : Y.carrier → ℝ} (hδ : Integrable δ (PaperSkeleton.Model.volume Y))
    (hε : Measurable ε) (hδ₀ : ∀ᵐ x ∂PaperSkeleton.Model.volume Y, 0 ≤ δ x)
    (hε₀ : ∀ᵐ x ∂PaperSkeleton.Model.volume Y, 0 ≤ ε x)
    {C : Fin 3 → Set Y.carrier} (hC : ∀ i, MeasurableSet (C i))
    {σ : Fin 3 → Y.carrier → Y.carrier}
    (hσ : ∀ i, MeasurePreserving (σ i) ((PaperSkeleton.Model.volume Y).restrict (C i))
      ((PaperSkeleton.Model.volume Y).restrict (C i)))
    {b : Fin 3 → ℝ}
    (hOff : ∀ᵐ x ∂PaperSkeleton.Model.volume Y, x ∉ ⋃ i, C i → ε x = δ x)
    (hPair : ∀ i, ∀ᵐ x ∂(PaperSkeleton.Model.volume Y).restrict (C i),
      ε x + ε (σ i x) ≤ 2 * (δ x + b i ^ 2 / 4 *
        (11 / 10 * (1 + δ x) + 11 * δ x))) :
    Integrable ε (PaperSkeleton.Model.volume Y) := by
  let ν := PaperSkeleton.Model.volume Y
  let bsum : ℝ := ∑ i, b i ^ 2 / 4
  have hbsum : 0 ≤ bsum := Finset.sum_nonneg fun i _ => div_nonneg (sq_nonneg _) (by norm_num)
  let G (x : Y.carrier) : ℝ :=
    2 * (δ x + bsum * (11 / 10 * (1 + δ x) + 11 * δ x))
  have hInt : Integrable G ν := by
    dsimp only [G]
    have hEnvelope := (((integrable_const (1 : ℝ)).add hδ).const_mul (11 / 10)).add
      (hδ.const_mul 11)
    exact (hδ.add (hEnvelope.const_mul bsum)).const_mul 2
  have hOn (i : Fin 3) : ∀ᵐ x ∂ν, x ∈ C i → ε x ≤ G x := by
    apply (ae_restrict_iff' (hC i)).mp
    filter_upwards [hPair i, (hσ i).quasiMeasurePreserving.ae (ae_restrict_of_ae hε₀),
      ae_restrict_of_ae hδ₀] with x hx hNonneg hdx
    have hTerm : b i ^ 2 / 4 ≤ bsum :=
      Finset.single_le_sum (fun j (_ : j ∈ Finset.univ) =>
        div_nonneg (sq_nonneg (b j)) (by norm_num)) (Finset.mem_univ i)
    have hMul := mul_le_mul_of_nonneg_right hTerm
      (show 0 ≤ 11 / 10 * (1 + δ x) + 11 * δ x by linarith)
    dsimp only [G]
    linarith
  refine hInt.mono' hε.aestronglyMeasurable ?_
  filter_upwards [ae_all_iff.mpr hOn, hOff, hε₀, hδ₀] with x hx ho he hd
  rw [Real.norm_eq_abs, abs_of_nonneg he]
  by_cases hmem : x ∈ ⋃ i, C i
  · obtain ⟨i, hi⟩ := mem_iUnion.mp hmem
    exact hx i hi
  · rw [ho hmem]
    dsimp only [G]
    have hn := mul_nonneg hbsum (show 0 ≤ 11 / 10 * (1 + δ x) + 11 * δ x by linarith)
    linarith

/-- The energy on the reference fundamental domain of the composite
lift is strictly below .09. The length integral is read from the same
length lift on the intermediate fundamental domain. -/
theorem composition_energy_lt_of_native_pair (p : Point) (htest : distortionTest tests p < 0)
    (X Y : Surface) {A B : Set ℍ}
    (hA : letI := ThinPartAmbientCharts.action Y.group
      IsFundamentalDomain Y.group A (volume : Measure ℍ))
    (hB : letI := ThinPartAmbientCharts.action X.group
      IsFundamentalDomain X.group B (volume : Measure ℍ))
    {S : X.carrier → Y.carrier} {L T : ℍ ≃ₜ ℍ}
    (hArea : MeasurePreserving S (PaperSkeleton.Model.volume X) (PaperSkeleton.Model.volume Y))
    (hT : ∀ z, Y.projection (T z) = S (X.projection z))
    {k : ℝ} (hk : k < 1) (hL : EnergyOn k (tests.lengthEnergy p) L A)
    {δ ε : Y.carrier → ℝ} (hδ : Measurable δ) (hε : Measurable ε)
    (hε₀ : ∀ᵐ x ∂PaperSkeleton.Model.volume Y, 0 ≤ ε x)
    (hδL : ∀ᵐ z ∂(volume : Measure ℍ).restrict A,
      CalibrationSum.distortion (coeff L) z = δ (Y.projection z))
    (hεTL : ∀ᵐ z ∂(volume : Measure ℍ).restrict B,
      CalibrationSum.distortion (coeff (T.trans L)) z = ε (Y.projection (T z)))
    {C : Fin 3 → Set Y.carrier} (hC : ∀ i, MeasurableSet (C i))
    (disj : Pairwise fun i j => Disjoint (C i) (C j))
    (hCollarArea : ∀ i, (PaperSkeleton.Model.volume Y).real (C i) ≤ 3.64)
    {σ : Fin 3 → Y.carrier → Y.carrier}
    (hσ : ∀ i, MeasurePreserving (σ i) ((PaperSkeleton.Model.volume Y).restrict (C i))
      ((PaperSkeleton.Model.volume Y).restrict (C i)))
    (hOff : ∀ᵐ x ∂PaperSkeleton.Model.volume Y, x ∉ ⋃ i, C i → ε x = δ x)
    (hPair : ∀ i, ∀ᵐ x ∂(PaperSkeleton.Model.volume Y).restrict (C i),
      ε x + ε (σ i x) ≤ 2 * (δ x + shearCoefficient p i ^ 2 / 4 *
        (11 / 10 * (1 + δ x) + 11 * δ x))) :
    (∫ z in B, CalibrationSum.distortion (coeff (T.trans L)) z) < 0.09 := by
  let ν := PaperSkeleton.Model.volume Y
  letI : IsFiniteMeasure ν :=
    ⟨lt_top_iff_ne_top.mpr (PaperSkeleton.BersDraft.CutTopologySideArea.native_volume_ne_top Y univ)⟩
  have hProj := projection_measurePreserving Y hA
  have hMove := twist_measurePreserving X Y hB hArea hT
  have hδi := integrable_push hProj hδ hL.2.1 hδL
  have hNonneg := length_density_nonneg hk hL hProj hδ hδL
  have hεi := composition_density_integrable hδi hε hNonneg hε₀ hC hσ hOff hPair
  have hδq : (∫ x, δ x ∂ν) = tests.lengthEnergy p := by
    calc
      _ = ∫ z in A, δ (Y.projection z) := (integral_pull hProj hδi).symm
      _ = ∫ z in A, CalibrationSum.distortion (coeff L) z := by
        apply integral_congr_ae
        filter_upwards [hδL] with z hz
        exact hz.symm
      _ = _ := hL.2.2
  calc
    _ = ∫ z in B, ε (Y.projection (T z)) := integral_congr_ae hεTL
    _ = ∫ x, ε x ∂ν := integral_pull hMove hεi
    _ < _ := TwistEnergy.energy_lt hC disj hCollarArea hσ hδi hεi hNonneg
      (shear_bound p) hOff hPair hδq.le (strict_test p htest)

end Bolza.PaperSkeleton.IntegratedChart.AC0070ThetaDistortionNativeEnergy
