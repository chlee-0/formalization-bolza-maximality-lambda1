/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.YangYau.DegreeEnergyBase
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.ChangeOfVariables
import TauCeti.MeasureTheory.Constructions.BorelSpace.Basic

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Bolza.PaperSkeleton.YangYau.DegreeEnergyChart

open Bundle MeasureTheory Set TauCeti
open scoped ContDiff ENNReal Manifold
open Model ThinPartFermi DegreeEnergyBase

local notation "P" => 𝓘(ℝ, Plane)

private theorem basis_coordinateVector (i : Fin 2) :
    Module.Basis.finTwoProd ℝ i = ThinPartFermiMetricVolume.coordinateVector i := by
  fin_cases i
  · exact Module.Basis.finTwoProd_zero ℝ
  · exact Module.Basis.finTwoProd_one ℝ

/-- In source coordinates the image Gram matrix is the source Gram matrix
multiplied by the squared dilation. Its square-root determinant scales by
that same factor in real dimension two. -/
theorem chart_jacobian {X : Surface} {f : X.carrier → RoundSphere}
    (hf : ContMDiff P (𝓡 2) ∞ f) {a : X.carrier → ℝ}
    (ha : ConformalFactor X f a) (c : OpenPartialHomeomorph X.carrier Plane)
    (hc : c ∈ IsManifold.maximalAtlas P ω X.carrier) {p : Plane} (hp : p ∈ c.target) :
    riemannianJacobian (I := 𝓡 2) (Module.Basis.finTwoProd ℝ) (f ∘ c.symm) p =
      a (c.symm p) * ThinPartSourceChartGram.density c.symm p := by
  classical
  have hd := mfderiv_comp p (hf.mdifferentiableAt (by simp) (x := c.symm p))
    ((contMDiffAt_symm_of_mem_maximalAtlas (I := P) hc hp).mdifferentiableAt (by simp))
  have hgram :
      Matrix.gram ℝ (fun i => mfderiv P (𝓡 2) (f ∘ c.symm) p (Module.Basis.finTwoProd ℝ i)) =
        a (c.symm p) • ThinPartSourceChartGram.gram c.symm p := by
    ext i j
    simp only [Matrix.gram_apply, basis_coordinateVector, hd, Matrix.smul_apply,
      smul_eq_mul, ThinPartSourceChartGram.gram]
    exact ha (c.symm p)
      (mfderiv P P c.symm p (ThinPartFermiMetricVolume.coordinateVector i))
      (mfderiv P P c.symm p (ThinPartFermiMetricVolume.coordinateVector j))
  rw [riemannianJacobian_eq_sqrt_det_gram, hgram, Matrix.det_smul, Fintype.card_fin,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (conformalFactor_nonneg ha _),
    ThinPartSourceChartGram.density]

private theorem native_chart_lintegral (X : Surface)
    (c : OpenPartialHomeomorph X.carrier Plane)
    (hc : c ∈ IsManifold.maximalAtlas P ω X.carrier) {s : Set X.carrier}
    (hs : MeasurableSet s) (hsub : s ⊆ c.source)
    (φ : X.carrier → ℝ≥0∞) (hφ : Measurable φ) :
    (∫⁻ x in s, φ x ∂Model.volume X) =
      ∫⁻ p in c.target ∩ c.symm ⁻¹' s,
        ENNReal.ofReal (ThinPartSourceChartGram.density c.symm p) * φ (c.symm p) := by
  let t := c.target ∩ c.symm ⁻¹' s
  have ht : MeasurableSet t := by
    simpa only [t, inter_comm] using
      c.continuousOn_symm.measurableSet_preimage_inter c.open_target.measurableSet hs
  change (∫⁻ x in s, φ x ∂ThinPartSourceAtlasVolume.atlasVolume) = _
  rw [ThinPartSourceAtlasVolume.atlasVolume_eq X.group X.disjoint X.projection X.quotient
      X.projection_eq X.localDiffeo X.pullback,
    ← Measure.restrict_restrict_of_subset hsub,
    ← ThinPartSourceAtlasVolume.chartMeasure_eq_restrict X.group X.disjoint X.projection
      X.quotient X.projection_eq X.localDiffeo X.pullback c hc,
    ThinPartSourceAtlasVolume.chartMeasure_restrict X.group X.disjoint X.projection
      X.quotient X.projection_eq X.localDiffeo X.pullback c s hs,
    lintegral_map' hφ.aemeasurable
      (ThinPartSourceAtlasVolume.inverse_aemeasurable X.group X.disjoint X.projection
        X.quotient X.projection_eq X.localDiffeo X.pullback c t ht inter_subset_left)]
  exact ThinPartSourceAtlasVolume.coordinate_lintegral X.group X.disjoint X.projection
    X.quotient X.projection_eq X.localDiffeo X.pullback c hc t ht inter_subset_left _

/-- TauCeti change of variables on one measurable injective source piece.
The source measure is the project's installed-metric volume. -/
theorem chart_lintegral_factor {X : Surface} {f : X.carrier → RoundSphere}
    (hf : ContMDiff P (𝓡 2) ∞ f) {a : X.carrier → ℝ}
    (ha : ConformalFactor X f a) (hameas : Measurable a)
    (c : OpenPartialHomeomorph X.carrier Plane)
    (hc : c ∈ IsManifold.maximalAtlas P ω X.carrier) {s : Set X.carrier}
    (hs : MeasurableSet s) (hsub : s ⊆ c.source) (hinj : InjOn f s) :
    (∫⁻ x in s, ENNReal.ofReal (a x) ∂Model.volume X) =
      riemannianVolume (𝓡 2) RoundSphere (f '' s) := by
  let t := c.target ∩ c.symm ⁻¹' s
  have ht : MeasurableSet t := by
    simpa only [t, inter_comm] using
      c.continuousOn_symm.measurableSet_preimage_inter c.open_target.measurableSet hs
  have hback : c.symm '' t = s := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨p, hp, rfl⟩
      exact hp.2
    · intro x hx
      exact ⟨c x, ⟨c.map_source (hsub hx), by simpa only [mem_preimage, c.left_inv (hsub hx)]⟩,
        c.left_inv (hsub hx)⟩
  have himage : (f ∘ c.symm) '' t = f '' s := by
    calc
      _ = f '' (c.symm '' t) := (Set.image_image f c.symm t).symm
      _ = _ := congrArg (fun u => f '' u) hback
  have hdim : Module.finrank ℝ Plane = Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) :=
    plane_finrank.trans finrank_euclideanSpace_fin.symm
  have hcov := (Module.Basis.finTwoProd ℝ).setLIntegral_riemannianVolume_image_of_injOn
    (I := 𝓡 2) hdim ht (hinj.comp (c.symm.injOn.mono inter_subset_left) (fun _ hp => hp.2))
    (fun p hp => (hf.mdifferentiableAt (by simp) (x := c.symm p)).comp p
      ((contMDiffAt_symm_of_mem_maximalAtlas (I := P) hc hp.1).mdifferentiableAt (by simp)))
    (fun _ => 1)
  rw [himage, Module.Basis.addHaar_finTwoProd] at hcov
  simp only [mul_one, setLIntegral_one] at hcov
  rw [native_chart_lintegral X c hc hs hsub _ hameas.ennreal_ofReal, hcov]
  apply setLIntegral_congr_fun ht
  intro p hp
  dsimp only
  rw [chart_jacobian hf ha c hc hp.1, ENNReal.ofReal_mul (conformalFactor_nonneg ha _), mul_comm]

end Bolza.PaperSkeleton.YangYau.DegreeEnergyChart
