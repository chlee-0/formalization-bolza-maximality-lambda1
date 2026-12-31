/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module
public import Bolza.LocalMaximalityEuclideanNegativeVector
public import Bolza.LocalMaximalityNativeTestPatching
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace Bolza.LocalMaximalityNegativeFlux
open Topology MeasureTheory Set Filter Bundle
open scoped UpperHalfPlane ENNReal ContDiff Manifold InnerProductSpace
open ThinPartFermi ThinPartEmbeddedCollar ThinPartAmbientCharts ThinPartAmbientDivergence
open ThinPartAmbientScalarH1 ThinPartEuclideanH1 ThinPartAmbientChartTests
local notation "P" => 𝓘(ℝ,Plane)
variable (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ) (ha : AnalyticAction Γ)
  (A : ThinPartAmbientL2.Cover Γ h)
local notation "ν" => ThinPartAmbientVolume.metricVolume Γ h

/-- Actual flux loads retain the pointwise additivity of the coordinate test fields. -/
theorem fluxLoad_add_ae (z : ℍ) (V W Z : Plane → Plane)
    (hV : ContDiff ℝ 1 V) (hW : ContDiff ℝ 1 W) (hZ : ContDiff ℝ 1 Z)
    (cV : HasCompactSupport V) (cW : HasCompactSupport W) (cZ : HasCompactSupport Z)
    (sV : tsupport V ⊆ (localChart Γ h z).target)
    (sW : tsupport W ⊆ (localChart Γ h z).target)
    (sZ : tsupport Z ⊆ (localChart Γ h z).target)
    (he : ∀ p,Z p=V p+W p) (u : ScalarH1 A ha) :
    let X := fluxTest Γ h ha z V hV cV sV
    let Y := fluxTest Γ h ha z W hW cW sW
    let T := fluxTest Γ h ha z Z hZ cZ sZ
    let hx := chartField_inside Γ h z _ (densityFlux_compact V cV) ((densityFlux_support V).trans sV)
    let hy := chartField_inside Γ h z _ (densityFlux_compact W cW) ((densityFlux_support W).trans sW)
    let ht := chartField_inside Γ h z _ (densityFlux_compact Z cZ) ((densityFlux_support Z).trans sZ)
    fluxLoad Γ h ha A z T ht u =ᵐ[volume]
      (fun p => fluxLoad Γ h ha A z X hx u p+fluxLoad Γ h ha A z Y hy u p) := by
  letI := chartedSpace Γ h
  letI := analytic_manifold Γ h ha
  letI : RiemannianBundle (fun q : Ambient Γ => TangentSpace P q) := ThinPartAmbientMetric.bundle Γ h ha
  dsimp only
  let X := fluxTest Γ h ha z V hV cV sV
  let Y := fluxTest Γ h ha z W hW cW sW
  let T := fluxTest Γ h ha z Z hZ cZ sZ
  let hx := chartField_inside Γ h z _ (densityFlux_compact V cV) ((densityFlux_support V).trans sV)
  let hy := chartField_inside Γ h z _ (densityFlux_compact W cW) ((densityFlux_support W).trans sW)
  let ht := chartField_inside Γ h z _ (densityFlux_compact Z cZ) ((densityFlux_support Z).trans sZ)
  have hfields (q : Ambient Γ) : T.field q=X.field q+Y.field q := by
    change chartField Γ h z (densityFlux Z) q=chartField Γ h z (densityFlux V) q+chartField Γ h z (densityFlux W) q
    by_cases hq : q ∈ (localChart Γ h z).source
    · rw [chartField_source Γ h z _ q hq,chartField_source Γ h z _ q hq,chartField_source Γ h z _ q hq]
      simp only [densityFlux,he,smul_add,map_add]
    · simp only [chartField,indicator_of_notMem hq,zero_add]
  filter_upwards [fluxLoad_ae Γ h ha A z X hx u,fluxLoad_ae Γ h ha A z Y hy u,
    fluxLoad_ae Γ h ha A z T ht u,pull_ae Γ h ha z (pairing_ae Γ h ha A u X),
    pull_ae Γ h ha z (pairing_ae Γ h ha A u Y),pull_ae Γ h ha z (pairing_ae Γ h ha A u T)] with p hX hY hT hpX hpY hpT
  rw [hX,hY,hT]
  by_cases hp : p ∈ (localChart Γ h z).target
  · simp only [scalarFunction,indicator_of_mem hp,hpX hp,hpY hp,hpT hp,hfields,inner_add_right]
    ring
  · simp only [scalarFunction,indicator_of_notMem hp,mul_zero,zero_add]

/-- Borel scalar indicators can be retained through the actual Gram-density integral transport. -/
theorem indicator_flux_integral (f : Ambient Γ → ℝ) (hf : Measurable f)
    (z : ℍ) (X : ThinPartAmbientWeakTests.TestField Γ h ha)
    (hs : tsupport X.field ⊆ (localChart Γ h z).source) (u : ScalarH1 A ha) :
    (∫ p,if f (projection Γ p)<0 then fluxLoad Γ h ha A z X hs u p else 0) =
      ∫ q,(if f q<0 then pairing Γ h ha A u X q else 0) ∂ν := by
  let F : Ambient Γ → ℝ := fun q => if f q<0 then pairing Γ h ha A u X q else 0
  have hs' : MeasurableSet {q | f q<0} := measurableSet_lt hf measurable_const
  have hi : Integrable F ν := by
    convert (pairing_integrable Γ h ha A u X).indicator hs' using 1
    funext q
    simp only [F,Set.indicator_apply,Set.mem_setOf_eq]
  have hc := ThinPartAmbientVolume.chart_integral Γ h ha z F hi.aestronglyMeasurable.restrict
  have he : ((localChart Γ h z).symm : Plane → Ambient Γ)=projection Γ := funext (localChart_symm Γ h z)
  rw [he] at hc
  have hz : ∀ᵐ q ∂ν,q ∉ (localChart Γ h z).source → F q=0 := by
    filter_upwards [pairing_support Γ h ha A u X] with q hq hn
    have h0 := hq (fun hx => hn (hs hx))
    dsimp [F]
    split_ifs <;> simp_all
  calc
    _ = ∫ p,Real.cosh p.1*(localChart Γ h z).target.indicator (fun p => F (projection Γ p)) p := by
      apply integral_congr_ae
      filter_upwards [fluxLoad_ae Γ h ha A z X hs u] with p hp
      rw [hp]
      by_cases ht : p ∈ (localChart Γ h z).target
      · simp only [scalarFunction,indicator_of_mem ht,F]
        split_ifs <;> simp
      · simp only [scalarFunction,indicator_of_notMem ht,mul_zero,ite_self]
    _ = ∫ p,(localChart Γ h z).target.indicator (fun p => F (projection Γ p)) p ∂ThinPartAmbientVolume.coordinateVolume := by
      rw [coordinateVolume_weighted,ThinPartWeightedDivergence.weighted_integral _
        (by fun_prop) (fun p => (Real.cosh_pos p.1).le)]
    _ = ∫ p in (localChart Γ h z).target,F (projection Γ p) ∂ThinPartAmbientVolume.coordinateVolume :=
      integral_indicator (localChart Γ h z).open_target.measurableSet
    _ = ∫ q in (localChart Γ h z).source,F q ∂ν := hc
    _ = _ := setIntegral_eq_integral_of_ae_compl_eq_zero hz

/-- Every native chart-supported test is an actual coordinate flux test. The
positive Gram factor and its inverse are derived in the actual presentation. -/
theorem exists_flux_presentation (z : ℍ) (X : ThinPartAmbientWeakTests.TestField Γ h ha)
    (hs : tsupport X.field ⊆ (localChart Γ h z).source) :
    ∃ (V : Plane → Plane) (hV : ContDiff ℝ 1 V) (hc : HasCompactSupport V)
      (ht : tsupport V ⊆ (localChart Γ h z).target),
      (fluxTest Γ h ha z V hV hc ht).field=X.field := by
  letI := chartedSpace Γ h
  let Y := ThinPartAmbientStokes.patchField Γ h ha z X
  let V : Plane → Plane := fun p => Real.cosh p.1 • Y p
  have hV : ContDiff ℝ 1 V :=
    (show ContDiff ℝ 1 (fun p : Plane => Real.cosh p.1) by fun_prop).smul
      (ThinPartAmbientStokes.patch_C1 Γ h ha z X hs)
  have hc : HasCompactSupport V := by
    change HasCompactSupport ((fun p : Plane => Real.cosh p.1) • Y)
    exact (ThinPartAmbientStokes.patch_compact Γ h ha z X hs).smul_left
  have ht : tsupport V ⊆ (localChart Γ h z).target := by
    apply (closure_mono (show Function.support V ⊆ Function.support Y from ?_)).trans
      (ThinPartAmbientStokes.patch_target Γ h ha z X hs)
    intro p hp hn
    exact hp (by dsimp [V];rw [hn,smul_zero])
  refine ⟨V,hV,hc,ht,?_⟩
  have hd : densityFlux V=Y := by
    funext p
    change (Real.cosh p.1)⁻¹ • (Real.cosh p.1 • Y p)=Y p
    rw [smul_smul,inv_mul_cancel₀ (ne_of_gt (Real.cosh_pos p.1)),one_smul]
  change chartField Γ h z (densityFlux V)=X.field
  rw [hd]
  funext q
  by_cases hq : q ∈ (localChart Γ h z).source
  · rw [chartField_source Γ h z Y q hq]
    have hp : localChart Γ h z q ∈ (localChart Γ h z).target := (localChart Γ h z).map_source hq
    have he : projection Γ (localChart Γ h z q)=q :=
      (localChart_symm Γ h z _).symm.trans ((localChart Γ h z).left_inv hq)
    change mfderiv P P (projection Γ) (localChart Γ h z q)
      ((localChart Γ h z).target.indicator (testField Γ h X.field) (localChart Γ h z q))=X.field q
    rw [indicator_of_mem hp,testField_forward Γ h ha,he]
  · have hz : X.field q=0 := image_eq_zero_of_notMem_tsupport (fun hn => hq (hs hn))
    simp only [chartField,indicator_of_notMem hq,hz]


/-- The literal flux load cancels the positive Gram density against the inverse
factor in the actual chart tangent field. Only the ORIGINAL H1 gradient is used. -/
theorem coordinate_load_ae (z : ℍ) (V : Plane → Plane) (hV : ContDiff ℝ 1 V)
    (hc : HasCompactSupport V) (hs : tsupport V ⊆ (localChart Γ h z).target) (u : ScalarH1 A ha) :
    letI := chartedSpace Γ h
    letI := analytic_manifold Γ h ha
    letI : RiemannianBundle (fun q : Ambient Γ => TangentSpace P q) := ThinPartAmbientMetric.bundle Γ h ha
    let X := fluxTest Γ h ha z V hV hc hs
    let hx := chartField_inside Γ h z _ (densityFlux_compact V hc) ((densityFlux_support V).trans hs)
    ∀ᵐ p ∂(volume : Measure Plane),p ∈ (localChart Γ h z).target →
      fluxLoad Γ h ha A z X hx u p =
        @inner ℝ (TangentSpace P (projection Γ p)) _ (gradient A ha u (projection Γ p))
          (mfderiv P P (projection Γ) p (V p)) := by
  letI := chartedSpace Γ h
  letI := analytic_manifold Γ h ha
  letI : RiemannianBundle (fun q : Ambient Γ => TangentSpace P q) := ThinPartAmbientMetric.bundle Γ h ha
  let X := fluxTest Γ h ha z V hV hc hs
  let hx := chartField_inside Γ h z _ (densityFlux_compact V hc) ((densityFlux_support V).trans hs)
  filter_upwards [fluxLoad_ae Γ h ha A z X hx u,
    pull_ae Γ h ha z (pairing_ae Γ h ha A u X)] with p hL hG hp
  rw [hL]
  simp only [scalarFunction,indicator_of_mem hp,hG hp]
  have hq : projection Γ p ∈ (localChart Γ h z).source := by
    have he : (localChart Γ h z).symm p=projection Γ p := localChart_symm Γ h z p
    rw [← he]
    exact (localChart Γ h z).map_target hp
  have hpq : localChart Γ h z (projection Γ p)=p := by
    have he : (localChart Γ h z).symm p=projection Γ p := localChart_symm Γ h z p
    rw [← he]
    exact (localChart Γ h z).right_inv hp
  change Real.cosh p.1 * @inner ℝ (TangentSpace P (projection Γ p)) _
    (gradient A ha u (projection Γ p)) (chartField Γ h z (densityFlux V) (projection Γ p)) = _
  rw [chartField_source Γ h z _ _ hq,hpq]
  simp only [densityFlux,map_smul,inner_smul_right]
  field_simp [ne_of_gt (Real.cosh_pos p.1)]

/-- The selected Euclidean derivative has its literal cutoff product representative. -/
theorem localized_derivative_ae (z : ℍ) (a : Plane → ℝ) (hA : ContDiff ℝ 1 a)
    (hc : HasCompactSupport a) (hs : tsupport a ⊆ (localChart Γ h z).target)
    (v : Plane) (u : ScalarH1 A ha) :
    ∀ᵐ p ∂(volume : Measure Plane),
      localizedDerivative Γ h ha A z a hA hc hs v u p =
      fluxLoad Γ h ha A z (directionTest Γ h ha z a hA hc hs v)
        (directionTest_inside Γ h ha z a hA hc hs v) u p +
      fderiv ℝ a p v*scalar Γ h ha z (value A ha u) p := by
  filter_upwards [Lp.coeFn_add
    (fluxLoad Γ h ha A z (directionTest Γ h ha z a hA hc hs v)
      (directionTest_inside Γ h ha z a hA hc hs v) u)
    (euclideanMultiply (fun p => fderiv ℝ a p v) (cutoff_derivative_memLp a hA hc v).2
      (scalar Γ h ha z (value A ha u))),
    euclideanMultiply_ae (fun p => fderiv ℝ a p v) (cutoff_derivative_memLp a hA hc v).2
      (scalar Γ h ha z (value A ha u))] with p hp he
  change _ = _
  rw [localizedDerivative,hp,Pi.add_apply,he]


/-- Actual localized weak derivatives reconstruct every coordinate flux on a plateau.
The cutoff derivative vanishes on the compact TEST support, not by a global core claim. -/
theorem localized_flux_ae (z : ℍ) (a : Plane → ℝ) (hA : ContDiff ℝ 1 a)
    (ca : HasCompactSupport a) (sa : tsupport a ⊆ (localChart Γ h z).target)
    (V : Plane → Plane) (hV : ContDiff ℝ 1 V) (cV : HasCompactSupport V)
    (sV : tsupport V ⊆ (localChart Γ h z).target)
    (hp : ∀ p ∈ tsupport V,a p=1 ∧ fderiv ℝ a p=0) (u : ScalarH1 A ha) :
    let X := fluxTest Γ h ha z V hV cV sV
    let hx := chartField_inside Γ h z _ (densityFlux_compact V cV) ((densityFlux_support V).trans sV)
    ∀ᵐ p ∂(volume : Measure Plane),
      localizedDerivative Γ h ha A z a hA ca sa (1,0) u p*(V p).1+
      localizedDerivative Γ h ha A z a hA ca sa (0,1) u p*(V p).2=
      fluxLoad Γ h ha A z X hx u p := by
  letI := chartedSpace Γ h
  letI := analytic_manifold Γ h ha
  letI : RiemannianBundle (fun q : Ambient Γ => TangentSpace P q) := ThinPartAmbientMetric.bundle Γ h ha
  let X := fluxTest Γ h ha z V hV cV sV
  let hx := chartField_inside Γ h z _ (densityFlux_compact V cV) ((densityFlux_support V).trans sV)
  have h1 := coordinate_load_ae Γ h ha A z (fun p => a p • (1,0))
    (hA.smul contDiff_const) ca.smul_right ((direction_support a (1,0)).trans sa) u
  have h2 := coordinate_load_ae Γ h ha A z (fun p => a p • (0,1))
    (hA.smul contDiff_const) ca.smul_right ((direction_support a (0,1)).trans sa) u
  filter_upwards [localized_derivative_ae Γ h ha A z a hA ca sa (1,0) u,
    localized_derivative_ae Γ h ha A z a hA ca sa (0,1) u,
    coordinate_load_ae Γ h ha A z V hV cV sV u,h1,h2,
    fluxLoad_ae Γ h ha A z X hx u] with p hd1 hd2 h0 h1 h2 hL
  by_cases hK : p ∈ tsupport V
  · have ht := sV hK
    have hda (v : Plane) : fderiv ℝ a p v=0 := by rw [(hp p hK).2];rfl
    simp only [hd1,hd2,hda,zero_mul,add_zero]
    have hh1 : fluxLoad Γ h ha A z (directionTest Γ h ha z a hA ca sa (1,0))
        (directionTest_inside Γ h ha z a hA ca sa (1,0)) u p=
        @inner ℝ (TangentSpace P (projection Γ p)) _ (gradient A ha u (projection Γ p))
          (mfderiv P P (projection Γ) p (a p • (1,0))) := h1 ht
    have hh2 : fluxLoad Γ h ha A z (directionTest Γ h ha z a hA ca sa (0,1))
        (directionTest_inside Γ h ha z a hA ca sa (0,1)) u p=
        @inner ℝ (TangentSpace P (projection Γ p)) _ (gradient A ha u (projection Γ p))
          (mfderiv P P (projection Γ) p (a p • (0,1))) := h2 ht
    rw [hh1,hh2,h0 ht]
    simp only [(hp p hK).1,one_smul]
    have hcoord : V p=(V p).1 • (1,0)+(V p).2 • (0,1) := by
      ext <;> simp
    have he := congrArg (fun v : Plane => @inner ℝ (TangentSpace P (projection Γ p)) _
      (gradient A ha u (projection Γ p)) (mfderiv P P (projection Γ) p v)) hcoord
    simp only [map_add,map_smul,inner_add_right,inner_smul_right] at he
    simpa only [mul_comm] using he.symm
  · have hz : V p=0 := image_eq_zero_of_notMem_tsupport hK
    simp only [hz,Prod.fst_zero,Prod.snd_zero,mul_zero,zero_add]
    by_cases ht : p ∈ (localChart Γ h z).target
    · rw [h0 ht,hz,map_zero,inner_zero_right]
    · rw [hL]
      simp only [scalarFunction,indicator_of_notMem ht,mul_zero]


/-- The negative weak identity for every genuine coordinate flux. Both native
integrability clauses are derived; negative H1 membership is not an input. -/
theorem negative_flux_weak (u : ScalarH1 A ha) (f : Ambient Γ → ℝ) (hf : Measurable f)
    (hfu : f=ᵐ[ν] value A ha u) (n : ThinPartAmbientWeakGraph.Scalar Γ h)
    (hn : (n : Ambient Γ → ℝ)=ᵐ[ν] (fun q => min (f q) 0))
    (z : ℍ) (V : Plane → Plane) (hV : ContDiff ℝ 1 V) (cV : HasCompactSupport V)
    (sV : tsupport V ⊆ (localChart Γ h z).target) :
    letI := chartedSpace Γ h
    letI := analytic_manifold Γ h ha
    letI : RiemannianBundle (fun q : Ambient Γ => TangentSpace P q) := ThinPartAmbientMetric.bundle Γ h ha
    let X := fluxTest Γ h ha z V hV cV sV
    Integrable (fun q => n q*divergence Γ h X.field q) ν ∧
    Integrable (fun q => @inner ℝ (TangentSpace P q) _
      (if f q<0 then gradient A ha u q else 0) (X.field q)) ν ∧
    (∫ q,n q*divergence Γ h X.field q ∂ν)=
      -(∫ q,@inner ℝ (TangentSpace P q) _
        (if f q<0 then gradient A ha u q else 0) (X.field q) ∂ν) := by
  classical
  letI := chartedSpace Γ h
  letI := analytic_manifold Γ h ha
  letI : RiemannianBundle (fun q : Ambient Γ => TangentSpace P q) := ThinPartAmbientMetric.bundle Γ h ha
  let X := fluxTest Γ h ha z V hV cV sV
  let hx := chartField_inside Γ h z _ (densityFlux_compact V cV) ((densityFlux_support V).trans sV)
  have hset : MeasurableSet {q | f q<0} := measurableSet_lt hf measurable_const
  have hi : Integrable (fun q => if f q<0 then pairing Γ h ha A u X q else 0) ν := by
    convert (pairing_integrable Γ h ha A u X).indicator hset using 1
    funext q
    simp only [Set.indicator_apply,Set.mem_setOf_eq]
  have hePair : (fun q => if f q<0 then pairing Γ h ha A u X q else 0)=ᵐ[ν]
      (fun q => @inner ℝ (TangentSpace P q) _
        (if f q<0 then gradient A ha u q else 0) (X.field q)) := by
    filter_upwards [pairing_ae Γ h ha A u X] with q hq
    by_cases hq' : f q<0
    · simp only [if_pos hq',hq]
    · simp only [if_neg hq',inner_zero_left]
  refine ⟨(Lp.memLp n).integrable_mul (ThinPartAmbientWeakTests.divergence_memLp Γ h ha X),hi.congr hePair,?_⟩
  obtain ⟨a,hA,ca,sa,hp⟩ := LocalMaximalityEuclideanNegativeVector.exists_plateau
    (tsupport V) (localChart Γ h z).target cV (localChart Γ h z).open_target sV
  let F := localizedValue Γ h ha A z a hA ca u
  let d1 := localizedDerivative Γ h ha A z a hA ca sa (1,0) u
  let d2 := localizedDerivative Γ h ha A z a hA ca sa (0,1) u
  have hw1 : ∀ ψ : Plane → ℝ,ContDiff ℝ 1 ψ → HasCompactSupport ψ →
      (∫ p,F p*fderiv ℝ ψ p (1,0))=-(∫ p,d1 p*ψ p) :=
    fun ψ hψ cψ => (localized_weak Γ h ha A z a hA ca sa (1,0) u ψ hψ cψ).2.2
  have hw2 : ∀ ψ : Plane → ℝ,ContDiff ℝ 1 ψ → HasCompactSupport ψ →
      (∫ p,F p*fderiv ℝ ψ p (0,1))=-(∫ p,d2 p*ψ p) :=
    fun ψ hψ cψ => (localized_weak Γ h ha A z a hA ca sa (0,1) u ψ hψ cψ).2.2
  have hw := LocalMaximalityEuclideanNegativeVector.negative_vector F d1 d2 hw1 hw2 V hV cV
  have hLeft : (∫ p,min (F p) 0*ThinPartWeightedDivergence.divergence V p)=
      ∫ p,n (projection Γ p)*ThinPartWeightedDivergence.divergence V p := by
    apply integral_congr_ae
    filter_upwards [localizedValue_ae Γ h ha A z a hA ca u,
      pull_ae Γ h ha z hfu,pull_ae Γ h ha z hn] with p hF hU hN
    by_cases hK : p ∈ tsupport V
    · have ht := sV hK
      change F p=a p*scalarFunction Γ h z (value A ha u) p at hF
      rw [hF,(hp p hK).1,scalarFunction,indicator_of_mem ht,one_mul,hN ht,hU ht]
    · have hz : ThinPartWeightedDivergence.divergence V p=0 := by
        by_contra hh
        exact hK (planar_divergence_support V hh)
      simp only [hz,mul_zero]
  have hRight : (∫ p,(if F p<0 then d1 p else 0)*(V p).1+
        (if F p<0 then d2 p else 0)*(V p).2)=
      ∫ p,if f (projection Γ p)<0 then fluxLoad Γ h ha A z X hx u p else 0 := by
    apply integral_congr_ae
    filter_upwards [localizedValue_ae Γ h ha A z a hA ca u,
      pull_ae Γ h ha z hfu,localized_flux_ae Γ h ha A z a hA ca sa V hV cV sV hp u] with p hF hU hL
    by_cases hK : p ∈ tsupport V
    · have ht := sV hK
      have hfe : F p=f (projection Γ p) := by
        change F p=a p*scalarFunction Γ h z (value A ha u) p at hF
        rw [hF,(hp p hK).1,scalarFunction,indicator_of_mem ht,one_mul,← hU ht]
      rw [hfe]
      by_cases hh : f (projection Γ p)<0
      · simp only [if_pos hh]
        exact hL
      · simp only [if_neg hh,zero_mul,zero_add]
    · have hz : V p=0 := image_eq_zero_of_notMem_tsupport hK
      have h0 : fluxLoad Γ h ha A z X hx u p=0 := by
        simpa only [hz,Prod.fst_zero,Prod.snd_zero,mul_zero,zero_add] using hL.symm
      simp only [hz,Prod.fst_zero,Prod.snd_zero,mul_zero,zero_add,h0,ite_self]
  calc
    _ = ∫ p,n (projection Γ p)*ThinPartWeightedDivergence.divergence V p :=
      (chart_flux_integral Γ h ha z n V hV cV sV).symm
    _ = ∫ p,min (F p) 0*ThinPartWeightedDivergence.divergence V p := hLeft.symm
    _ = -(∫ p,(if F p<0 then d1 p else 0)*(V p).1+
        (if F p<0 then d2 p else 0)*(V p).2) := hw.2.2
    _ = -(∫ p,if f (projection Γ p)<0 then fluxLoad Γ h ha A z X hx u p else 0) :=
      congrArg Neg.neg hRight
    _ = -(∫ q,(if f q<0 then pairing Γ h ha A u X q else 0) ∂ν) :=
      congrArg Neg.neg (indicator_flux_integral Γ h ha A f hf z X hx u)
    _ = _ := congrArg Neg.neg (integral_congr_ae hePair)


/-- Actual finite test partitions upgrade the negative chart-flux result to every
native compact C1 test, retaining both integrability terms. -/
theorem native_negative_weak (u : ScalarH1 A ha) (f : Ambient Γ → ℝ) (hf : Measurable f)
    (hfu : f=ᵐ[ν] value A ha u) (n : ThinPartAmbientWeakGraph.Scalar Γ h)
    (hn : (n : Ambient Γ → ℝ)=ᵐ[ν] (fun q => min (f q) 0)) :
    ThinPartSourceH1.NativeIdentity Γ h n
      (fun q => if f q<0 then gradient A ha u q else 0) := by
  apply LocalMaximalityNativeTestPatching.native_identity_of_chart Γ h n _
  intro z X hs
  obtain ⟨V,hV,hc,sV,he⟩ := exists_flux_presentation Γ h ha z X hs
  rw [← he]
  exact negative_flux_weak Γ h ha A u f hf hfu n hn z V hV hc sV

end Bolza.LocalMaximalityNegativeFlux

run_cmd do
  for n in [``Bolza.LocalMaximalityNegativeFlux.fluxLoad_add_ae, ``Bolza.LocalMaximalityNegativeFlux.indicator_flux_integral, ``Bolza.LocalMaximalityNegativeFlux.exists_flux_presentation, ``Bolza.LocalMaximalityNegativeFlux.coordinate_load_ae, ``Bolza.LocalMaximalityNegativeFlux.localized_derivative_ae, ``Bolza.LocalMaximalityNegativeFlux.localized_flux_ae, ``Bolza.LocalMaximalityNegativeFlux.negative_flux_weak, ``Bolza.LocalMaximalityNegativeFlux.native_negative_weak] do
    let i ← Lean.getConstInfo n
    if i.type.hasSorry then Lean.throwError m!"{n}: recovery in type"
    if let some e := i.value? then
      if e.hasSorry then Lean.throwError m!"{n}: recovery in body"
