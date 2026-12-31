/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThinPartStereographicVolume

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Bolza.ThinPartSheetBudgets
open Set Topology MeasureTheory Bundle
open scoped UpperHalfPlane ContDiff Manifold ENNReal Bundle
open ThinPartFermi ThinPartEmbeddedCollar ThinPartAmbientCharts ThinPartCoordinateChambers
local notation "P" => 𝓘(ℝ,Plane)
variable {M : Type*} [PseudoEMetricSpace M] [ChartedSpace Plane M] [IsManifold P ω M]
    [MeasurableSpace M] [BorelSpace M] [RiemannianBundle (fun y : M => TangentSpace P y)]

/-- The actual two-dimensional Gram density equals the conformal METRIC coefficient.
If the length factor is rho, the coefficient in this hypothesis must be rho squared. -/
theorem conformal_density (f : Plane → M) (p : Plane) (q : ℝ) (hq : 0≤q)
    (hg : ∀ u v : Plane,inner ℝ (mfderiv P P f p u) (mfderiv P P f p v)=q*(u.1*v.1+u.2*v.2)) :
    ThinPartSourceChartGram.density f p=q := by
  have he : ThinPartSourceChartGram.gram f p=!![q,0;0,q] := by
    ext i j
    simp only [ThinPartSourceChartGram.gram]
    rw [hg]
    fin_cases i <;> fin_cases j <;> simp [ThinPartFermiMetricVolume.coordinateVector]
  rw [ThinPartSourceChartGram.density,he,Matrix.det_fin_two]
  simpa [pow_two] using Real.sqrt_sq hq

theorem length_factor_density (f : Plane → M) (p : Plane) (rho : ℝ)
    (hg : ∀ u v : Plane,inner ℝ (mfderiv P P f p u) (mfderiv P P f p v)=rho^2*(u.1*v.1+u.2*v.2)) :
    ThinPartSourceChartGram.density f p=rho^2 :=
  conformal_density f p (rho^2) (sq_nonneg _) hg

variable (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ) (pr : ℍ → M) (e : Ambient Γ ≃ₜ M)
    (ep : ∀ z,e (ambientProjection Γ z)=pr z) (sm : IsLocalDiffeomorph 𝓘(ℝ,ℂ) P ω pr)
    (hg : ∀ (z : ℍ) (u v : TangentSpace 𝓘(ℝ,ℂ) z),
      inner ℝ (mfderiv 𝓘(ℝ,ℂ) P pr z u) (mfderiv 𝓘(ℝ,ℂ) P pr z v)=
        upperMetric z (ThinPartFermiCovering.realTangent z u) (ThinPartFermiCovering.realTangent z v))
local notation "μ" => ThinPartSourceVolume.metricVolume Γ h e
include h ep sm hg

/-- Bochner integration through a genuine original chart uses the derived supported
Gram chart measure; no supplied local volume identity occurs. -/
theorem chart_integral (c : OpenPartialHomeomorph M Plane)
    (hc : c∈IsManifold.maximalAtlas P ω M) (F : M → ℝ) (hF : AEStronglyMeasurable F μ) :
    (∫ y in c.source,F y ∂μ)=
      ∫ p in c.target,F (c.symm p) ∂ThinPartSourceAtlasVolume.coordinateVolume c := by
  have he := ThinPartSourceAtlasVolume.chartMeasure_eq_restrict Γ h pr e ep sm hg c hc
  have hm : AEStronglyMeasurable F (ThinPartSourceAtlasVolume.chartMeasure c) := by
    rw [he]
    exact hF.mono_measure Measure.restrict_le_self
  change (∫ y,F y ∂(μ).restrict c.source)=_
  rw [← he]
  exact integral_map
    (ThinPartSourceAtlasVolume.inverse_aemeasurable Γ h pr e ep sm hg c c.target
      c.open_target.measurableSet (subset_refl _)) hm

/-- Literal real Gram density, including its actual target-supported measurability. -/
theorem coordinate_integral (c : OpenPartialHomeomorph M Plane)
    (hc : c∈IsManifold.maximalAtlas P ω M) (f : Plane → ℝ) :
    (∫ p in c.target,f p ∂ThinPartSourceAtlasVolume.coordinateVolume c)=
      ∫ p in c.target,ThinPartSourceChartGram.density c.symm p*f p := by
  rw [ThinPartSourceAtlasVolume.coordinateVolume]
  have hw : AEMeasurable (fun p => ENNReal.ofReal (ThinPartSourceChartGram.density c.symm p))
      ((volume : Measure Plane).restrict c.target) :=
    (ENNReal.continuous_ofReal.comp_continuousOn
      (ThinPartSourceChartGram.density_continuousOn Γ h pr e ep sm hg c hc)).aemeasurable
      c.open_target.measurableSet
  have H := setIntegral_withDensity_eq_setIntegral_toReal_smul₀ hw
    (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top)) f c.open_target.measurableSet
  refine H.trans ?_
  apply setIntegral_congr_fun c.open_target.measurableSet
  intro p hp
  dsimp only
  have hden : 0≤ThinPartSourceChartGram.density c.symm p := Real.sqrt_nonneg _
  rw [ENNReal.toReal_ofReal hden]
  rfl

/-- Actual original metric pairings and literal descended function values give a
weighted planar integral; neither a density nor an integral-correctness law is assumed. -/
theorem conformal_chart_integral (c : OpenPartialHomeomorph M Plane)
    (hc : c∈IsManifold.maximalAtlas P ω M) (q f : Plane → ℝ)
    (hq : ∀ p∈c.target,0≤q p)
    (hm : ∀ p∈c.target,∀ u v : Plane,
      inner ℝ (mfderiv P P c.symm p u) (mfderiv P P c.symm p v)=q p*(u.1*v.1+u.2*v.2))
    (F : M → ℝ) (hF : AEStronglyMeasurable F μ)
    (hf : ∀ p∈c.target,F (c.symm p)=f p) :
    (∫ y in c.source,F y ∂μ)=∫ p in c.target,q p*f p := by
  rw [chart_integral Γ h pr e ep sm hg c hc F hF,coordinate_integral Γ h pr e ep sm hg c hc]
  apply setIntegral_congr_fun c.open_target.measurableSet
  intro p hp
  dsimp only
  rw [conformal_density c.symm p (q p) (hq p hp) (hm p hp),hf p hp]

section Sheets
omit h ep sm hg
variable {ι : Type*} [Fintype ι]
    (C : ι → OpenPartialHomeomorph M Plane) (T : Set Plane)
    (ht : ∀ i,(C i).target=T) (pi : M → Plane)
    (hp : ∀ i y,y∈(C i).source → pi y=C i y)
    (hcov : ∀ y,pi y∈T → ∃ i,y∈(C i).source)

include ht hp hcov

/-- The actual covering region is the union of its genuine sheet-chart sources. -/
theorem sheet_sources : pi ⁻¹' T=⋃ i,(C i).source := by
  ext y
  constructor
  · intro hy
    obtain ⟨i,hi⟩ := hcov y hy
    exact mem_iUnion.mpr ⟨i,hi⟩
  · intro hy
    obtain ⟨i,hi⟩ := mem_iUnion.mp hy
    rw [mem_preimage,hp i y hi,← ht i]
    exact (C i).map_source hi

/-- Distinct sheet sources and actual inverse-chart equations count the genuine
fiber, not an assumed geometric degree. -/
theorem fiber_bijective (hd : Pairwise (fun i j => Disjoint (C i).source (C j).source))
    (p : Plane) (hpt : p∈T) :
    Function.Bijective (fun i : ι => (⟨(C i).symm p,by
      have hi : p∈(C i).target := by rwa [ht i]
      rw [hp i _ ((C i).map_target hi),(C i).right_inv hi]⟩ : {y : M // pi y=p})) := by
  constructor
  · intro i j hij
    by_contra hne
    have hi : p∈(C i).target := by rwa [ht i]
    have hj : p∈(C j).target := by rwa [ht j]
    have he : (C i).symm p=(C j).symm p := congrArg Subtype.val hij
    exact Set.disjoint_left.mp (hd hne) ((C i).map_target hi) (he ▸ (C j).map_target hj)
  · intro y
    obtain ⟨i,hi⟩ := hcov y.val (by rw [y.property]; exact hpt)
    refine ⟨i,Subtype.ext ?_⟩
    have he : C i y.val=p := (hp i y.val hi).symm.trans y.property
    change (C i).symm p=y.val
    exact (congrArg (C i).symm he).symm.trans ((C i).left_inv hi)

theorem fiber_card (hd : Pairwise (fun i j => Disjoint (C i).source (C j).source))
    (p : Plane) (hpt : p∈T) : Nat.card {y : M // pi y=p}=Fintype.card ι := by
  have hb := fiber_bijective C T ht pi hp hcov hd p hpt
  simpa using (Nat.card_congr (Equiv.ofBijective _ hb)).symm

include h ep sm hg in
/-- The actual degree is the number of disjoint genuine sheets. Their identical
metric pairings derive a common Gram weight and hence the exact integral factor. -/
theorem finite_sheet_integral (hC : ∀ i,C i∈IsManifold.maximalAtlas P ω M)
    (hd : Pairwise (fun i j => Disjoint (C i).source (C j).source))
    (q f : Plane → ℝ) (hq : ∀ p∈T,0≤q p)
    (hm : ∀ i p,p∈T → ∀ u v : Plane,
      inner ℝ (mfderiv P P (C i).symm p u) (mfderiv P P (C i).symm p v)=q p*(u.1*v.1+u.2*v.2))
    (F : M → ℝ) (hF : Integrable F μ)
    (hf : ∀ i p,p∈T → F ((C i).symm p)=f p) :
    (∫ y in pi ⁻¹' T,F y ∂μ)=(Fintype.card ι : ℝ)*(∫ p in T,q p*f p) := by
  rw [sheet_sources C T ht pi hp hcov]
  have he := integral_iUnion_ae (fun i => (C i).open_source.measurableSet.nullMeasurableSet)
    (fun i j hij => (hd hij).aedisjoint) hF.integrableOn
  rw [he,tsum_fintype]
  have hi (i : ι) : (∫ y in (C i).source,F y ∂μ)=∫ p in T,q p*f p := by
    have H := conformal_chart_integral Γ h pr e ep sm hg (C i) (hC i) q f
      (fun p hp => hq p (by rwa [ht i] at hp))
      (fun p hp => hm i p (by rwa [ht i] at hp)) F hF.aestronglyMeasurable
      (fun p hp => hf i p (by rwa [ht i] at hp))
    rwa [ht i] at H
  simp_rw [hi]
  simp
include h ep sm hg in
/-- Genuine metric sheet symmetries and even trial functions derive all three
descended density laws. The integral degree factor is then proved from actual charts. -/
theorem metric_sheet_budgets [CompactSpace M]
    [IsContMDiffRiemannianBundle P 1 Plane (fun y : M => TangentSpace P y)]
    (hC : ∀ i,C i∈IsManifold.maximalAtlas P ω M)
    (hd : Pairwise (fun i j => Disjoint (C i).source (C j).source))
    (q : Plane → ℝ) (hq : ∀ p∈T,0≤q p)
    (hm : ∀ i p,p∈T → ∀ u v : Plane,
      inner ℝ (mfderiv P P (C i).symm p u) (mfderiv P P (C i).symm p v)=q p*(u.1*v.1+u.2*v.2))
    (j0 : ι) (D : ι → Diffeomorph P P M M ω)
    (hD : ∀ i y (u v : TangentSpace P y),inner ℝ (mfderiv P P (D i) y u) (mfderiv P P (D i) y v)=inner ℝ u v)
    (hmove : ∀ i p,p∈T → D i ((C j0).symm p)=(C i).symm p)
    (phi : Fin 3 → M → ℝ) (hs : ∀ k,ContMDiff P 𝓘(ℝ,ℝ) ∞ (phi k))
    (he : ∀ i k y,phi k (D i y)=phi k y) (sigma : ℝ) :
    (∫ y in pi ⁻¹' T,ThinPartChamberBudgets.massDensity phi y ∂μ)=
      (Fintype.card ι : ℝ)*(∫ p in T,q p*ThinPartChamberBudgets.massDensity phi ((C j0).symm p)) ∧
    (∫ y in pi ⁻¹' T,ThinPartChamberBudgets.energyDensity Γ h e phi y ∂μ)=
      (Fintype.card ι : ℝ)*(∫ p in T,q p*ThinPartChamberBudgets.energyDensity Γ h e phi ((C j0).symm p)) ∧
    (∫ y in pi ⁻¹' T,ThinPartChamberBudgets.residualDensity Γ h e phi sigma y ∂μ)=
      (Fintype.card ι : ℝ)*(∫ p in T,q p*ThinPartChamberBudgets.residualDensity Γ h e phi sigma ((C j0).symm p)) := by
  have hi := ThinPartChamberBudgets.density_integrals Γ h pr e ep sm hg phi hs sigma
  have law (i : ι) (k : Fin 3) (y : M) : phi k (D i y)=1*phi ((Equiv.refl (Fin 3)) k) y := by
    simpa using he i k y
  refine ⟨?_,?_,?_⟩
  · apply finite_sheet_integral Γ h pr e ep sm hg C T ht pi hp hcov hC hd q _ hq hm _ hi.1.1
    intro i p hpt
    rw [← hmove i p hpt]
    exact ThinPartChamberBudgets.mass_invariant (D i) phi (Equiv.refl _) (fun _ => 1)
      (by intro k; norm_num) (law i) _
  · apply finite_sheet_integral Γ h pr e ep sm hg C T ht pi hp hcov hC hd q _ hq hm _ hi.2.1.1
    intro i p hpt
    rw [← hmove i p hpt]
    exact ThinPartChamberBudgets.energy_invariant Γ h pr e ep sm hg (D i) (hD i) phi hs
      (Equiv.refl _) (fun _ => 1) (by intro k; norm_num) (law i) _
  · apply finite_sheet_integral Γ h pr e ep sm hg C T ht pi hp hcov hC hd q _ hq hm _ hi.2.2.1
    intro i p hpt
    rw [← hmove i p hpt]
    exact ThinPartChamberBudgets.residual_invariant Γ h pr e ep sm hg (D i) (hD i) phi hs
      (Equiv.refl _) (fun _ => 1) (by intro k; norm_num) (law i) sigma _

end Sheets

section WholeSource
variable [T1Space M] [CompactSpace M]
    [IsContMDiffRiemannianBundle P 1 Plane (fun y : M => TangentSpace P y)]
    {K : Type*} [Countable K]
    (G : K → OpenPartialHomeomorph M Plane) (hG : ∀ k,G k∈IsManifold.maximalAtlas P ω M)
    (E : Set M) (hE : E.Countable) (hcover : ∀ y,y∈E ∨ ∃ k,y∈(G k).source)
    (J : M → V) (hJ : Measurable J)
    (hj : ∀ k p,p∈(G k).target → J ((G k).symm p)=
      ThinPartStereographicWalls.stereo (Complex.measurableEquivRealProd.symm p))
include G hG E hE hcover hJ hj

/-- Two actual disjoint sheets over the planar triangle and48 actual source chamber
images give96 times a single planar integral for each literal source budget.
This is not a factor48 surface/base measure identification. -/
theorem whole_two_sheet_budgets
    (B : Label → Diffeomorph P P M M ω)
    (hB : ∀ g y (u v : TangentSpace P y),inner ℝ (mfderiv P P (B g) y u) (mfderiv P P (B g) y v)=inner ℝ u v)
    (hcoord : ∀ g y,J (B g y)=motion g (J y))
    (C : Fin 2 → OpenPartialHomeomorph M Plane) (hC : ∀ i,C i∈IsManifold.maximalAtlas P ω M)
    (T : Set Plane) (ht : ∀ i,(C i).target=T) (pi : M → Plane)
    (hp : ∀ i y,y∈(C i).source → pi y=C i y)
    (hcov : ∀ y,pi y∈T → ∃ i,y∈(C i).source)
    (hd : Pairwise (fun i j => Disjoint (C i).source (C j).source))
    (hchamber : pi ⁻¹' T=sourceChamber J)
    (q : Plane → ℝ) (hq : ∀ p∈T,0≤q p)
    (hm : ∀ i p,p∈T → ∀ u v : Plane,
      inner ℝ (mfderiv P P (C i).symm p u) (mfderiv P P (C i).symm p v)=q p*(u.1*v.1+u.2*v.2))
    (A : Fin 2 → Diffeomorph P P M M ω)
    (hA : ∀ i y (u v : TangentSpace P y),inner ℝ (mfderiv P P (A i) y u) (mfderiv P P (A i) y v)=inner ℝ u v)
    (hmove : ∀ i p,p∈T → A i ((C 0).symm p)=(C i).symm p)
    (phi : Fin 3 → M → ℝ) (hs : ∀ k,ContMDiff P 𝓘(ℝ,ℝ) ∞ (phi k))
    (hphi : ∀ g i y,phi i (B g y)=sign (g.2 i)*phi (g.1 i) y)
    (heven : ∀ i k y,phi k (A i y)=phi k y) (sigma : ℝ) :
    ThinPartSourceSmooth.trialMass Γ h e Finset.univ phi=
      96*(∫ p in T,q p*ThinPartChamberBudgets.massDensity phi ((C 0).symm p)) ∧
    ThinPartSourceSmooth.trialEnergy Γ h e Finset.univ phi=
      96*(∫ p in T,q p*ThinPartChamberBudgets.energyDensity Γ h e phi ((C 0).symm p)) ∧
    ThinPartSourceSmooth.trialResidual Γ h e Finset.univ phi sigma=
      96*(∫ p in T,q p*ThinPartChamberBudgets.residualDensity Γ h e phi sigma ((C 0).symm p)) := by
  have H := ThinPartStereographicVolume.source_budget_factors Γ h pr e ep sm hg
    G hG E hE hcover J hJ hj B hB hcoord phi hs hphi sigma
  have L := metric_sheet_budgets Γ h pr e ep sm hg C T ht pi hp hcov hC hd q hq hm
    0 A hA hmove phi hs heven sigma
  rw [hchamber] at L
  refine ⟨?_,?_,?_⟩
  · rw [H.1,L.1]
    norm_num
    <;> ring
  · rw [H.2.1,L.2.1]
    norm_num
    <;> ring
  · rw [H.2.2,L.2.2]
    norm_num
    <;> ring
end WholeSource

omit h ep sm hg in
/-- A genuine nonzero density instance for the installed hyperbolic Fermi metric. -/
theorem fermi_density_model :
    letI : RiemannianBundle (fun y : Plane => TangentSpace P y) := ThinPartFermiCurvature.bundle
    ThinPartSourceChartGram.density (id : Plane → Plane) (0,0)=1 := by
  letI : RiemannianBundle (fun y : Plane => TangentSpace P y) := ThinPartFermiCurvature.bundle
  apply conformal_density id (0,0) 1 zero_le_one
  intro u v
  rw [mfderiv_id]
  simp [ThinPartFermiCurvature.installed_inner,ThinPartFermiCurvature.metric,ThinPartCollarCylinder.metric]

omit h ep sm hg in
/-- A genuine nonidentity differential distinguishes metric coefficient4 from
length factor2 in the actual installed hyperbolic metric at its Fermi origin. -/
theorem stretch_density_model :
    letI : RiemannianBundle (fun y : Plane => TangentSpace P y) := ThinPartFermiCurvature.bundle
    ThinPartSourceChartGram.density (fun p : Plane => (2 : ℝ) • p) (0,0)=4 := by
  letI : RiemannianBundle (fun y : Plane => TangentSpace P y) := ThinPartFermiCurvature.bundle
  let L : Plane →L[ℝ] Plane := (2 : ℝ) • ContinuousLinearMap.id ℝ Plane
  change ThinPartSourceChartGram.density L (0,0)=4
  apply conformal_density L (0,0) 4 (by norm_num)
  intro u v
  have hd : mfderiv P P L (0,0)=L := by
    rw [mfderiv_eq_fderiv]
    exact L.hasFDerivAt.fderiv
  rw [hd,ThinPartFermiCurvature.installed_inner]
  change ThinPartFermiCurvature.metric ((2 : ℝ) • ((0,0) : Plane)) ((2 : ℝ) • u) ((2 : ℝ) • v)=_
  simp [ThinPartFermiCurvature.metric,ThinPartCollarCylinder.metric,smul_eq_mul]
  <;> ring

end Bolza.ThinPartSheetBudgets
