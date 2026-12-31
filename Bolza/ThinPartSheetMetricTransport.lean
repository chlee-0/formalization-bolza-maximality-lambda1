/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThinPartNormalizedChamber

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Bolza.ThinPartSheetMetricTransport
open Set Topology Filter MeasureTheory Bundle
open scoped ContDiff Manifold UpperHalfPlane ENNReal Bundle
open ThinPartFermi ThinPartEmbeddedCollar ThinPartAmbientCharts
local notation "P" => 𝓘(ℝ,Plane)
local notation "CR" => 𝓘(ℝ,ℂ)
local notation "IR" => 𝓘(ℝ,ℝ)
open ThinPartUniformizingCoefficient

variable {M : Type*} [PseudoEMetricSpace M] [ChartedSpace Plane M] [IsManifold P ω M]
    [MeasurableSpace M] [BorelSpace M] [RiemannianBundle (fun y : M => TangentSpace P y)]

/-- Actual inverse-chart point equations and the original metric law transport
the entire inverse-chart pairing, without a metric law supplied for the second chart. -/
theorem inverse_pairing (c d : OpenPartialHomeomorph M Plane)
    (hc : c∈IsManifold.maximalAtlas P ω M) (ht : c.target=d.target)
    (A : Diffeomorph P P M M ω)
    (hA : ∀ y (u v : TangentSpace P y),
      inner ℝ (mfderiv P P A y u) (mfderiv P P A y v)=inner ℝ u v)
    (he : ∀ p∈d.target,A (c.symm p)=d.symm p) (p : Plane) (hp : p∈d.target) (u v : Plane) :
    inner ℝ (mfderiv P P d.symm p u) (mfderiv P P d.symm p v)=
      inner ℝ (mfderiv P P c.symm p u) (mfderiv P P c.symm p v) := by
  have hpc : p∈c.target := by rwa [ht]
  have hdiff := (contMDiffAt_symm_of_mem_maximalAtlas hc hpc).mdifferentiableAt (by simp)
  have hgerm : A ∘ c.symm =ᶠ[𝓝 p] d.symm := by
    filter_upwards [d.open_target.mem_nhds hp] with z hz
    exact he z hz
  have hd (w : Plane) :
      mfderiv P P A (c.symm p) (mfderiv P P c.symm p w)=mfderiv P P d.symm p w := by
    have hcomp := mfderiv_comp_apply_of_eq p (A.contMDiff.mdifferentiable (by simp) _) hdiff rfl w
    have H := congrArg (fun L => L w) (hgerm.mfderiv_eq (I := P) (I' := P))
    rw [hcomp] at H
    simpa [tangentSpaceCast] using H
  have hm := hA (c.symm p) (mfderiv P P c.symm p u) (mfderiv P P c.symm p v)
  rw [hd u,hd v,he p hp] at hm
  exact hm

variable (pr : ℍ → M) (sm : IsLocalDiffeomorph CR P ω pr)
    (hg : ∀ (z : ℍ) (u v : TangentSpace CR z),
      inner ℝ (mfderiv CR P pr z u) (mfderiv CR P pr z v)=
        upperMetric z (ThinPartFermiCovering.realTangent z u) (ThinPartFermiCovering.realTangent z v))
    (c : OpenPartialHomeomorph M Plane) (hc : c∈IsManifold.maximalAtlas P ω M) (H : ℂ → ℍ)
    (hd : ∀ p∈c.target,DifferentiableAt ℂ (ambient H) (Complex.equivRealProdCLM.symm p))
    (hl : ∀ p∈c.target,pr (planeLift H p)=c.symm p)
include sm hg hd hl hc

/-- A single actual commuting branch determines the coefficient on every sheet
related to its reference chart by a genuine original metric symmetry. -/
theorem transported_metric (d : OpenPartialHomeomorph M Plane) (ht : c.target=d.target)
    (A : Diffeomorph P P M M ω)
    (hA : ∀ y (u v : TangentSpace P y),
      inner ℝ (mfderiv P P A y u) (mfderiv P P A y v)=inner ℝ u v)
    (he : ∀ p∈d.target,A (c.symm p)=d.symm p) (p : Plane) (hp : p∈d.target) (u v : Plane) :
    inner ℝ (mfderiv P P d.symm p u) (mfderiv P P d.symm p v)=
      coefficient H p*(u.1*v.1+u.2*v.2) := by
  rw [inverse_pairing c d hc ht A hA he p hp u v]
  exact source_metric pr sm c H hd hl hg p (by rwa [ht]) u v

theorem transported_density (d : OpenPartialHomeomorph M Plane) (ht : c.target=d.target)
    (A : Diffeomorph P P M M ω)
    (hA : ∀ y (u v : TangentSpace P y),
      inner ℝ (mfderiv P P A y u) (mfderiv P P A y v)=inner ℝ u v)
    (he : ∀ p∈d.target,A (c.symm p)=d.symm p) (p : Plane) (hp : p∈d.target) :
    ThinPartSourceChartGram.density d.symm p=coefficient H p :=
  ThinPartSheetBudgets.conformal_density d.symm p (coefficient H p) (coefficient_nonneg H p)
    (transported_metric pr sm hg c hc H hd hl d ht A hA he p hp)

/-- If a second actual branch is also supplied, its literal derivative/height
coefficient agrees with the first across the actual source sheet symmetry. -/
theorem transported_coefficient (d : OpenPartialHomeomorph M Plane) (ht : c.target=d.target)
    (A : Diffeomorph P P M M ω)
    (hA : ∀ y (u v : TangentSpace P y),
      inner ℝ (mfderiv P P A y u) (mfderiv P P A y v)=inner ℝ u v)
    (he : ∀ p∈d.target,A (c.symm p)=d.symm p) (K : ℂ → ℍ)
    (hk : ∀ p∈d.target,DifferentiableAt ℂ (ambient K) (Complex.equivRealProdCLM.symm p))
    (hkl : ∀ p∈d.target,pr (planeLift K p)=d.symm p) (p : Plane) (hp : p∈d.target) :
    coefficient H p=coefficient K p := by
  have h1 := transported_metric pr sm hg c hc H hd hl d ht A hA he p hp (1,0) (1,0)
  have h2 := source_metric pr sm d K hk hkl hg p hp (1,0) (1,0)
  simpa using h1.symm.trans h2

omit hd hl hc
section Budgets
variable [CompactSpace M]
    (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ) (e : Ambient Γ ≃ₜ M)
    (ep : ∀ z,e (ambientProjection Γ z)=pr z)
local notation "μ" => ThinPartSourceVolume.metricVolume Γ h e

/-- All three coordinate budgets over genuine finite sheets need an actual
commuting branch only on the reference sheet. Its coefficient on all other sheets,
metric regularity, volume, integrability and the exact degree factor are derived. -/
theorem branch_sheet_budgets :
    letI := ThinPartSourceMetricRegularity.source_analytic_bundle pr sm hg
      (ThinPartCurvatureIntegral.source_surjective Γ pr e ep)
    letI : IsContMDiffRiemannianBundle P 1 Plane (fun y : M => TangentSpace P y) :=
      IsContMDiffRiemannianBundle.of_le (show (1 : ℕ∞ω) ≤ ω by simp)
    ∀ {κ ι : Type*} [Fintype κ] [Fintype ι] (C : κ → OpenPartialHomeomorph M Plane)
      (hC : ∀ j,C j∈IsManifold.maximalAtlas P ω M) (T : Set Plane)
      (ht : ∀ j,(C j).target=T) (pi : M → Plane)
      (hp : ∀ j y,y∈(C j).source → pi y=C j y)
      (hcov : ∀ y,pi y∈T → ∃ j,y∈(C j).source)
      (hsheets : Pairwise (fun i j => Disjoint (C i).source (C j).source)) (j0 : κ)
      (A : κ → Diffeomorph P P M M ω)
      (hA : ∀ j y (u v : TangentSpace P y),
        inner ℝ (mfderiv P P (A j) y u) (mfderiv P P (A j) y v)=inner ℝ u v)
      (he : ∀ j p,p∈T → A j ((C j0).symm p)=(C j).symm p) (H : ℂ → ℍ),
      (∀ p∈(C j0).target,DifferentiableAt ℂ (ambient H) (Complex.equivRealProdCLM.symm p)) →
      (∀ p∈(C j0).target,pr (planeLift H p)=(C j0).symm p) →
      ∀ (g : ι → M → ℝ),(∀ i,ContMDiff P IR ∞ (g i)) →
      (∀ j i y,g i (A j y)=g i y) → ∀ sigma : ℝ,
      (∫ y in pi ⁻¹' T,ThinPartChamberBudgets.massDensity g y ∂μ)=
        (Fintype.card κ : ℝ)*(∑ i,∫ p in T,coefficient H p*(g i ((C j0).symm p))^2) ∧
      (∫ y in pi ⁻¹' T,ThinPartChamberBudgets.energyDensity Γ h e g y ∂μ)=
        (Fintype.card κ : ℝ)*(∑ i,∫ p in T,
          (fderiv ℝ (g i ∘ (C j0).symm) p (1,0))^2+(fderiv ℝ (g i ∘ (C j0).symm) p (0,1))^2) ∧
      (∫ y in pi ⁻¹' T,ThinPartChamberBudgets.residualDensity Γ h e g sigma y ∂μ)=
        (Fintype.card κ : ℝ)*(∑ i,∫ p in T,coefficient H p*
          (ThinPartConformalLaplacian.flatLaplacian (g i ∘ (C j0).symm) p/coefficient H p-
            sigma*g i ((C j0).symm p))^2) := by
  letI := ThinPartSourceMetricRegularity.source_analytic_bundle pr sm hg
    (ThinPartCurvatureIntegral.source_surjective Γ pr e ep)
  letI : IsContMDiffRiemannianBundle P 1 Plane (fun y : M => TangentSpace P y) :=
    IsContMDiffRiemannianBundle.of_le (show (1 : ℕ∞ω) ≤ ω by simp)
  intro κ ι _ _ C hC T ht pi hp hcov hsheets j0 A hA he H hH hHproj g hs heven sigma
  have hm0 := source_metric pr sm (C j0) H hH hHproj hg
  have hm (j : κ) (p : Plane) (hpt : p∈T) (u v : Plane) :=
    transported_metric pr sm hg (C j0) (hC j0) H hH hHproj (C j)
      ((ht j0).trans (ht j).symm) (A j) (hA j)
      (fun p hp => he j p (by rwa [ht j] at hp)) p (by rwa [ht j]) u v
  have hi := ThinPartChamberBudgets.density_integrals Γ h pr e ep sm hg g hs sigma
  have ref (F : M → ℝ) (hF : Integrable F μ) :
      (∫ y in (C j0).source,F y ∂μ)=∫ p in T,coefficient H p*F ((C j0).symm p) := by
    have Href := ThinPartSheetBudgets.conformal_chart_integral Γ h pr e ep sm hg (C j0) (hC j0)
      (coefficient H) (fun p => F ((C j0).symm p))
      (fun p _ => coefficient_nonneg H p) hm0 F hF.aestronglyMeasurable (fun p _ => rfl)
    rwa [ht j0] at Href
  have factor (F : M → ℝ) (hF : Integrable F μ) (hFinv : ∀ j y,F (A j y)=F y) :
      (∫ y in pi ⁻¹' T,F y ∂μ)=
        (Fintype.card κ : ℝ)*(∫ y in (C j0).source,F y ∂μ) := by
    rw [ref F hF]
    apply ThinPartSheetBudgets.finite_sheet_integral Γ h pr e ep sm hg C T ht pi hp hcov hC hsheets
      (coefficient H) _ (fun p _ => coefficient_nonneg H p) hm F hF
    intro j p hpt
    rw [←he j p hpt]
    exact hFinv j _
  have law (j : κ) (i : ι) (y : M) :
      g i (A j y)=1*g ((Equiv.refl ι) i) y := by simpa using heven j i y
  have b := source_budget_integrals Γ h pr e ep sm hg (C j0) (hC j0) H hH hHproj g hs sigma
  rw [ht j0] at b
  refine ⟨?_,?_,?_⟩
  · rw [factor _ hi.1.1 (fun j y => ThinPartChamberBudgets.mass_invariant (A j) g
      (Equiv.refl _) (fun _ => 1) (by intro i; norm_num) (law j) y),b.1]
  · rw [factor _ hi.2.1.1 (fun j y => ThinPartChamberBudgets.energy_invariant Γ h pr e ep sm hg
      (A j) (hA j) g hs (Equiv.refl _) (fun _ => 1) (by intro i; norm_num) (law j) y),b.2.1]
  · rw [factor _ hi.2.2.1 (fun j y => ThinPartChamberBudgets.residual_invariant Γ h pr e ep sm hg
      (A j) (hA j) g hs (Equiv.refl _) (fun _ => 1) (by intro i; norm_num) (law j) sigma y),b.2.2]
end Budgets

omit sm hg in
/-- A genuine nonidentity native motion supplies an actual inverse-chart pairing
transport example in the installed hyperbolic Fermi metric. -/
theorem nonidentity_chart_model :
    letI : RiemannianBundle (fun y : Plane => TangentSpace P y) := ThinPartFermiCurvature.bundle
    ∃ (A : Diffeomorph P P Plane Plane ω) (d : OpenPartialHomeomorph Plane Plane),
      (∃ p,A p≠p) ∧ d.target=Set.univ ∧ (∀ p,d.symm p=A p) ∧
        ∀ p (u v : TangentSpace P p),
          @inner ℝ (TangentSpace P (d.symm p)) _
            (mfderiv P P d.symm p u) (mfderiv P P d.symm p v)=
              @inner ℝ (TangentSpace P p) _ u v := by
  letI : RiemannianBundle (fun y : Plane => TangentSpace P y) := ThinPartFermiCurvature.bundle
  obtain ⟨a,hlen,hne,ha⟩ := ThinPartSourceLiftSymmetry.nonidentity_fermi_model
  let A := ThinPartSourceLiftSymmetry.diffeomorph (inverse 1)
    ThinPartSourceLiftSymmetry.fermiDiffeomorph.symm.isLocalDiffeomorph
    (homeomorph 1 one_ne_zero).symm.surjective (ThinPartSourceLiftSymmetry.fermiMap a) a
    (ThinPartSourceLiftSymmetry.fermi_lift a)
  let d := A.symm.toHomeomorph.toOpenPartialHomeomorph
  let c := (Homeomorph.refl Plane).toOpenPartialHomeomorph
  have hc0 : c∈IsManifold.maximalAtlas P ω Plane := by
    rw [IsManifold.mem_maximalAtlas_iff_contMDiffOn]
    exact ⟨contMDiff_id.contMDiffOn,contMDiff_id.contMDiffOn⟩
  refine ⟨A,d,⟨inverse 1 UpperHalfPlane.I,hne⟩,rfl,(fun _ => rfl),?_⟩
  intro p u v
  have H := inverse_pairing c d hc0 rfl A (ThinPartSourceLiftSymmetry.fermi_metric a)
    (fun _ _ => rfl) p (Set.mem_univ p) u v
  change @inner ℝ (TangentSpace P (d.symm p)) _
    (mfderiv P P d.symm p u) (mfderiv P P d.symm p v)=
      @inner ℝ (TangentSpace P p) _
        (mfderiv P P (id : Plane → Plane) p u) (mfderiv P P (id : Plane → Plane) p v) at H
  rw [mfderiv_id] at H
  change @inner ℝ (TangentSpace P (d.symm p)) _
    (mfderiv P P d.symm p u) (mfderiv P P d.symm p v)=
      @inner ℝ (TangentSpace P p) _ u v at H
  exact H

end Bolza.ThinPartSheetMetricTransport
