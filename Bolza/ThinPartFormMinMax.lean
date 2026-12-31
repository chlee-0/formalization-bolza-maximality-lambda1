/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThinPartFullFormGap

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Bolza.ThinPartFormMinMax
open Set Topology MeasureTheory
open scoped InnerProductSpace UpperHalfPlane ENNReal

/-- Every actual finite-dimensional operator-domain plane has a finite uniform
Rayleigh upper bound; continuity follows from its actual finite dimension. -/
theorem finite_domain_level {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (T : H →ₗ.[ℝ] H) (Z W : Submodule ℝ H) [FiniteDimensional ℝ W]
    (hD : W≤T.domain) (hZ : W≤Z) (hd : 4≤Module.finrank ℝ W) :
    (Bolza.ThinPartFourthMinMax.fourthLevels T Z).Nonempty := by
  let J : W →ₗ[ℝ] T.domain :=
    { toFun := fun w => ⟨w.val,hD w.property⟩
      map_add' := by intro u v; rfl
      map_smul' := by intro r u; rfl }
  let B := (T.toFun.comp J).toContinuousLinearMap
  refine ⟨‖B‖,W,hD,hZ,inferInstance,hd,?_⟩
  intro u hu
  have hh := (real_inner_le_norm (B ⟨u.val,hu⟩) u.val).trans
    (mul_le_mul_of_nonneg_right (B.le_opNorm ⟨u.val,hu⟩) (norm_nonneg u.val))
  change inner ℝ (T u) u.val≤‖B‖*‖u.val‖*‖u.val‖ at hh
  nlinarith

section OriginalSource
open Topology Set MeasureTheory Bundle
open scoped ContDiff Manifold Bundle UpperHalfPlane ENNReal
open ThinPartFermi ThinPartEmbeddedCollar ThinPartAmbientCharts
local notation "P" => 𝓘(ℝ,ThinPartFermi.Plane)
variable {M : Type*} [PseudoEMetricSpace M] [ChartedSpace ThinPartFermi.Plane M] [IsManifold P ω M]
    [MeasurableSpace M] [BorelSpace M] [RiemannianBundle (fun y : M => TangentSpace P y)]
variable (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ) (pr : ℍ → M) (e : Ambient Γ ≃ₜ M)
    (ep : ∀ z,e (ambientProjection Γ z)=pr z) (sm : IsLocalDiffeomorph 𝓘(ℝ,ℂ) P ω pr)
    (hg : ∀ (z : ℍ) (u v : TangentSpace 𝓘(ℝ,ℂ) z),
      inner ℝ (mfderiv 𝓘(ℝ,ℂ) P pr z u) (mfderiv 𝓘(ℝ,ℂ) P pr z v) =
        upperMetric z (ThinPartFermiCovering.realTangent z u) (ThinPartFermiCovering.realTangent z v))
    (A : ThinPartAmbientL2.Cover Γ h)
local notation "μ" => ThinPartSourceVolume.metricVolume Γ h e
local notation "ha" => ThinPartIsometryAnalytic.groups_analytic Γ
local notation "U" => ThinPartSourceVolume.scalarL2Equiv Γ h pr e ep sm hg
local notation "Eig" => (fun l : ℝ => ThinPartSourceOperator.eigenspace Γ h pr e ep sm hg A l)

local notation "Op" => ThinPartSourceOperator.laplace Γ h pr e ep sm hg A
local notation "Hone" => ThinPartSourceH1.ScalarH1 Γ h pr e ep sm hg A
local notation "J" => ThinPartSourceH1.value Γ h pr e ep sm hg A
local notation "Q" => ThinPartSourceOperator.dirichlet Γ h pr e ep sm hg A
local notation "Ione" => ThinPartSourceH1.h1Equiv Γ h pr e ep sm hg A

variable [CompactSpace M]
local notation "Z" => ThinPartFourthMinMax.sourceZeroMean Γ h pr e ep sm hg

/-- Full original H1 fourth-level upper bounds, on actual finite L2 planes of
admitted mean-zero H1 values, with literal original geometric energy. -/
def formFourthLevels : Set ℝ := {c | ∃ W : Submodule ℝ (Lp ℝ 2 μ),
  W≤ThinPartSourceH1.valueDomain Γ h pr e ep sm hg A ∧ W≤Z ∧
  FiniteDimensional ℝ W ∧ 4≤Module.finrank ℝ W ∧
  ∀ u : Hone,J u ∈ W → Q u u≤c*‖J u‖^2}

def formFourthValue : ℝ := sInf (formFourthLevels Γ h pr e ep sm hg A)

/-- The complete operator-domain upper levels are genuine full-H1 upper levels;
uniqueness of actual H1 values supplies the Green identity for every admitted test. -/
theorem domain_levels_subset :
    ThinPartFourthMinMax.fourthLevels Op Z ⊆ formFourthLevels Γ h pr e ep sm hg A := by
  rintro c ⟨W,hD,hZ,hfinite,hd,hc⟩
  have hH : W≤ThinPartSourceH1.valueDomain Γ h pr e ep sm hg A := by
    intro f hf
    have hh := (ThinPartSourceOperator.h1Lift Γ h pr e ep sm hg A ⟨f,hD hf⟩).property
    change J (ThinPartSourceOperator.h1Lift Γ h pr e ep sm hg A ⟨f,hD hf⟩) ∈ ThinPartSourceH1.valueDomain Γ h pr e ep sm hg A at hh
    simpa only [ThinPartSourceOperator.h1Lift_value] using hh
  refine ⟨W,hH,hZ,hfinite,hd,?_⟩
  intro u hu
  let w : (Op).domain := ⟨J u,hD hu⟩
  have he : ThinPartSourceOperator.h1Lift Γ h pr e ep sm hg A w=u :=
    Subtype.ext (ThinPartSourceOperator.h1Lift_value Γ h pr e ep sm hg A w)
  have hh := hc w hu
  rwa [← ThinPartSourceOperator.laplace_weak Γ h pr e ep sm hg A w u,he] at hh

/-- Genuine original Dirichlet energy bounds all full-H1 fourth levels below. -/
theorem form_levels_bddBelow : BddBelow (formFourthLevels Γ h pr e ep sm hg A) := by
  refine ⟨0,?_⟩
  rintro c ⟨W,hH,hZ,hfinite,hd,hc⟩
  letI := hfinite
  letI : Nontrivial W := Module.nontrivial_of_finrank_pos (R := ℝ) (M := W) (by omega)
  obtain ⟨w,hw⟩ := exists_ne (0 : W)
  let u : Hone := ⟨w.val,hH w.property⟩
  have hn : J u≠0 := fun hz => hw (Subtype.ext hz)
  have hm : 0<‖J u‖^2 := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hn)
  have hp : 0≤Q u u := by
    rw [ThinPartSourceOperator.dirichlet_pull Γ h pr e ep sm hg A]
    exact ThinPartAmbientResolvent.dirichlet_nonneg A ha (Ione u)
  have hh := hp.trans (hc u w.property)
  exact (mul_nonneg_iff_of_pos_right hm).mp hh

/-- An actual finite mean-zero L2 plane maps injectively through the original
resolvent to an actual mean-zero operator-domain plane of the same dimension. -/
theorem domain_levels_nonempty (W : Submodule ℝ (Lp ℝ 2 μ)) [FiniteDimensional ℝ W]
    (hZ : W≤Z) (hd : 4≤Module.finrank ℝ W) :
    (ThinPartFourthMinMax.fourthLevels Op Z).Nonempty := by
  letI : CompactSpace (Ambient Γ) := e.symm.compactSpace
  letI := ThinPartUniformizingAction.finite_volume Γ h ha
  let R := ThinPartSourceOperator.resolvent Γ h pr e ep sm hg A
  have hi : Function.Injective R := by
    intro f g he
    apply (U).injective
    apply ThinPartAmbientSmoothScalar.resolvent_injective Γ h ha A
    simpa only [← ThinPartSourceOperator.resolvent_intertwine Γ h pr e ep sm hg A] using congrArg U he
  let K := R.toLinearMap.domRestrict W
  let V := LinearMap.range K
  have hD : V≤(Op).domain := by
    rintro v ⟨w,rfl⟩
    exact (ThinPartSourceOperator.shiftedElement Γ h pr e ep sm hg A w.val).property
  have hmean : V≤Z := by
    rintro v ⟨w,rfl⟩
    change U (R w.val) ∈ ThinPartAmbientFirstEigenvalue.meanZero
    rw [ThinPartSourceOperator.resolvent_intertwine]
    exact ThinPartAmbientFirstEigenvalue.resolvent_invariant A ha (U w.val) (hZ w.property)
  have hk : Function.Injective K := by intro u v he; exact Subtype.ext (hi he)
  have hr : Module.finrank ℝ V=Module.finrank ℝ W := LinearMap.finrank_range_of_inj hk
  exact finite_domain_level Op Z V hD hmean (by omega)

/-- Only the needed one-sided comparison is asserted. Nonempty H1 planes produce
nonempty domain planes through the injective resolvent, so real infimum conventions
cannot invalidate this comparison. -/
theorem form_le_domain
    (hne : (formFourthLevels Γ h pr e ep sm hg A).Nonempty) :
    formFourthValue Γ h pr e ep sm hg A≤ThinPartFourthMinMax.sourceFourthValue Γ h pr e ep sm hg A := by
  obtain ⟨c,W,hH,hZ,hfinite,hd,hc⟩ := hne
  letI := hfinite
  have hdne := domain_levels_nonempty Γ h pr e ep sm hg A W hZ hd
  apply le_csInf hdne
  intro d hd
  exact csInf_le (form_levels_bddBelow Γ h pr e ep sm hg A)
    (domain_levels_subset Γ h pr e ep sm hg A hd)

/-- An actual positive lower bound for the full original-H1 fourth value supplies
the operator-domain fourth-value input used by the unchanged Temple assembly. -/
theorem fourth_bound_transport (nu : ℝ) (hn : 0<nu)
    (hnu : nu≤formFourthValue Γ h pr e ep sm hg A) :
    nu≤ThinPartFourthMinMax.sourceFourthValue Γ h pr e ep sm hg A := by
  have hne : (formFourthLevels Γ h pr e ep sm hg A).Nonempty := by
    by_contra he
    have hz : formFourthLevels Γ h pr e ep sm hg A=∅ := Set.not_nonempty_iff_eq_empty.mp he
    have hh : formFourthValue Γ h pr e ep sm hg A=0 := by simp [formFourthValue,hz]
    rw [hh] at hnu
    exact (not_le_of_gt hn) hnu
  exact hnu.trans (form_le_domain Γ h pr e ep sm hg A hne)
/-- Full-H1 fourth variational separation now feeds exact first multiplicity
and the full original H1 complementary energy gap. -/
theorem source_first_triplet_full (lambda nu : ℝ) (hl : 0<lambda) (hb : lambda<nu)
    (hd : 3≤Module.finrank ℝ (Eig lambda))
    (hfour : nu≤formFourthValue Γ h pr e ep sm hg A) :
    lambda=ThinPartSourceThin.firstValue Γ h e A ∧
      Module.finrank ℝ (Eig (ThinPartSourceThin.firstValue Γ h e A))=3 ∧
      ∀ u : Hone,(∫ y,J u y ∂μ)=0 →
        J u ∈ (Eig (ThinPartSourceThin.firstValue Γ h e A))ᗮ → nu*‖J u‖^2≤Q u u := by
  exact ThinPartFullFormGap.source_first_triplet_full Γ h pr e ep sm hg A lambda nu hl hb hd
    (fourth_bound_transport Γ h pr e ep sm hg A nu (by linarith) hfour)

set_option maxHeartbeats 800000 in
/-- Actual rotation trials feed intrinsic Temple from a full original-H1 fourth
variational bound; no operator-domain gap or domain minmax comparison is assumed. -/
theorem rotation_intrinsic_lower_bound
    [IsContMDiffRiemannianBundle P 1 ThinPartFermi.Plane (fun y : M => TangentSpace P y)]
    (G : Fin 3 → Diffeomorph P P M M ω)
    (hG : ∀ k (y : M) (v w : TangentSpace P y),
      inner ℝ (mfderiv P P (G k) y v) (mfderiv P P (G k) y w)=inner ℝ v w)
    (B : ThinPartRotationTriple.Triple →ₗ[ℝ] Lp ℝ 2 μ)
    (hBX : ∀ v,ThinPartSourceSymmetry.scalarPull Γ h pr e ep sm hg (G 0) (hG 0) (B v)=B (ThinPartRotationTriple.halfX v))
    (hBZ : ∀ v,ThinPartSourceSymmetry.scalarPull Γ h pr e ep sm hg (G 1) (hG 1) (B v)=B (ThinPartRotationTriple.halfZ v))
    (hBC : ∀ v,ThinPartSourceSymmetry.scalarPull Γ h pr e ep sm hg (G 2) (hG 2) (B v)=B (ThinPartRotationTriple.cycle v))
    (u : Fin 3 → ThinPartSourceOperator.operatorDomain Γ h pr e ep sm hg A)
    (hu : ∀ i,(u i).val=B (ThinPartRotationTriple.axis i))
    (hm : ∀ i,(∫ y,(u i).val y ∂μ)=0) (nu sigma mu : ℝ) (hmu : mu<nu)
    (hfour : nu≤formFourthValue Γ h pr e ep sm hg A)
    (hmass : 0<ThinPartTemple.mass Op Finset.univ u)
    (henergy : ThinPartTemple.energy Op Finset.univ u=mu*ThinPartTemple.mass Op Finset.univ u) :
    mu-(ThinPartTemple.residual Op Finset.univ u sigma/ThinPartTemple.mass Op Finset.univ u-(mu-sigma)^2)/(nu-mu)≤
      ThinPartIntrinsicSpectrum.lambda1 (M := M) := by
  exact ThinPartFourthMinMax.rotation_intrinsic_lower_bound Γ h pr e ep sm hg A G hG B hBX hBZ hBC
    u hu hm nu sigma mu hmu (fourth_bound_transport Γ h pr e ep sm hg A nu (by
      have hz : 0≤mu := by
        have hh : 0≤ThinPartTemple.energy Op Finset.univ u := Finset.sum_nonneg
          (fun i _ => ThinPartSourceOperator.laplace_nonneg Γ h pr e ep sm hg A (u i))
        rw [henergy] at hh
        exact (mul_nonneg_iff_of_pos_right hmass).mp hh
      linarith) hfour) hmass henergy
end OriginalSource
end Bolza.ThinPartFormMinMax
