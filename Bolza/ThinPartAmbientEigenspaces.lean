/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThinPartAmbientFirstEigenvalue

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Bolza.ThinPartAmbientEigenspaces
open Topology MeasureTheory Set Filter Metric Bundle
open scoped UpperHalfPlane ENNReal ContDiff Manifold InnerProductSpace MatrixGroups
open ThinPartFermi ThinPartEmbeddedCollar ThinPartAmbientCharts ThinPartAmbientScalarH1
open ThinPartAmbientResolvent ThinPartAmbientOperator ThinPartAmbientFirstEigenvalue
variable {Γ : Subgroup (ℍ ≃ᵢ ℍ)} {h : LocalDisjoint Γ}
variable (C : ThinPartAmbientL2.Cover Γ h) (ha : AnalyticAction Γ)

/-- The literal eigen-equation inside the actual stronger operator domain. -/
def eigenDomain (lambda : ℝ) : Submodule ℝ (operatorDomain C ha) :=
  (load C ha-(operatorDomain C ha).subtype-lambda • (operatorDomain C ha).subtype).ker

/-- The full unbounded-operator eigenspace as a subspace of actual scalar L2. -/
def eigenspace (lambda : ℝ) : Submodule ℝ (ThinPartAmbientWeakGraph.Scalar Γ h) :=
  (eigenDomain C ha lambda).map (operatorDomain C ha).subtype

theorem eigenDomain_iff (lambda : ℝ) (u : operatorDomain C ha) :
    u ∈ eigenDomain C ha lambda ↔ laplace C ha u = lambda • u.val := by
  change laplace C ha u-lambda • u.val = 0 ↔ _
  exact sub_eq_zero

theorem eigenspace_iff (lambda : ℝ) (f : ThinPartAmbientWeakGraph.Scalar Γ h) :
    f ∈ eigenspace C ha lambda ↔
      ∃ hf : f ∈ operatorDomain C ha, laplace C ha ⟨f,hf⟩ = lambda • f := by
  constructor
  · rintro ⟨u,hu,rfl⟩
    exact ⟨u.property,(eigenDomain_iff C ha lambda u).mp hu⟩
  · rintro ⟨hf,he⟩
    exact ⟨⟨f,hf⟩,(eigenDomain_iff C ha lambda _).mpr he,rfl⟩

/-- Every eigen-equation admits the actual full H1 lift and its exact Rayleigh identity. -/
theorem eigen_h1 (lambda : ℝ) (f : ThinPartAmbientWeakGraph.Scalar Γ h)
    (hf : f ∈ eigenspace C ha lambda) :
    ∃ u : ScalarH1 C ha, value C ha u = f ∧
      dirichlet C ha u u = lambda*‖f‖^2 ∧
      ∀ v : ScalarH1 C ha, dirichlet C ha u v = inner ℝ (lambda • f) (value C ha v) := by
  obtain ⟨hd,he⟩ := (eigenspace_iff C ha lambda f).mp hf
  let w : operatorDomain C ha := ⟨f,hd⟩
  let u := h1Lift C ha w
  have hu : value C ha u = f := h1Lift_value C ha w
  have hw (v : ScalarH1 C ha) : dirichlet C ha u v = inner ℝ (lambda • f) (value C ha v) := by
    rw [laplace_weak,he]
  refine ⟨u,hu,?_,hw⟩
  rw [hw,hu,real_inner_smul_left,real_inner_self_eq_norm_sq]

theorem eigenvalue_nonneg (lambda : ℝ) (f : ThinPartAmbientWeakGraph.Scalar Γ h)
    (hf : f ∈ eigenspace C ha lambda) (hn : f ≠ 0) : 0 ≤ lambda := by
  obtain ⟨u,hu,he,hw⟩ := eigen_h1 C ha lambda f hf
  have hp : 0 < ‖f‖^2 := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hn)
  have hh := dirichlet_nonneg C ha u
  rw [he] at hh
  exact (mul_nonneg_iff_of_pos_right hp).mp hh

theorem eigenspace_negative (lambda : ℝ) (hl : lambda < 0) : eigenspace C ha lambda = ⊥ := by
  apply le_antisymm
  · intro f hf
    have hz : f = 0 := by
      by_contra hn
      exact (not_le_of_gt hl) (eigenvalue_nonneg C ha lambda f hf hn)
    simpa only [Submodule.mem_bot] using hz
  · exact bot_le

theorem eigenspace_zero : eigenspace C ha 0 = (laplace C ha).ker := by
  ext f
  rw [eigenspace_iff,LinearPMap.mem_ker_iff]
  simp only [zero_smul]
  constructor
  · rintro ⟨hd,he⟩
    exact ⟨⟨f,hd⟩,rfl,he⟩
  · rintro ⟨u,rfl,he⟩
    exact ⟨u.property,he⟩

section FiniteVolume
variable [IsFiniteMeasure (ThinPartAmbientVolume.metricVolume Γ h)]

/-- Every nonzero operator eigenvalue has mean-zero vectors, rather than a mean-zero hypothesis. -/
theorem eigen_mean_zero (lambda : ℝ) (hl : lambda ≠ 0)
    (f : ThinPartAmbientWeakGraph.Scalar Γ h) (hf : f ∈ eigenspace C ha lambda) :
    f ∈ meanZero (h := h) := by
  obtain ⟨hd,he⟩ := (eigenspace_iff C ha lambda f).mp hf
  have hh := congrArg (ThinPartAmbientPoincare.integralMap (h := h)) he
  have hz : ThinPartAmbientPoincare.integralMap (h := h) (laplace C ha ⟨f,hd⟩) = 0 := by
    rw [ThinPartAmbientPoincare.integralMap_apply,laplace_integral]
  rw [hz,map_smul] at hh
  change 0 = lambda*ThinPartAmbientPoincare.integralMap (h := h) f at hh
  exact (mul_eq_zero.mp hh.symm).resolve_left hl

/-- The spectral shift is nonzero away from the constant resolvent eigenvalue. -/
theorem shift_ne_zero (μ : ℝ) (hμ : μ ≠ 0) (h1 : μ ≠ 1) : μ⁻¹-1 ≠ 0 := by
  intro he
  have hi := mul_inv_cancel₀ hμ
  rw [sub_eq_zero.mp he,mul_one] at hi
  exact h1 hi

/-- Complete eigenspaces retain identical L2 vectors, their norms and every linear combination. -/
def eigenspaceIsometry (μ : ℝ) (hμ : μ ≠ 0) (h1 : μ ≠ 1) :
    Module.End.eigenspace (meanResolvent C ha).toLinearMap μ ≃ₗᵢ[ℝ]
      eigenspace C ha (μ⁻¹-1) where
  toFun f := ⟨f.val.val,(eigenspace_iff C ha _ _).mpr
    ((eigenvector_operator_iff C ha μ hμ f.val).mp (Module.End.mem_eigenspace_iff.mp f.property))⟩
  invFun f :=
    let hm := eigen_mean_zero C ha _ (shift_ne_zero μ hμ h1) f.val f.property
    ⟨⟨f.val,hm⟩,Module.End.mem_eigenspace_iff.mpr
      ((eigenvector_operator_iff C ha μ hμ ⟨f.val,hm⟩).mpr ((eigenspace_iff C ha _ _).mp f.property))⟩
  left_inv f := Subtype.ext (Subtype.ext rfl)
  right_inv f := Subtype.ext rfl
  map_add' _ _ := Subtype.ext rfl
  map_smul' _ _ := Subtype.ext rfl
  norm_map' _ := rfl

theorem eigenspaceIsometry_value (μ : ℝ) (hμ : μ ≠ 0) (h1 : μ ≠ 1)
    (f : Module.End.eigenspace (meanResolvent C ha).toLinearMap μ) :
    (eigenspaceIsometry C ha μ hμ h1 f).val = f.val.val := rfl

/-- The inverse unit shift identifies each full positive Laplace eigenspace isometrically. -/
def positiveEigenspaceIsometry (lambda : ℝ) (hl : 0 < lambda) :
    Module.End.eigenspace (meanResolvent C ha).toLinearMap (lambda+1)⁻¹ ≃ₗᵢ[ℝ]
      eigenspace C ha lambda := by
  have hp : 0 < lambda+1 := by linarith
  have hμ : (lambda+1)⁻¹ ≠ 0 := inv_ne_zero (ne_of_gt hp)
  have h1 : (lambda+1)⁻¹ ≠ 1 := by
    intro he
    have hi := mul_inv_cancel₀ (ne_of_gt hp)
    rw [he,mul_one] at hi
    linarith
  have he : ((lambda+1)⁻¹)⁻¹-1 = lambda := by rw [inv_inv]; ring
  exact (eigenspaceIsometry C ha _ hμ h1).trans
    (LinearIsometryEquiv.ofEq _ _ (congrArg (eigenspace C ha) he))

/-- The full positive Laplace eigenspace has exactly its compact-resolvent multiplicity. -/
theorem positive_eigenspace_finrank (lambda : ℝ) (hl : 0 < lambda) :
    Module.finrank ℝ (eigenspace C ha lambda) =
      Module.finrank ℝ (Module.End.eigenspace (meanResolvent C ha).toLinearMap (lambda+1)⁻¹) :=
  (positiveEigenspaceIsometry C ha lambda hl).toLinearEquiv.finrank_eq.symm

theorem positive_eigenspace_finite [CompactSpace (Ambient Γ)] (lambda : ℝ) (hl : 0 < lambda) :
    FiniteDimensional ℝ (eigenspace C ha lambda) := by
  letI := finite_eigenspace C ha (lambda+1)⁻¹ (inv_ne_zero (by linarith : lambda+1 ≠ 0))
  exact Module.Finite.equiv (positiveEigenspaceIsometry C ha lambda hl).toLinearEquiv

theorem eigenspace_finite [CompactSpace (Ambient Γ)] (lambda : ℝ) :
    FiniteDimensional ℝ (eigenspace C ha lambda) := by
  rcases lt_trichotomy lambda 0 with hl | hl | hl
  · rw [eigenspace_negative C ha lambda hl]
    infer_instance
  · rw [hl,eigenspace_zero,ThinPartGlobalRigidity.laplace_kernel_span Γ h ha C]
    infer_instance
  · exact positive_eigenspace_finite C ha lambda hl

theorem eigenspace_closed [CompactSpace (Ambient Γ)] (lambda : ℝ) :
    IsClosed (eigenspace C ha lambda : Set (ThinPartAmbientWeakGraph.Scalar Γ h)) := by
  letI := eigenspace_finite C ha lambda
  exact (eigenspace C ha lambda).closed_of_finiteDimensional

/-- A canonical actual value, defined from the genuine infinite-dimensional mean-zero resolvent. -/
def firstValue : ℝ := ‖meanResolvent C ha‖⁻¹-1

theorem firstValue_pos [CompactSpace (Ambient Γ)] : 0 < firstValue C ha := by
  rw [firstValue,sub_pos,one_lt_inv₀ (meanResolvent_norm_pos C ha)]
  exact meanResolvent_norm_lt_one C ha

theorem firstValue_bound (u : ScalarH1 C ha) (hm : value C ha u ∈ meanZero (h := h)) :
    firstValue C ha*‖value C ha u‖^2 ≤ dirichlet C ha u u := sharp_form_bound C ha u hm

/-- The canonical sharp value is attained in the full actual operator eigenspace. -/
theorem firstValue_attained [CompactSpace (Ambient Γ)] :
    ∃ f : ThinPartAmbientWeakGraph.Scalar Γ h, f ≠ 0 ∧ f ∈ eigenspace C ha (firstValue C ha) := by
  obtain ⟨f,hf,he,hμ,hμ1⟩ := first_resolvent_eigenvector C ha
  exact ⟨f.val,fun hz => hf (Subtype.ext hz),
    (eigenspace_iff C ha _ _).mpr (eigenvector_operator C ha _ (ne_of_gt hμ) f he)⟩

/-- No nonzero positive operator eigenvalue lies below the attained sharp value. -/
theorem firstValue_le_eigenvalue [CompactSpace (Ambient Γ)] (lambda : ℝ) (hl : 0 < lambda)
    (f : ThinPartAmbientWeakGraph.Scalar Γ h) (hf : f ∈ eigenspace C ha lambda) (hn : f ≠ 0) :
    firstValue C ha ≤ lambda := by
  obtain ⟨u,hu,he,hw⟩ := eigen_h1 C ha lambda f hf
  have hb := firstValue_bound C ha u (hu.symm ▸ eigen_mean_zero C ha lambda (ne_of_gt hl) f hf)
  rw [he,hu] at hb
  exact (mul_le_mul_iff_left₀ (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hn))).mp hb

/-- Sharp attainment and the entire mean-zero form domain determine a unique value. -/
theorem sharp_value_unique [CompactSpace (Ambient Γ)] (lambda : ℝ) (u : ScalarH1 C ha)
    (hu : value C ha u ≠ 0) (hm : value C ha u ∈ meanZero (h := h))
    (he : dirichlet C ha u u = lambda*‖value C ha u‖^2)
    (hb : ∀ v : ScalarH1 C ha, value C ha v ∈ meanZero (h := h) →
      lambda*‖value C ha v‖^2 ≤ dirichlet C ha v v) : lambda = firstValue C ha := by
  have hmass : 0 < ‖value C ha u‖^2 := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hu)
  have hle := firstValue_bound C ha u hm
  rw [he] at hle
  have h1 : firstValue C ha ≤ lambda := (mul_le_mul_iff_left₀ hmass).mp hle
  obtain ⟨f,hfn,hf⟩ := firstValue_attained C ha
  obtain ⟨v,hv,hev,hw⟩ := eigen_h1 C ha (firstValue C ha) f hf
  have hh := hb v (hv.symm ▸ eigen_mean_zero C ha _ (ne_of_gt (firstValue_pos C ha)) f hf)
  rw [hev,hv] at hh
  have h2 : lambda ≤ firstValue C ha :=
    (mul_le_mul_iff_left₀ (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hfn))).mp hh
  exact le_antisymm h2 h1

/-- The actual zero eigenvalue retains the full constant multiplicity one. -/
theorem zero_multiplicity : Module.finrank ℝ (eigenspace C ha 0) = 1 := by
  rw [eigenspace_zero]
  exact ThinPartGlobalRigidity.laplace_kernel_finrank Γ h ha C

/-- The full weak scalar domain equality gives a literal identity on actual L2 values. -/
def coverEquiv (D : ThinPartAmbientL2.Cover Γ h) : ScalarH1 C ha ≃ₗ[ℝ] ScalarH1 D ha :=
  LinearEquiv.ofEq (ThinPartAmbientWeakGraph.valueDomain C ha) (ThinPartAmbientWeakGraph.valueDomain D ha)
    (ThinPartAmbientWeakGraph.valueDomain_eq C ha D)

theorem coverEquiv_value (D : ThinPartAmbientL2.Cover Γ h) (u : ScalarH1 C ha) :
    value D ha (coverEquiv C ha D u) = value C ha u :=
  LinearEquiv.coe_ofEq_apply (ThinPartAmbientWeakGraph.valueDomain_eq C ha D) u

open scoped Bundle in
/-- Uniqueness of the full geometric weak gradient makes Borel-cover transport energy exact. -/
theorem coverEquiv_gradient (D : ThinPartAmbientL2.Cover Γ h) (u : ScalarH1 C ha) :
    ∀ᵐ q ∂ThinPartAmbientVolume.metricVolume Γ h,
      gradient C ha u q = gradient D ha (coverEquiv C ha D u) q := by
  letI := chartedSpace Γ h
  letI := analytic_manifold Γ h ha
  letI : RiemannianBundle (fun q : Ambient Γ => TangentSpace 𝓘(ℝ,Plane) q) := ThinPartAmbientMetric.bundle Γ h ha
  let t := (scalarH1Equiv D ha).symm (coverEquiv C ha D u)
  apply field_unique C ha u (gradient D ha (coverEquiv C ha D u))
    (ThinPartAmbientWeakGraph.gradient_measurable D ha t)
    (ThinPartAmbientWeakGraph.gradient_energy D ha t).1
  intro X
  have hw := (ThinPartAmbientWeakGraph.weakGraph_iff_manifold D ha t).mp t.property X
  have hv : (t : ThinPartAmbientWeakGraph.State Γ h) 0 = value C ha u :=
    (value_graph D ha (coverEquiv C ha D u)).trans (coverEquiv_value C ha D u)
  rwa [hv] at hw

open scoped Bundle in
theorem coverEquiv_dirichlet (D : ThinPartAmbientL2.Cover Γ h) (u v : ScalarH1 C ha) :
    dirichlet D ha (coverEquiv C ha D u) (coverEquiv C ha D v) = dirichlet C ha u v := by
  letI := chartedSpace Γ h
  letI := analytic_manifold Γ h ha
  letI : RiemannianBundle (fun q : Ambient Γ => TangentSpace 𝓘(ℝ,Plane) q) := ThinPartAmbientMetric.bundle Γ h ha
  rw [dirichlet_integral,dirichlet_integral]
  apply integral_congr_ae
  filter_upwards [coverEquiv_gradient C ha D u,coverEquiv_gradient C ha D v] with q hu hv
  rw [hu,hv]

/-- The sharp model eigenvalue is independent of every auxiliary actual Borel L2 cover. -/
theorem firstValue_cover [CompactSpace (Ambient Γ)] (D : ThinPartAmbientL2.Cover Γ h) :
    firstValue C ha = firstValue D ha := by
  obtain ⟨f,hfn,hf⟩ := firstValue_attained C ha
  obtain ⟨u,hu,he,hw⟩ := eigen_h1 C ha (firstValue C ha) f hf
  have hm : value C ha u ∈ meanZero (h := h) :=
    hu.symm ▸ eigen_mean_zero C ha _ (ne_of_gt (firstValue_pos C ha)) f hf
  apply sharp_value_unique D ha (firstValue C ha) (coverEquiv C ha D u)
  · rw [coverEquiv_value,hu]
    exact hfn
  · rwa [coverEquiv_value]
  · rw [coverEquiv_dirichlet,coverEquiv_value,hu,he]
  · intro w hwm
    let z := (coverEquiv C ha D).symm w
    have hz : coverEquiv C ha D z = w := (coverEquiv C ha D).apply_symm_apply w
    have hv : value C ha z = value D ha w :=
      (coverEquiv_value C ha D z).symm.trans (congrArg (value D ha) hz)
    have hd : dirichlet C ha z z = dirichlet D ha w w := by
      rw [← hz,coverEquiv_dirichlet]
    rw [← hv,← hd]
    exact firstValue_bound C ha z (hv.symm ▸ hwm)

/-- Every lower bound on the full mean-zero form domain is at most the canonical sharp value. -/
theorem firstValue_maximal [CompactSpace (Ambient Γ)] (a : ℝ)
    (hb : ∀ u : ScalarH1 C ha, value C ha u ∈ meanZero (h := h) →
      a*‖value C ha u‖^2 ≤ dirichlet C ha u u) : a ≤ firstValue C ha := by
  obtain ⟨f,hfn,hf⟩ := firstValue_attained C ha
  obtain ⟨u,hu,he,hw⟩ := eigen_h1 C ha (firstValue C ha) f hf
  have hh := hb u (hu.symm ▸ eigen_mean_zero C ha _ (ne_of_gt (firstValue_pos C ha)) f hf)
  rw [he,hu] at hh
  exact (mul_le_mul_iff_left₀ (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hfn))).mp hh

/-- Actual analytic quotient conjugation transports the derived sharp value for arbitrary Borel covers. -/
theorem firstValue_conjugated [CompactSpace (Ambient Γ)] (p : SL(2,ℝ))
    (D : ThinPartAmbientL2.Cover (ThinPartConjugatedAction.conjugated Γ (ThinPartUniformizingAction.nativeSL2 p))
      (ThinPartConjugatedAction.localDisjoint Γ (ThinPartUniformizingAction.nativeSL2 p) h)) :
    letI : CompactSpace (Ambient (ThinPartConjugatedAction.conjugated Γ (ThinPartUniformizingAction.nativeSL2 p))) :=
      (ThinPartConjugatedAction.quotientHomeomorph Γ (ThinPartUniformizingAction.nativeSL2 p)).symm.compactSpace
    letI := ThinPartUniformizingAction.finite_volume
      (ThinPartConjugatedAction.conjugated Γ (ThinPartUniformizingAction.nativeSL2 p))
      (ThinPartConjugatedAction.localDisjoint Γ (ThinPartUniformizingAction.nativeSL2 p) h)
      (ThinPartConjugatedGeometry.analyticAction Γ p ha)
    firstValue C ha = firstValue D (ThinPartConjugatedGeometry.analyticAction Γ p ha) := by
  let Γp := ThinPartConjugatedAction.conjugated Γ (ThinPartUniformizingAction.nativeSL2 p)
  let hp := ThinPartConjugatedAction.localDisjoint Γ (ThinPartUniformizingAction.nativeSL2 p) h
  let hap := ThinPartConjugatedGeometry.analyticAction Γ p ha
  letI : CompactSpace (Ambient Γp) :=
    (ThinPartConjugatedAction.quotientHomeomorph Γ (ThinPartUniformizingAction.nativeSL2 p)).symm.compactSpace
  letI := ThinPartUniformizingAction.finite_volume Γp hp hap
  letI := chartedSpace Γ h
  letI := chartedSpace Γp hp
  letI := analytic_manifold Γ h ha
  letI := analytic_manifold Γp hp hap
  letI : RiemannianBundle (fun q : Ambient Γ => TangentSpace 𝓘(ℝ,Plane) q) := ThinPartAmbientMetric.bundle Γ h ha
  letI : RiemannianBundle (fun q : Ambient Γp => TangentSpace 𝓘(ℝ,Plane) q) := ThinPartAmbientMetric.bundle Γp hp hap
  have hC (u : ScalarH1 C ha)
      (hm : (∫ q, value C ha u q ∂ThinPartAmbientVolume.metricVolume Γ h) = 0) :
      firstValue C ha*‖value C ha u‖^2 ≤
        ∫ q, @norm (TangentSpace 𝓘(ℝ,Plane) q) _ (gradient C ha u q)^2 ∂ThinPartAmbientVolume.metricVolume Γ h := by
    rw [← dirichlet_self]
    exact firstValue_bound C ha u ((meanZero_iff _).mpr hm)
  have hD (u : ScalarH1 D hap)
      (hm : (∫ q, value D hap u q ∂ThinPartAmbientVolume.metricVolume Γp hp) = 0) :
      firstValue D hap*‖value D hap u‖^2 ≤
        ∫ q, @norm (TangentSpace 𝓘(ℝ,Plane) q) _ (gradient D hap u q)^2 ∂ThinPartAmbientVolume.metricVolume Γp hp := by
    rw [← dirichlet_self]
    exact firstValue_bound D hap u ((meanZero_iff _).mpr hm)
  apply le_antisymm
  · apply firstValue_maximal D hap (firstValue C ha)
    intro u hm
    rw [dirichlet_self]
    exact (ThinPartConjugatedH1.variational_iff Γ p h ha C D (firstValue C ha)).mp hC u ((meanZero_iff _).mp hm)
  · apply firstValue_maximal C ha (firstValue D hap)
    intro u hm
    rw [dirichlet_self]
    exact (ThinPartConjugatedH1.variational_iff Γ p h ha C D (firstValue D hap)).mpr hD u ((meanZero_iff _).mp hm)

/-- Every full stronger-domain eigenspace is independent of the auxiliary Borel cover. -/
theorem eigenspace_cover (D : ThinPartAmbientL2.Cover Γ h) (lambda : ℝ) :
    eigenspace C ha lambda = eigenspace D ha lambda := by
  have hle (A B : ThinPartAmbientL2.Cover Γ h) : eigenspace A ha lambda ≤ eigenspace B ha lambda := by
    intro f hf
    obtain ⟨u,hu,he,hw⟩ := eigen_h1 A ha lambda f hf
    have hweak (w : ScalarH1 B ha) :
        dirichlet B ha (coverEquiv A ha B u) w = inner ℝ (lambda • f) (value B ha w) := by
      let z := (coverEquiv A ha B).symm w
      have hz : coverEquiv A ha B z = w := (coverEquiv A ha B).apply_symm_apply w
      rw [← hz,coverEquiv_dirichlet,hw,coverEquiv_value]
    have hh := (weak_iff_operator B ha (coverEquiv A ha B u) (lambda • f)).mp hweak
    rw [coverEquiv_value,hu] at hh
    exact (eigenspace_iff B ha lambda f).mpr hh
  exact le_antisymm (hle C D) (hle D C)

/-- The cover-independent sharp value itself satisfies the actual rectifiable-source thin bound. -/
theorem source_firstValue_thin (Λ : Subgroup SL(2,ℝ))
    [DiscreteTopology Λ] [IsMulTorsionFree Λ]
    [CompactSpace (Ambient (ThinPartUniformizingAction.nativeGroup Λ))]
    (A : ThinPartAmbientL2.Cover (ThinPartUniformizingAction.nativeGroup Λ)
      (ThinPartUniformizingAction.nativeGroup_localDisjoint Λ))
    (hsys : ThinPartAmbientLengthMetric.rectifiableSystole (ThinPartUniformizingAction.nativeGroup Λ)
      (ThinPartUniformizingAction.nativeGroup_localDisjoint Λ) (ThinPartUniformizingAction.nativeGroup_analytic Λ)
        ≤ ENNReal.ofReal (31/20))
    (harea : (ThinPartAmbientVolume.metricVolume (ThinPartUniformizingAction.nativeGroup Λ)
      (ThinPartUniformizingAction.nativeGroup_localDisjoint Λ)).real univ = 4*Real.pi) :
    letI := ThinPartUniformizingAction.finite_volume (ThinPartUniformizingAction.nativeGroup Λ)
      (ThinPartUniformizingAction.nativeGroup_localDisjoint Λ) (ThinPartUniformizingAction.nativeGroup_analytic Λ)
    firstValue A (ThinPartUniformizingAction.nativeGroup_analytic Λ) < 3823719/1000000 := by
  letI := ThinPartUniformizingAction.finite_volume (ThinPartUniformizingAction.nativeGroup Λ)
    (ThinPartUniformizingAction.nativeGroup_localDisjoint Λ) (ThinPartUniformizingAction.nativeGroup_analytic Λ)
  obtain ⟨lambda,u,hl,ht,hu,hm,hw,hb⟩ := source_rectifiable_first_positive_thin Λ A hsys harea
  have he : dirichlet A (ThinPartUniformizingAction.nativeGroup_analytic Λ) u u =
      lambda*‖value A (ThinPartUniformizingAction.nativeGroup_analytic Λ) u‖^2 := by
    rw [hw,real_inner_smul_left,real_inner_self_eq_norm_sq]
  have heq := sharp_value_unique A (ThinPartUniformizingAction.nativeGroup_analytic Λ) lambda u hu
    ((meanZero_iff _).mpr hm) he (fun v hv => hb v ((meanZero_iff _).mp hv))
  rw [← heq]
  exact ht

end FiniteVolume
end Bolza.ThinPartAmbientEigenspaces
