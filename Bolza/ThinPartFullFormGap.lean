/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThinPartFourthMinMax

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Bolza.ThinPartFullFormGap
open Set Topology MeasureTheory
open scoped InnerProductSpace UpperHalfPlane ENNReal
open ThinPartFermi ThinPartEmbeddedCollar ThinPartAmbientCharts ThinPartAmbientScalarH1
open ThinPartAmbientResolvent ThinPartAmbientOperator
section Native
variable {Γ : Subgroup (ℍ ≃ᵢ ℍ)} {h : LocalDisjoint Γ}
    (C : ThinPartAmbientL2.Cover Γ h) (ha : AnalyticAction Γ)
local instance : NormedAddCommGroup (ScalarH1 C ha) := scalarNormedGroup C ha
local instance : NormedSpace ℝ (ScalarH1 C ha) := scalarNormedSpace C ha
local instance : InnerProductSpace ℝ (ScalarH1 C ha) := scalarInnerProduct C ha
local instance : CompleteSpace (ScalarH1 C ha) := scalar_complete C ha
local notation "E" => ThinPartAmbientEigenspaces.eigenspace C ha

/-- Actual formal symmetry and the shifted resolvent equation preserve the entire
orthogonal complement of a genuine eigenspace. -/
theorem resolvent_orthogonal (lambda : ℝ) (hl : lambda+1≠0)
    (f : ThinPartAmbientWeakGraph.Scalar Γ h) (hf : f ∈ (E lambda)ᗮ) :
    resolvent C ha f ∈ (E lambda)ᗮ := by
  intro p hp
  obtain ⟨hd,he⟩ := (ThinPartAmbientEigenspaces.eigenspace_iff C ha lambda p).mp hp
  have hh := laplace_formalAdjoint C ha (rangeEquiv C ha f) ⟨p,hd⟩
  rw [laplace_rangeEquiv,he,rangeEquiv_value,inner_sub_left,real_inner_smul_right] at hh
  change inner ℝ f p-inner ℝ (resolvent C ha f) p=lambda*inner ℝ (resolvent C ha f) p at hh
  have ho : inner ℝ f p=0 := (real_inner_comm _ _).trans (hf p hp)
  have hz : (lambda+1)*inner ℝ (resolvent C ha f) p=0 := by rw [ho] at hh; nlinarith
  exact (real_inner_comm _ _).trans ((mul_eq_zero.mp hz).resolve_left hl)

variable [IsFiniteMeasure (ThinPartAmbientVolume.metricVolume Γ h)]

/-- The complete operator-domain complementary gap controls the actual Riesz
solution in the H1 norm, not merely its L2 value. -/
theorem solve_energy_bound (lambda nu : ℝ) (hl : lambda+1≠0) (hn : 0≤nu)
    (hg : ∀ w : operatorDomain C ha,w.val ∈ ThinPartAmbientFirstEigenvalue.meanZero (h := h) →
      w.val ∈ (E lambda)ᗮ → nu*‖w.val‖^2≤ inner ℝ (laplace C ha w) w.val)
    (f : ThinPartAmbientWeakGraph.Scalar Γ h)
    (hm : f ∈ ThinPartAmbientFirstEigenvalue.meanZero (h := h)) (ho : f ∈ (E lambda)ᗮ) :
    (1+nu)*‖solve C ha f‖^2≤‖f‖^2 := by
  have hmean : resolvent C ha f ∈ ThinPartAmbientFirstEigenvalue.meanZero (h := h) :=
    ThinPartAmbientFirstEigenvalue.resolvent_invariant C ha f hm
  have horth := resolvent_orthogonal C ha lambda hl f ho
  have hb := hg (rangeEquiv C ha f) hmean horth
  rw [rangeEquiv_value,laplace_rangeEquiv,inner_sub_left,real_inner_self_eq_norm_sq] at hb
  have hc := real_inner_le_norm f (resolvent C ha f)
  have hy : (1+nu)*‖resolvent C ha f‖≤‖f‖ := by
    by_cases hz : ‖resolvent C ha f‖=0
    · rw [hz,mul_zero]; exact norm_nonneg _
    · have hp : 0<‖resolvent C ha f‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz)
      nlinarith
  rw [← resolvent_positive,real_inner_comm f (resolvent C ha f)]
  have hh := mul_le_mul_of_nonneg_left hc (by linarith : 0≤1+nu)
  have hh' := mul_le_mul_of_nonneg_left hy (norm_nonneg f)
  nlinarith

/-- Every admitted mean-zero H1 value in the full eigenspace complement inherits
the actual domain gap. No operator-domain admission or approximation is imposed
on this H1 input. -/
theorem native_full_gap (lambda nu : ℝ) (hl : lambda+1≠0) (hn : 0≤nu)
    (hg : ∀ w : operatorDomain C ha,w.val ∈ ThinPartAmbientFirstEigenvalue.meanZero (h := h) →
      w.val ∈ (E lambda)ᗮ → nu*‖w.val‖^2≤ inner ℝ (laplace C ha w) w.val)
    (u : ScalarH1 C ha)
    (hm : value C ha u ∈ ThinPartAmbientFirstEigenvalue.meanZero (h := h))
    (ho : value C ha u ∈ (E lambda)ᗮ) :
    nu*‖value C ha u‖^2≤dirichlet C ha u u := by
  have hb := solve_energy_bound C ha lambda nu hl hn hg (value C ha u) hm ho
  have hi : inner ℝ (solve C ha (value C ha u)) u=‖value C ha u‖^2 := by
    have hh := solve_weak C ha (value C ha u) u
    rw [dirichlet] at hh
    rw [real_inner_self_eq_norm_sq] at hh
    linarith
  have hc := abs_real_inner_le_norm (solve C ha (value C ha u)) u
  rw [hi,abs_of_nonneg (sq_nonneg _)] at hc
  have hsq : (‖value C ha u‖^2)^2≤‖solve C ha (value C ha u)‖^2*‖u‖^2 := by
    nlinarith [sq_nonneg (‖solve C ha (value C ha u)‖*‖u‖-‖value C ha u‖^2)]
  have he := ThinPartAmbientPoincare.energy_norm C ha u
  by_cases hz : ‖value C ha u‖=0
  · rw [hz,zero_pow (by norm_num : 2≠0),mul_zero]
    exact dirichlet_nonneg C ha u
  · have hp : 0<‖value C ha u‖^2 := sq_pos_of_ne_zero hz
    have hb' := mul_le_mul_of_nonneg_right hb (sq_nonneg ‖u‖)
    have hs' := mul_le_mul_of_nonneg_left hsq (by linarith : 0≤1+nu)
    have hm' : (1+nu)*‖value C ha u‖^2≤‖u‖^2 := by nlinarith
    nlinarith
end Native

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

/-- Actual scalar pullback identifies the entire original eigenspace complement. -/
theorem source_orthogonal_iff (lambda : ℝ) (f : Lp ℝ 2 μ) :
    U f ∈ (ThinPartAmbientEigenspaces.eigenspace A ha lambda)ᗮ ↔ f ∈ (Eig lambda)ᗮ := by
  constructor
  · intro ho p hp
    have hh := ho (U p) hp
    rwa [(U).inner_map_map] at hh
  · intro ho p hp
    let q := (U).symm p
    have hq : q ∈ Eig lambda := by
      change U ((U).symm p) ∈ ThinPartAmbientEigenspaces.eigenspace A ha lambda
      simpa only [LinearIsometryEquiv.apply_symm_apply] using hp
    have hh := ho q hq
    rw [← (U).inner_map_map,LinearIsometryEquiv.apply_symm_apply] at hh
    exact hh

/-- Every genuine original domain-gap test transports to the native domain,
including its actual integral and complete eigenspace orthogonality. -/
theorem source_domain_gap_pull (lambda nu : ℝ)
    (hg0 : ∀ w : (Op).domain,(∫ y,w.val y ∂μ)=0 → w.val ∈ (Eig lambda)ᗮ →
      nu*‖w.val‖^2≤ inner ℝ (Op w) w.val)
    (v : ThinPartAmbientOperator.operatorDomain A ha)
    (hm : (∫ q,v.val q ∂ThinPartAmbientVolume.metricVolume Γ h)=0)
    (ho : v.val ∈ (ThinPartAmbientEigenspaces.eigenspace A ha lambda)ᗮ) :
    nu*‖v.val‖^2≤ inner ℝ (ThinPartAmbientOperator.laplace A ha v) v.val := by
  let w := (ThinPartSourceOperator.domainIsometry Γ h pr e ep sm hg A).symm v
  have hd : ThinPartSourceOperator.domainIsometry Γ h pr e ep sm hg A w=v :=
    LinearIsometryEquiv.apply_symm_apply _ _
  have hv : U w.val=v.val := by
    have hh := ThinPartSourceOperator.domainIsometry_value Γ h pr e ep sm hg A w
    rw [hd] at hh
    exact hh.symm
  have hmean : (∫ y,w.val y ∂μ)=0 := by
    rw [← ThinPartSourceThin.integral_pull Γ h pr e ep sm hg,hv]
    exact hm
  have horth : w.val ∈ (Eig lambda)ᗮ := (source_orthogonal_iff Γ h pr e ep sm hg A lambda w.val).mp (by rw [hv]; exact ho)
  have hh := hg0 w hmean horth
  have he := (U).inner_map_map (Op w) w.val
  rw [ThinPartSourceOperator.laplace_intertwine,hd,hv] at he
  calc
    nu*‖v.val‖^2=nu*‖w.val‖^2 := by rw [← hv,(U).norm_map]
    _≤ inner ℝ (Op w) w.val := hh
    _=inner ℝ (ThinPartAmbientOperator.laplace A ha v) v.val := he.symm

/-- The complete original operator-domain complementary gap extends to every
original admitted H1 function, with literal geometric Dirichlet energy. -/
theorem source_full_gap [CompactSpace M] (lambda nu : ℝ) (hl : lambda+1≠0) (hn : 0≤nu)
    (hg0 : ∀ w : (Op).domain,(∫ y,w.val y ∂μ)=0 → w.val ∈ (Eig lambda)ᗮ →
      nu*‖w.val‖^2≤ inner ℝ (Op w) w.val)
    (u : Hone) (hm : (∫ y,J u y ∂μ)=0) (ho : J u ∈ (Eig lambda)ᗮ) :
    nu*‖J u‖^2≤Q u u := by
  letI : CompactSpace (Ambient Γ) := e.symm.compactSpace
  letI := ThinPartUniformizingAction.finite_volume Γ h ha
  have hgap : ∀ w : ThinPartAmbientOperator.operatorDomain A ha,
      w.val ∈ ThinPartAmbientFirstEigenvalue.meanZero (h := h) →
      w.val ∈ (ThinPartAmbientEigenspaces.eigenspace A ha lambda)ᗮ →
      nu*‖w.val‖^2≤ inner ℝ (ThinPartAmbientOperator.laplace A ha w) w.val := by
    intro w hm ho
    exact source_domain_gap_pull Γ h pr e ep sm hg A lambda nu hg0 w
      ((ThinPartAmbientFirstEigenvalue.meanZero_iff _).mp hm) ho
  have hmean : value A ha (Ione u) ∈ ThinPartAmbientFirstEigenvalue.meanZero (h := h) := by
    rw [ThinPartSourceOperator.value_pull,ThinPartAmbientFirstEigenvalue.meanZero_iff,
      ThinPartSourceThin.integral_pull Γ h pr e ep sm hg]
    exact hm
  have horth : value A ha (Ione u) ∈ (ThinPartAmbientEigenspaces.eigenspace A ha lambda)ᗮ := by
    rw [ThinPartSourceOperator.value_pull]
    exact (source_orthogonal_iff Γ h pr e ep sm hg A lambda (J u)).mpr ho
  have hh := native_full_gap A ha lambda nu hl hn hgap (Ione u) hmean horth
  rwa [ThinPartSourceOperator.value_pull,(U).norm_map,← ThinPartSourceOperator.dirichlet_pull Γ h pr e ep sm hg A] at hh

/-- Actual fourth variational separation and a selected low triple yield the
full H1 complementary gap, not just the stronger-domain version used by Temple. -/
theorem source_first_triplet_full [CompactSpace M] (lambda nu : ℝ) (hl : 0<lambda)
    (hb : lambda<nu) (hd : 3≤Module.finrank ℝ (Eig lambda))
    (hfour : nu≤ThinPartFourthMinMax.sourceFourthValue Γ h pr e ep sm hg A) :
    lambda=ThinPartSourceThin.firstValue Γ h e A ∧
      Module.finrank ℝ (Eig (ThinPartSourceThin.firstValue Γ h e A))=3 ∧
      ∀ u : Hone,(∫ y,J u y ∂μ)=0 →
        J u ∈ (Eig (ThinPartSourceThin.firstValue Γ h e A))ᗮ → nu*‖J u‖^2≤Q u u := by
  obtain ⟨he,hr,hgap⟩ := ThinPartFourthMinMax.source_first_triplet Γ h pr e ep sm hg A lambda nu hl hb hd hfour
  refine ⟨he,hr,?_⟩
  apply source_full_gap Γ h pr e ep sm hg A (ThinPartSourceThin.firstValue Γ h e A) nu
    (by rw [← he]; linarith) (by linarith) hgap
/-- On the actual original source, the complete H1 complementary form gap and
the complete operator-domain gap are equivalent. The reverse implication uses
the proved actual H1 lift and Green identity. -/
theorem source_gap_iff [CompactSpace M] (lambda nu : ℝ) (hl : lambda+1≠0) (hn : 0≤nu) :
    (∀ w : (Op).domain,(∫ y,w.val y ∂μ)=0 → w.val ∈ (Eig lambda)ᗮ →
      nu*‖w.val‖^2≤ inner ℝ (Op w) w.val) ↔
    (∀ u : Hone,(∫ y,J u y ∂μ)=0 → J u ∈ (Eig lambda)ᗮ → nu*‖J u‖^2≤Q u u) := by
  constructor
  · exact fun hg0 => source_full_gap Γ h pr e ep sm hg A lambda nu hl hn hg0
  · intro hform w hm ho
    have hh := hform (ThinPartSourceOperator.h1Lift Γ h pr e ep sm hg A w)
      (by rw [ThinPartSourceOperator.h1Lift_value]; exact hm)
      (by rw [ThinPartSourceOperator.h1Lift_value]; exact ho)
    rwa [ThinPartSourceOperator.h1Lift_value,ThinPartSourceOperator.laplace_weak,
      ThinPartSourceOperator.h1Lift_value] at hh

end OriginalSource
end Bolza.ThinPartFullFormGap
