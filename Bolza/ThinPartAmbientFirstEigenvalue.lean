/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThinPartAmbientPoincare
public import Bolza.ThinPartAmbientLengthMetric
public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Bolza.ThinPartAmbientFirstEigenvalue
open Topology MeasureTheory Set Filter Metric Bundle
open scoped UpperHalfPlane ENNReal ContDiff Manifold InnerProductSpace MatrixGroups
open ThinPartFermi ThinPartEmbeddedCollar ThinPartAmbientCharts ThinPartAmbientScalarH1
open ThinPartAmbientResolvent
local notation "P" => 𝓘(ℝ,Plane)
local notation "IR" => 𝓘(ℝ,ℝ)
variable {Γ : Subgroup (ℍ ≃ᵢ ℍ)} {h : LocalDisjoint Γ}
variable (C : ThinPartAmbientL2.Cover Γ h) (ha : AnalyticAction Γ)
local instance : NormedAddCommGroup (ScalarH1 C ha) := scalarNormedGroup C ha
local instance : NormedSpace ℝ (ScalarH1 C ha) := scalarNormedSpace C ha
local instance : InnerProductSpace ℝ (ScalarH1 C ha) := scalarInnerProduct C ha
local instance : CompleteSpace (ScalarH1 C ha) := scalar_complete C ha
variable [IsFiniteMeasure (ThinPartAmbientVolume.metricVolume Γ h)]

/-- The actual unnormalized integral defines the full closed mean-zero L2 space. -/
def meanZero : Submodule ℝ (ThinPartAmbientWeakGraph.Scalar Γ h) :=
  (ThinPartAmbientPoincare.integralMap (h := h)).ker

theorem meanZero_closed : IsClosed (meanZero (h := h) : Set (ThinPartAmbientWeakGraph.Scalar Γ h)) :=
  (ThinPartAmbientPoincare.integralMap (h := h)).isClosed_ker

instance meanZero_complete : CompleteSpace (meanZero (h := h)) :=
  (meanZero_closed (h := h)).isComplete.completeSpace_coe

theorem meanZero_iff (f : ThinPartAmbientWeakGraph.Scalar Γ h) :
    f ∈ meanZero (h := h) ↔ ∫ q, f q ∂ThinPartAmbientVolume.metricVolume Γ h = 0 := by
  change ThinPartAmbientPoincare.integralMap (h := h) f = 0 ↔ _
  rw [ThinPartAmbientPoincare.integralMap_apply]

theorem resolvent_invariant (f : ThinPartAmbientWeakGraph.Scalar Γ h)
    (hf : f ∈ meanZero (h := h)) : resolvent C ha f ∈ meanZero (h := h) := by
  rw [meanZero_iff,resolvent_integral]
  exact (meanZero_iff f).mp hf

/-- Restriction uses the actual compact weak resolvent and the actual closed subspace. -/
def meanResolvent : meanZero (h := h) →L[ℝ] meanZero (h := h) :=
  (resolvent C ha).restrict (resolvent_invariant C ha)

theorem meanResolvent_value (f : meanZero (h := h)) :
    (meanResolvent C ha f).val = resolvent C ha f.val := rfl

theorem meanResolvent_symmetric : (meanResolvent C ha).IsSymmetric := by
  intro f g
  exact resolvent_symmetric C ha f.val g.val

theorem meanResolvent_positive (f : meanZero (h := h)) :
    inner ℝ (meanResolvent C ha f) f = ‖solve C ha f.val‖^2 :=
  resolvent_positive C ha f.val

theorem meanResolvent_injective : Function.Injective (meanResolvent C ha) := by
  intro f g he
  apply Subtype.ext
  exact ThinPartAmbientSmoothScalar.resolvent_injective Γ h ha C
    (congrArg Subtype.val he)

theorem meanResolvent_compact [CompactSpace (Ambient Γ)] : IsCompactOperator (meanResolvent C ha) :=
  (ThinPartAmbientRellich.resolvent_compact Γ h ha C).restrict
    (resolvent_invariant C ha) (meanZero_closed (h := h))

/-- Genuine chart points and a smooth bump separating them give nonzero centered H1 data. -/
theorem nonzero_meanZero : ∃ u : ScalarH1 C ha,
    value C ha u ≠ 0 ∧ value C ha u ∈ meanZero (h := h) := by
  letI := chartedSpace Γ h
  letI := analytic_manifold Γ h ha
  letI := ThinPartAmbientLocalTests.ambient_t2 Γ h
  letI := ThinPartAmbientLocalTests.ambient_locallyCompact Γ h
  letI := ThinPartAmbientVolume.metricVolume_fullSupport Γ h ha
  let z : ℍ := ⟨Complex.I,by simp⟩
  let e := localChart Γ h z
  let q := ambientProjection Γ z
  have hq : q ∈ e.source := localChart_cover Γ h z
  have hp : e q ∈ e.target := e.map_source hq
  obtain ⟨r,hr,hs⟩ := Metric.isOpen_iff.mp e.open_target (e q) hp
  let p : Plane := ((e q).1+r/2,(e q).2)
  have hpd : dist p (e q) < r := by
    rw [dist_eq_norm]
    change ‖((e q).1+r/2-(e q).1,(e q).2-(e q).2)‖ < r
    simp only [add_sub_cancel_left,sub_self,Prod.norm_def,norm_zero,Real.norm_eq_abs,
      abs_of_pos (half_pos hr),max_eq_left (half_pos hr).le]
    linarith
  have hpt : p ∈ e.target := hs hpd
  let q' := e.symm p
  have hne : q ≠ q' := by
    intro he
    have hh : e q = p := by rw [he]; exact e.right_inv hpt
    have hx := congrArg Prod.fst hh
    change (e q).1 = (e q).1+r/2 at hx
    linarith
  obtain ⟨b,_,hb⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := P) q).mem_iff.mp
    (isClosed_singleton.isOpen_compl.mem_nhds hne)
  let v := ThinPartAmbientSmoothScalar.smoothH1 Γ h ha C b b.contMDiff b.hasCompactSupport
  let u := ThinPartAmbientCentering.center C ha v
  refine ⟨u,?_,(meanZero_iff _).mpr (ThinPartAmbientCentering.center_mean_zero C ha v)⟩
  intro hz
  have hv : ∀ᵐ x ∂ThinPartAmbientVolume.metricVolume Γ h, value C ha v x = b x :=
    (ThinPartAmbientWeakTests.compact_memLp Γ h ha b b.contMDiff.continuous b.hasCompactSupport).coeFn_toLp
  have hae : (fun x => b x-ThinPartAmbientCentering.mean C ha v) =ᵐ[ThinPartAmbientVolume.metricVolume Γ h]
      (fun _ => 0) := by
    filter_upwards [ThinPartAmbientCentering.center_value_ae C ha v,hv,
      Lp.coeFn_zero ℝ 2 (ThinPartAmbientVolume.metricVolume Γ h)] with x hx hvx hx0
    change value C ha u x = _ at hx
    rw [hz,hx0,hvx] at hx
    exact hx.symm
  have he := (Continuous.ae_eq_iff_eq (ThinPartAmbientVolume.metricVolume Γ h)
    (b.contMDiff.continuous.sub continuous_const) continuous_const).mp hae
  have h1 := congrFun he q
  have h0 := congrFun he q'
  have hb0 : b q' = 0 := image_eq_zero_of_notMem_tsupport (fun hn => hb hn (by simp))
  change b q-ThinPartAmbientCentering.mean C ha v = 0 at h1
  change b q'-ThinPartAmbientCentering.mean C ha v = 0 at h0
  rw [b.eq_one] at h1
  rw [hb0] at h0
  linarith

include C ha in
theorem meanZero_nontrivial : Nontrivial (meanZero (h := h)) := by
  obtain ⟨u,hu,hm⟩ := nonzero_meanZero C ha
  exact ⟨⟨⟨value C ha u,hm⟩,0,fun he => hu (congrArg Subtype.val he)⟩⟩

/-- The derived Poincare gap forces a strict resolvent contraction on the full mean-zero space. -/
theorem meanResolvent_norm_lt_one [CompactSpace (Ambient Γ)] : ‖meanResolvent C ha‖ < 1 := by
  obtain ⟨c,hc,hb⟩ := ThinPartAmbientPoincare.poincare C ha
  have hcp : 0 < 1+c := by linarith
  have hn : ‖meanResolvent C ha‖ ≤ (1+c)⁻¹ := by
    apply ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr hcp.le)
    intro f
    have hm := (meanZero_iff f.val).mp f.property
    have he := hb (solve C ha f.val) (resolvent_mean_zero C ha f.val hm)
    have hw := solve_energy C ha f.val
    have hi := real_inner_le_norm f.val (resolvent C ha f.val)
    change ‖resolvent C ha f.val‖ ≤ (1+c)⁻¹*‖f.val‖
    rw [← div_eq_inv_mul,le_div_iff₀ hcp]
    by_cases hz : ‖resolvent C ha f.val‖ = 0
    · simp [hz]
    · have hp := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz)
      rw [resolvent_apply] at hi hw ⊢ hp
      nlinarith
  exact hn.trans_lt (by rw [inv_lt_one₀ hcp]; linarith)

theorem meanResolvent_norm_pos : 0 < ‖meanResolvent C ha‖ := by
  obtain ⟨u,hu,hm⟩ := nonzero_meanZero C ha
  have hf : (⟨value C ha u,hm⟩ : meanZero (h := h)) ≠ 0 := fun he => hu (congrArg Subtype.val he)
  let f : meanZero (h := h) := ⟨value C ha u,hm⟩
  have hTf : meanResolvent C ha f ≠ 0 := by
    intro hz
    apply hf
    exact meanResolvent_injective C ha (hz.trans (map_zero (meanResolvent C ha)).symm)
  have hp : 0 < ‖meanResolvent C ha f‖ := norm_pos_iff.mpr hTf
  have hb := (meanResolvent C ha).le_opNorm f
  by_contra! hn
  exact (not_le_of_gt hp) (hb.trans (mul_nonpos_of_nonpos_of_nonneg hn (norm_nonneg f)))

/-- A positive compact self-adjoint operator attains its norm at a genuine eigenvector. -/
theorem positive_compact_norm_eigenvector {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [Nontrivial E]
    (T : E →L[ℝ] E) (hs : T.IsSymmetric) (hc : IsCompactOperator T)
    (hp : ∀ x, 0 ≤ inner ℝ (T x) x) (hn : 0 < ‖T‖) :
    ∃ x : E, x ≠ 0 ∧ T x = ‖T‖ • x := by
  have hspec : ‖T‖ ∈ spectrum ℝ T := by
    by_contra hh
    obtain ⟨ε,hε,hb⟩ := T.rayleighQuotient_le_of_norm_mem_resolventSet
      (by
        change ¬ ¬ (‖T‖ ∈ resolventSet ℝ T) at hh
        simpa using not_not.mp hh)
    have he : ‖T‖ ≤ ‖T‖-ε := by
      conv_lhs => rw [T.norm_eq_iSup_rayleighQuotient hs]
      apply ciSup_le
      intro x
      have hpq : 0 ≤ T.rayleighQuotient x := by
        exact div_nonneg (hp x) (sq_nonneg _)
      rw [abs_of_nonneg hpq]
      exact hb x
    linarith
  obtain ⟨x,hx,hxz⟩ := ((hc.hasEigenvalue_iff_mem_spectrum (ne_of_gt hn)).mpr hspec).exists_hasEigenvector
  exact ⟨x,hxz,Module.End.mem_eigenspace_iff.mp hx⟩

/-- The actual compact mean-zero resolvent has an attained eigenvalue strictly between zero and one. -/
theorem first_resolvent_eigenvector [CompactSpace (Ambient Γ)] :
    ∃ f : meanZero (h := h), f ≠ 0 ∧
      meanResolvent C ha f = ‖meanResolvent C ha‖ • f ∧
      0 < ‖meanResolvent C ha‖ ∧ ‖meanResolvent C ha‖ < 1 := by
  letI := meanZero_nontrivial C ha
  obtain ⟨f,hf,he⟩ := positive_compact_norm_eigenvector (meanResolvent C ha)
    (meanResolvent_symmetric C ha) (meanResolvent_compact C ha)
    (fun f => by rw [meanResolvent_positive]; positivity) (meanResolvent_norm_pos C ha)
  exact ⟨f,hf,he,meanResolvent_norm_pos C ha,meanResolvent_norm_lt_one C ha⟩

/-- Resolvent eigenvectors enter the actual stronger operator domain by its exact range law. -/
theorem eigenvector_operator (μ : ℝ) (hμ : μ ≠ 0) (f : meanZero (h := h))
    (he : meanResolvent C ha f = μ • f) :
    ∃ hf : f.val ∈ ThinPartAmbientOperator.operatorDomain C ha,
      ThinPartAmbientOperator.laplace C ha ⟨f.val,hf⟩ = (μ⁻¹-1) • f.val := by
  have hr : resolvent C ha (μ⁻¹ • f.val) = f.val := by
    rw [map_smul,← meanResolvent_value,congrArg Subtype.val he]
    simp only [Submodule.coe_smul_of_tower,smul_smul,inv_mul_cancel₀ hμ,one_smul]
  let hf : f.val ∈ ThinPartAmbientOperator.operatorDomain C ha := ⟨μ⁻¹ • f.val,hr⟩
  refine ⟨hf,?_⟩
  have hl : ThinPartAmbientOperator.load C ha ⟨f.val,hf⟩ = μ⁻¹ • f.val :=
    ThinPartAmbientSmoothScalar.resolvent_injective Γ h ha C
      ((ThinPartAmbientOperator.resolvent_load C ha _).trans hr.symm)
  rw [ThinPartAmbientOperator.laplace_apply,hl,sub_smul,one_smul]

/-- The norm eigenvalue gives the sharp lower bound on the entire actual H1 form domain. -/
theorem sharp_form_bound (u : ScalarH1 C ha) (hm : value C ha u ∈ meanZero (h := h)) :
    (‖meanResolvent C ha‖⁻¹-1)*‖value C ha u‖^2 ≤ dirichlet C ha u u := by
  let f : meanZero (h := h) := ⟨value C ha u,hm⟩
  let μ := ‖meanResolvent C ha‖
  have hμ : 0 < μ := meanResolvent_norm_pos C ha
  have hs : ‖solve C ha f.val‖^2 ≤ μ*‖f.val‖^2 := by
    rw [← resolvent_positive]
    have hh := (real_inner_le_norm (resolvent C ha f.val) f.val).trans
      (mul_le_mul_of_nonneg_right ((meanResolvent C ha).le_opNorm f) (norm_nonneg f.val))
    change inner ℝ (resolvent C ha f.val) f.val ≤ μ*‖f.val‖*‖f.val‖ at hh
    nlinarith
  have hi : inner ℝ (solve C ha f.val) u = ‖value C ha u‖^2 := by
    have hh := solve_weak C ha f.val u
    rw [dirichlet] at hh
    change inner ℝ (value C ha (solve C ha f.val)) (value C ha u)+
      (inner ℝ (solve C ha f.val) u-inner ℝ (value C ha (solve C ha f.val)) (value C ha u)) = _ at hh
    have hh' : inner ℝ f.val (value C ha u) = ‖value C ha u‖^2 := real_inner_self_eq_norm_sq _
    linarith
  have hc := abs_real_inner_le_norm (solve C ha f.val) u
  rw [hi,abs_of_nonneg (sq_nonneg _)] at hc
  have hsq : (‖value C ha u‖^2)^2 ≤ ‖solve C ha f.val‖^2*‖u‖^2 := by
    nlinarith [sq_nonneg (‖solve C ha f.val‖*‖u‖-‖value C ha u‖^2)]
  have he := ThinPartAmbientPoincare.energy_norm C ha u
  change ‖solve C ha f.val‖^2 ≤ μ*‖value C ha u‖^2 at hs
  by_cases hz : ‖value C ha u‖ = 0
  · rw [hz,zero_pow (by norm_num : 2 ≠ 0),mul_zero]
    exact dirichlet_nonneg C ha u
  · have hp : 0 < ‖value C ha u‖^2 := sq_pos_of_ne_zero hz
    have hprod := mul_le_mul_of_nonneg_right hs (sq_nonneg ‖u‖)
    have hmass : ‖value C ha u‖^2 ≤ μ*‖u‖^2 := by nlinarith
    have hdiv : μ⁻¹*‖value C ha u‖^2 ≤ ‖u‖^2 := by
      rw [← div_eq_inv_mul,div_le_iff₀ hμ]
      nlinarith
    change (μ⁻¹-1)*‖value C ha u‖^2 ≤ _
    nlinarith

/-- An attained positive eigenvalue and the full all-mean-zero H1 variational inequality. -/
theorem first_positive [CompactSpace (Ambient Γ)] :
    ∃ (lambda : ℝ) (u : ScalarH1 C ha), 0 < lambda ∧ value C ha u ≠ 0 ∧
      value C ha u ∈ meanZero (h := h) ∧
      dirichlet C ha u u = lambda*‖value C ha u‖^2 ∧
      (∀ v : ScalarH1 C ha, dirichlet C ha u v = inner ℝ (lambda • value C ha u) (value C ha v)) ∧
      (∀ v : ScalarH1 C ha, value C ha v ∈ meanZero (h := h) →
        lambda*‖value C ha v‖^2 ≤ dirichlet C ha v v) := by
  obtain ⟨f,hf,he,hμ,hμ1⟩ := first_resolvent_eigenvector C ha
  obtain ⟨hd,hD⟩ := eigenvector_operator C ha _ (ne_of_gt hμ) f he
  let w : ThinPartAmbientOperator.operatorDomain C ha := ⟨f.val,hd⟩
  let u := ThinPartAmbientOperator.h1Lift C ha w
  have hu : value C ha u = f.val := ThinPartAmbientOperator.h1Lift_value C ha w
  have hlambda : 0 < ‖meanResolvent C ha‖⁻¹-1 := by rw [sub_pos,one_lt_inv₀ hμ]; exact hμ1
  have hw (v : ScalarH1 C ha) : dirichlet C ha u v =
      inner ℝ ((‖meanResolvent C ha‖⁻¹-1) • value C ha u) (value C ha v) := by
    rw [ThinPartAmbientOperator.laplace_weak,hD,hu]
  refine ⟨_,u,hlambda,fun hz => hf (Subtype.ext (hu.symm.trans hz)),hu.symm ▸ f.property,?_,hw,?_⟩
  · rw [hw,real_inner_smul_left,real_inner_self_eq_norm_sq]
  · intro v hv
    exact sharp_form_bound C ha v hv

/-- Nonzero resolvent eigenspaces have their genuine finite multiplicities. -/
theorem finite_eigenspace [CompactSpace (Ambient Γ)] (μ : ℝ) (hμ : μ ≠ 0) :
    FiniteDimensional ℝ (Module.End.eigenspace (meanResolvent C ha).toLinearMap μ) :=
  ContinuousLinearMap.finite_dimensional_eigenspace (meanResolvent_compact C ha) μ hμ

/-- Both eigenvalue directions preserve the identical actual L2 vector and its stronger domain. -/
theorem eigenvector_operator_iff (μ : ℝ) (hμ : μ ≠ 0) (f : meanZero (h := h)) :
    meanResolvent C ha f = μ • f ↔
      ∃ hf : f.val ∈ ThinPartAmbientOperator.operatorDomain C ha,
        ThinPartAmbientOperator.laplace C ha ⟨f.val,hf⟩ = (μ⁻¹-1) • f.val := by
  constructor
  · exact eigenvector_operator C ha μ hμ f
  · rintro ⟨hf,hD⟩
    have hh := ThinPartAmbientOperator.resolvent_shifted C ha ⟨f.val,hf⟩
    have hsum : (μ⁻¹-1) • f.val+f.val = μ⁻¹ • f.val := by
      rw [sub_smul,one_smul,sub_add_cancel]
    rw [hD,hsum,map_smul] at hh
    have hm := congrArg (fun x : ThinPartAmbientWeakGraph.Scalar Γ h => μ • x) hh
    simp only [smul_smul,mul_inv_cancel₀ hμ,one_smul] at hm
    exact Subtype.ext hm

/-- The actual compact native source has a positive attained full-domain variational minimum. -/
theorem source_first_positive (Λ : Subgroup SL(2,ℝ)) [DiscreteTopology Λ] [IsMulTorsionFree Λ]
    [CompactSpace (Ambient (ThinPartUniformizingAction.nativeGroup Λ))]
    (A : ThinPartAmbientL2.Cover (ThinPartUniformizingAction.nativeGroup Λ)
      (ThinPartUniformizingAction.nativeGroup_localDisjoint Λ)) :
    ∃ (lambda : ℝ) (u : ScalarH1 A (ThinPartUniformizingAction.nativeGroup_analytic Λ)),
      0 < lambda ∧ value A (ThinPartUniformizingAction.nativeGroup_analytic Λ) u ≠ 0 ∧
      (∫ q, value A (ThinPartUniformizingAction.nativeGroup_analytic Λ) u q
        ∂ThinPartAmbientVolume.metricVolume _ (ThinPartUniformizingAction.nativeGroup_localDisjoint Λ)) = 0 ∧
      (∀ v : ScalarH1 A (ThinPartUniformizingAction.nativeGroup_analytic Λ),
        dirichlet A (ThinPartUniformizingAction.nativeGroup_analytic Λ) u v =
          inner ℝ (lambda • value A (ThinPartUniformizingAction.nativeGroup_analytic Λ) u)
            (value A (ThinPartUniformizingAction.nativeGroup_analytic Λ) v)) ∧
      (∀ v : ScalarH1 A (ThinPartUniformizingAction.nativeGroup_analytic Λ),
        (∫ q, value A (ThinPartUniformizingAction.nativeGroup_analytic Λ) v q
          ∂ThinPartAmbientVolume.metricVolume _ (ThinPartUniformizingAction.nativeGroup_localDisjoint Λ)) = 0 →
        lambda*‖value A (ThinPartUniformizingAction.nativeGroup_analytic Λ) v‖^2 ≤
          dirichlet A (ThinPartUniformizingAction.nativeGroup_analytic Λ) v v) := by
  letI := ThinPartUniformizingAction.finite_volume (ThinPartUniformizingAction.nativeGroup Λ)
    (ThinPartUniformizingAction.nativeGroup_localDisjoint Λ) (ThinPartUniformizingAction.nativeGroup_analytic Λ)
  obtain ⟨lambda,u,hl,hu,hm,he,hw,hb⟩ := first_positive A (ThinPartUniformizingAction.nativeGroup_analytic Λ)
  exact ⟨lambda,u,hl,hu,(meanZero_iff _).mp hm,hw,fun v hv => hb v ((meanZero_iff _).mpr hv)⟩

/-- The attained actual first-positive value satisfies thin exclusion without an assumed spectral principle. -/
theorem source_rectifiable_first_positive_thin (Λ : Subgroup SL(2,ℝ))
    [DiscreteTopology Λ] [IsMulTorsionFree Λ]
    [CompactSpace (Ambient (ThinPartUniformizingAction.nativeGroup Λ))]
    (A : ThinPartAmbientL2.Cover (ThinPartUniformizingAction.nativeGroup Λ)
      (ThinPartUniformizingAction.nativeGroup_localDisjoint Λ))
    (hsys : ThinPartAmbientLengthMetric.rectifiableSystole (ThinPartUniformizingAction.nativeGroup Λ)
      (ThinPartUniformizingAction.nativeGroup_localDisjoint Λ) (ThinPartUniformizingAction.nativeGroup_analytic Λ)
        ≤ ENNReal.ofReal (31/20))
    (harea : (ThinPartAmbientVolume.metricVolume (ThinPartUniformizingAction.nativeGroup Λ)
      (ThinPartUniformizingAction.nativeGroup_localDisjoint Λ)).real univ = 4*Real.pi) :
    ∃ (lambda : ℝ) (u : ScalarH1 A (ThinPartUniformizingAction.nativeGroup_analytic Λ)),
      0 < lambda ∧ lambda < 3823719/1000000 ∧
      value A (ThinPartUniformizingAction.nativeGroup_analytic Λ) u ≠ 0 ∧
      (∫ q, value A (ThinPartUniformizingAction.nativeGroup_analytic Λ) u q
        ∂ThinPartAmbientVolume.metricVolume _ (ThinPartUniformizingAction.nativeGroup_localDisjoint Λ)) = 0 ∧
      (∀ v : ScalarH1 A (ThinPartUniformizingAction.nativeGroup_analytic Λ),
        dirichlet A (ThinPartUniformizingAction.nativeGroup_analytic Λ) u v =
          inner ℝ (lambda • value A (ThinPartUniformizingAction.nativeGroup_analytic Λ) u)
            (value A (ThinPartUniformizingAction.nativeGroup_analytic Λ) v)) ∧
      (∀ v : ScalarH1 A (ThinPartUniformizingAction.nativeGroup_analytic Λ),
        (∫ q, value A (ThinPartUniformizingAction.nativeGroup_analytic Λ) v q
          ∂ThinPartAmbientVolume.metricVolume _ (ThinPartUniformizingAction.nativeGroup_localDisjoint Λ)) = 0 →
        lambda*‖value A (ThinPartUniformizingAction.nativeGroup_analytic Λ) v‖^2 ≤
          dirichlet A (ThinPartUniformizingAction.nativeGroup_analytic Λ) v v) := by
  obtain ⟨lambda,u,hl,hu,hm,hw,hb⟩ := source_first_positive Λ A
  have ht : lambda < 3823719/1000000 := by
    apply ThinPartAmbientLengthMetric.source_rectifiable_thin_endpoint Λ A hsys harea lambda hl.le
    letI := chartedSpace (ThinPartUniformizingAction.nativeGroup Λ) (ThinPartUniformizingAction.nativeGroup_localDisjoint Λ)
    letI := analytic_manifold (ThinPartUniformizingAction.nativeGroup Λ) (ThinPartUniformizingAction.nativeGroup_localDisjoint Λ)
      (ThinPartUniformizingAction.nativeGroup_analytic Λ)
    letI : RiemannianBundle (fun q : Ambient (ThinPartUniformizingAction.nativeGroup Λ) => TangentSpace P q) :=
      ThinPartAmbientMetric.bundle _ (ThinPartUniformizingAction.nativeGroup_localDisjoint Λ)
        (ThinPartUniformizingAction.nativeGroup_analytic Λ)
    intro v hv
    simpa only [dirichlet_self] using hb v hv
  exact ⟨lambda,u,hl,ht,hu,hm,hw,hb⟩

end Bolza.ThinPartAmbientFirstEigenvalue
