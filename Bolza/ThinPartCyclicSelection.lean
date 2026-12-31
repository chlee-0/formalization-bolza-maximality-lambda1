/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThinPartRotationTriple

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Bolza.ThinPartCyclicSelection
open Set Topology
open scoped InnerProductSpace
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (R : H →L[ℝ] H)

def orbitSpan (x : H) : Submodule ℝ H := Submodule.span ℝ (Set.range (fun n : ℕ => R^[n] x))
def cyclic (x : H) : Submodule ℝ H := (orbitSpan R x)ᗮᗮ

theorem orbit_mem (x : H) (n : ℕ) : R^[n] x ∈ orbitSpan R x := Submodule.subset_span ⟨n,rfl⟩
theorem self_mem (x : H) : x ∈ cyclic R x :=
  Submodule.le_orthogonal_orthogonal _ (orbit_mem R x 0)

theorem orbit_invariant (x : H) {y : H} (hy : y ∈ orbitSpan R x) : R y ∈ orbitSpan R x := by
  have hh : orbitSpan R x ≤ (orbitSpan R x).comap R.toLinearMap := by
    apply Submodule.span_le.mpr
    rintro y ⟨n,rfl⟩
    change R (R^[n] x) ∈ orbitSpan R x
    simpa only [Function.iterate_succ_apply'] using orbit_mem R x (n+1)
  exact hh hy

/-- Symmetry preserves the orthogonal complement of every genuine invariant subspace. -/
theorem orthogonal_invariant (hs : R.IsSymmetric) (K : Submodule ℝ H)
    (hK : ∀ y ∈ K,R y ∈ K) {y : H} (hy : y ∈ Kᗮ) : R y ∈ Kᗮ := by
  intro z hz
  exact (hs z y).symm.trans (hy _ (hK z hz))

theorem cyclic_invariant (hs : R.IsSymmetric) (x : H) {y : H} (hy : y ∈ cyclic R x) :
    R y ∈ cyclic R x :=
  orthogonal_invariant R hs _ (fun z hz => orthogonal_invariant R hs _ (fun v hv => orbit_invariant R x hv) hz) hy

/-- An eigenvector in the closed cyclic subspace cannot be orthogonal to its generator. -/
theorem cyclic_pairing_ne_zero (hs : R.IsSymmetric) (x y : H) (mu : ℝ)
    (hy : y ∈ cyclic R x) (he : R y=mu • y) (hn : y≠0) : inner ℝ y x≠0 := by
  intro hz
  have ho : y ∈ (orbitSpan R x)ᗮ := by
    have hiter : ∀ n : ℕ,inner ℝ (R^[n] x) y=0 := by
      intro n
      induction n with
      | zero => simpa [real_inner_comm] using hz
      | succ n ih =>
        rw [Function.iterate_succ_apply']
        exact (hs _ y).trans (by change inner ℝ (R^[n] x) (R y)=0; rw [he,real_inner_smul_right,ih,mul_zero])
    have hk : orbitSpan R x ≤ (ℝ ∙ y)ᗮ := by
      apply Submodule.span_le.mpr
      rintro z ⟨n,rfl⟩
      exact Submodule.mem_orthogonal_singleton_iff_inner_left.mpr (hiter n)
    intro z hz
    exact ((ℝ ∙ y).mem_orthogonal' z).mp (hk hz) y (Submodule.mem_span_singleton_self y)
  have hh := hy y ho
  exact hn (inner_self_eq_zero.mp hh)

/-- Norm attainment on the actual closed cyclic restriction selects an eigenvector
that has nonzero pairing with the trial. No eigenbasis or spectral support is supplied. -/
theorem select (hs : R.IsSymmetric) (hc : IsCompactOperator R)
    (hp : ∀ y,0≤ inner ℝ (R y) y) (hi : Function.Injective R) (x : H) (hx : x≠0) :
    ∃ mu : ℝ,0<mu ∧ mu≤‖R‖ ∧ inner ℝ (R x) x≤mu*‖x‖^2 ∧
      ∃ y : H,R y=mu • y ∧ inner ℝ y x≠0 := by
  let K := cyclic R x
  letI : CompleteSpace K := (Submodule.isClosed_orthogonal _).isComplete.completeSpace_coe
  let u : K := ⟨x,self_mem R x⟩
  let S := R.restrict (fun y hy => cyclic_invariant R hs x hy)
  have hu : u≠0 := fun he => hx (congrArg Subtype.val he)
  letI : Nontrivial K := nontrivial_of_ne u 0 hu
  have hsS : S.IsSymmetric := hs.restrict_invariant (fun y hy => cyclic_invariant R hs x hy)
  have hcS : IsCompactOperator S := hc.restrict' (fun y hy => cyclic_invariant R hs x hy)
  have hpS (y : K) : 0≤ inner ℝ (S y) y := hp y.val
  have hSu : S u ≠ 0 := by
    intro hz
    exact hu (Subtype.ext (hi ((congrArg Subtype.val hz).trans (map_zero R).symm)))
  have hS : 0<‖S‖ := by
    have hp : 0 < ‖S u‖ := norm_pos_iff.mpr hSu
    have hb := S.le_opNorm u
    by_contra! hn
    exact (not_le_of_gt hp) (hb.trans (mul_nonpos_of_nonpos_of_nonneg hn (norm_nonneg u)))
  obtain ⟨y,hy,he⟩ := ThinPartAmbientFirstEigenvalue.positive_compact_norm_eigenvector S hsS hcS hpS hS
  have hb : ‖S‖≤‖R‖ := by
    apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg R)
    intro z
    exact R.le_opNorm z.val
  have he' : R y.val=‖S‖ • y.val := congrArg Subtype.val he
  refine ⟨‖S‖,hS,hb,?_,y.val,he',?_⟩
  · have hh := (real_inner_le_norm (S u) u).trans
      (mul_le_mul_of_nonneg_right (S.le_opNorm u) (norm_nonneg u))
    change inner ℝ (R x) x≤‖S‖*‖x‖*‖x‖ at hh
    nlinarith
  · exact cyclic_pairing_ne_zero R hs x y.val ‖S‖ y.property he'
      (fun hz => hy (Subtype.ext hz))

/-- A positive resolvent controls the inverse-domain pairing without a second
operator application or a square-root construction. -/
theorem inverse_cauchy (hs : R.IsSymmetric) (hp : ∀ y,0≤ inner ℝ (R y) y)
    (x f : H) (hf : R f=x) (ha : 0< inner ℝ x f) :
    (‖x‖^2)^2≤ inner ℝ x f*inner ℝ (R x) x := by
  let a := inner ℝ x f
  let b := inner ℝ (R x) x
  let m := ‖x‖^2
  have he : inner ℝ (R (a • x-m • f)) (a • x-m • f)=a*(a*b-m^2) := by
    simp only [map_sub,map_smul,inner_sub_left,inner_sub_right,real_inner_smul_left,real_inner_smul_right]
    have hh : inner ℝ (R x) f=‖x‖^2 := (hs x f).trans (by change inner ℝ x (R f)=‖x‖^2; rw [hf,real_inner_self_eq_norm_sq])
    rw [hh,hf,real_inner_self_eq_norm_sq]
    dsimp [a,b,m]
    ring
  have hh := hp (a • x-m • f)
  rw [he] at hh
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hh ha)

/-- The inverse-domain Rayleigh cutoff selects an actual overlapping eigenvector
of the compact positive resolvent at an inverse-shift value below that cutoff. -/
theorem inverse_cutoff (hs : R.IsSymmetric) (hc : IsCompactOperator R)
    (hp : ∀ y,0≤ inner ℝ (R y) y) (hi : Function.Injective R) (hR : ‖R‖<1)
    (x f : H) (hx : x≠0) (hf : R f=x) (ha : 0< inner ℝ x f)
    (nu : ℝ) (hn : inner ℝ x f<(nu+1)*‖x‖^2) :
    ∃ mu : ℝ,0<mu ∧ mu<1 ∧ 0<mu⁻¹-1 ∧ mu⁻¹-1<nu ∧
      ∃ y : H,R y=mu • y ∧ inner ℝ y x≠0 := by
  obtain ⟨mu,hm,hb,hq,y,he,hy⟩ := select R hs hc hp hi x hx
  have hm1 : mu<1 := hb.trans_lt hR
  have mass : 0<‖x‖^2 := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hx)
  have hcs := inverse_cauchy R hs hp x f hf ha
  have hprod := mul_le_mul_of_nonneg_left hq ha.le
  have hmass : ‖x‖^2≤ inner ℝ x f*mu := by nlinarith
  have hnu : 0<nu+1 := by nlinarith
  have hlt : 1<(nu+1)*mu := by nlinarith
  refine ⟨mu,hm,hm1,?_,?_,y,he,hy⟩
  · have hh := (one_lt_inv₀ hm).mpr hm1
    linarith
  · have hh : mu⁻¹<nu+1 := by
      have hi := mul_inv_cancel₀ (ne_of_gt hm)
      exact (mul_lt_mul_iff_right₀ hm).mp (by nlinarith)
    linarith
/-- A nonzero real scalar resolvent selects its genuine positive inverse-shift
mode below the strict trial cutoff, with actual nonzero trial pairing. -/
theorem real_model : ∃ mu : ℝ,0<mu ∧ mu<1 ∧ 0<mu⁻¹-1 ∧ mu⁻¹-1<2 ∧
    ∃ y : ℝ,(1/2:ℝ)*y=mu*y ∧ y≠0 := by
  let R : ℝ →L[ℝ] ℝ := (1/2:ℝ) • ContinuousLinearMap.id ℝ ℝ
  have hs : R.IsSymmetric := by intro a b; simp [R,real_inner_comm,mul_comm,mul_left_comm,mul_assoc]
  have hp (y : ℝ) : 0 ≤ inner ℝ (R y) y := by
    change 0 ≤ inner ℝ ((1 / 2 : ℝ) • y) y
    rw [real_inner_smul_left, real_inner_self_eq_norm_sq]
    positivity
  have hi : Function.Injective R := by intro a b he; change (1/2:ℝ)*a=1/2*b at he; linarith
  have hn : ‖R‖<1 := by dsimp [R]; rw [norm_smul]; norm_num
  obtain ⟨mu,hm,hb,hl,hnu,y,he,hy⟩ := inverse_cutoff R hs (isCompactOperator_of_locallyCompactSpace_dom R) hp hi hn
    1 2 (by norm_num) (by norm_num [R]) (by norm_num) 2 (by norm_num)
  exact ⟨mu,hm,hb,hl,hnu,y,he,by simpa using hy⟩

section Native
open MeasureTheory
open scoped ENNReal UpperHalfPlane
open ThinPartEmbeddedCollar ThinPartAmbientCharts
variable {Γ : Subgroup (ℍ ≃ᵢ ℍ)} {h : LocalDisjoint Γ}
    (C : ThinPartAmbientL2.Cover Γ h) (ha : AnalyticAction Γ)
    [IsFiniteMeasure (ThinPartAmbientVolume.metricVolume Γ h)] [CompactSpace (Ambient Γ)]

/-- A genuine mean-zero operator-domain Rayleigh cutoff selects an actual positive
Laplace eigenvector with nonzero trial overlap. -/
theorem native_cutoff (u : ThinPartAmbientOperator.operatorDomain C ha)
    (hm : u.val ∈ ThinPartAmbientFirstEigenvalue.meanZero (h := h)) (hu : u.val≠0)
    (nu : ℝ) (hq : inner ℝ (ThinPartAmbientOperator.laplace C ha u) u.val<nu*‖u.val‖^2) :
    ∃ lambda : ℝ,0<lambda ∧ lambda<nu ∧
      ∃ y : ThinPartAmbientWeakGraph.Scalar Γ h,
        y ∈ ThinPartAmbientEigenspaces.eigenspace C ha lambda ∧ inner ℝ y u.val≠0 := by
  let x : ThinPartAmbientFirstEigenvalue.meanZero (h := h) := ⟨u.val,hm⟩
  have hfm : ThinPartAmbientOperator.load C ha u ∈ ThinPartAmbientFirstEigenvalue.meanZero (h := h) := by
    rw [ThinPartAmbientFirstEigenvalue.meanZero_iff]
    have he := ThinPartAmbientResolvent.resolvent_integral C ha (ThinPartAmbientOperator.load C ha u)
    rw [ThinPartAmbientOperator.resolvent_load] at he
    exact he.symm.trans ((ThinPartAmbientFirstEigenvalue.meanZero_iff _).mp hm)
  let f : ThinPartAmbientFirstEigenvalue.meanZero (h := h) := ⟨ThinPartAmbientOperator.load C ha u,hfm⟩
  have hf : ThinPartAmbientFirstEigenvalue.meanResolvent C ha f=x :=
    Subtype.ext (ThinPartAmbientOperator.resolvent_load C ha u)
  have hi : inner ℝ x f=inner ℝ (ThinPartAmbientOperator.laplace C ha u) u.val+‖u.val‖^2 := by
    change inner ℝ u.val (ThinPartAmbientOperator.load C ha u)=_
    rw [ThinPartAmbientOperator.laplace_apply,inner_sub_left,real_inner_self_eq_norm_sq,real_inner_comm u.val]
    ring
  have hp : 0< inner ℝ x f := by
    rw [hi]
    have he := ThinPartAmbientOperator.laplace_nonneg C ha u
    have hs : 0<‖u.val‖^2 := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hu)
    linarith
  have hnu : inner ℝ x f<(nu+1)*‖x‖^2 := by rw [hi]; change _<(nu+1)*‖u.val‖^2; nlinarith
  obtain ⟨mu,hmu,_,hl,hn,y,he,hy⟩ := inverse_cutoff _
    (ThinPartAmbientFirstEigenvalue.meanResolvent_symmetric C ha)
    (ThinPartAmbientFirstEigenvalue.meanResolvent_compact C ha)
    (fun z => by rw [ThinPartAmbientFirstEigenvalue.meanResolvent_positive]; positivity)
    (ThinPartAmbientFirstEigenvalue.meanResolvent_injective C ha)
    (ThinPartAmbientFirstEigenvalue.meanResolvent_norm_lt_one C ha)
    x f (fun hz => hu (congrArg Subtype.val hz)) hf hp nu hnu
  obtain ⟨hd,hdv⟩ := ThinPartAmbientFirstEigenvalue.eigenvector_operator C ha mu (ne_of_gt hmu) y he
  exact ⟨mu⁻¹-1,hl,hn,y.val,(ThinPartAmbientEigenspaces.eigenspace_iff C ha _ _).mpr ⟨hd,hdv⟩,hy⟩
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
local notation "E" => (fun l : ℝ => ThinPartSourceOperator.eigenspace Γ h pr e ep sm hg A l)

set_option maxHeartbeats 800000 in
/-- Low-mode selection transports through the actual complete original operator,
including its domain and literal unnormalized mean. -/
theorem source_cutoff [CompactSpace M]
    (u : ThinPartSourceOperator.operatorDomain Γ h pr e ep sm hg A)
    (hm : (∫ y,u.val y ∂μ)=0) (hu : u.val≠0) (nu : ℝ)
    (hq : inner ℝ (ThinPartSourceOperator.laplace Γ h pr e ep sm hg A u) u.val<nu*‖u.val‖^2) :
    ∃ lambda : ℝ,0<lambda ∧ lambda<nu ∧
      ∃ y : Lp ℝ 2 μ,y ∈ E lambda ∧ inner ℝ y u.val≠0 := by
  letI : CompactSpace (Ambient Γ) := e.symm.compactSpace
  letI := ThinPartUniformizingAction.finite_volume Γ h ha
  let v := ThinPartSourceOperator.domainIsometry Γ h pr e ep sm hg A u
  have hmean : v.val ∈ ThinPartAmbientFirstEigenvalue.meanZero (h := h) := by
    rw [ThinPartAmbientFirstEigenvalue.meanZero_iff,ThinPartSourceOperator.domainIsometry_value,
      ThinPartSourceThin.integral_pull Γ h pr e ep sm hg]
    exact hm
  have hv : v.val≠0 := by
    rw [ThinPartSourceOperator.domainIsometry_value]
    exact fun hz => hu ((U).injective (hz.trans (map_zero U).symm))
  have hqv : inner ℝ (ThinPartAmbientOperator.laplace A ha v) v.val<nu*‖v.val‖^2 := by
    rw [ThinPartSourceOperator.domainIsometry_value,← ThinPartSourceOperator.laplace_intertwine,
      (U).inner_map_map,(U).norm_map]
    exact hq
  obtain ⟨lambda,hl,hn,y,he,hy⟩ := native_cutoff A ha v hmean hv nu hqv
  refine ⟨lambda,hl,hn,(U).symm y,?_,?_⟩
  · change U ((U).symm y) ∈ ThinPartAmbientEigenspaces.eigenspace A ha lambda
    simpa only [LinearIsometryEquiv.apply_symm_apply] using he
  · rw [← (U).inner_map_map,LinearIsometryEquiv.apply_symm_apply]
    exact hy

/-- Nonzero overlap with a genuine eigenvector forces the actual orthogonal
projection to be nonzero; no projection nonvanishing premise is supplied. -/
theorem projection_ne_zero (lambda : ℝ) [(E lambda).HasOrthogonalProjection]
    (x y : Lp ℝ 2 μ) (hy : y ∈ E lambda) (hi : inner ℝ y x≠0) :
    (E lambda).starProjection x≠0 := by
  intro hz
  have ho := (E lambda).sub_starProjection_mem_orthogonal x
  rw [hz,sub_zero] at ho
  exact hi (ho y hy)
/-- Aggregate strict Rayleigh control of a finite actual domain family supplies
both a selected low mode and a component with nonzero overlap. -/
theorem source_family_cutoff [CompactSpace M] {ι : Type*} (s : Finset ι)
    (u : ι → ThinPartSourceOperator.operatorDomain Γ h pr e ep sm hg A)
    (hm : ∀ i ∈ s,(∫ y,(u i).val y ∂μ)=0) (nu : ℝ)
    (hq : ThinPartTemple.energy (ThinPartSourceOperator.laplace Γ h pr e ep sm hg A) s u<
      nu*ThinPartTemple.mass (ThinPartSourceOperator.laplace Γ h pr e ep sm hg A) s u) :
    ∃ lambda : ℝ,0<lambda ∧ lambda<nu ∧
      ∃ i ∈ s,∃ y : Lp ℝ 2 μ,y ∈ E lambda ∧ inner ℝ y (u i).val≠0 := by
  have hex : ∃ i ∈ s,inner ℝ (ThinPartSourceOperator.laplace Γ h pr e ep sm hg A (u i)) (u i).val<nu*‖(u i).val‖^2 := by
    by_contra! hn
    have hh := Finset.sum_le_sum hn
    rw [← Finset.mul_sum] at hh
    exact (not_le_of_gt hq) hh
  obtain ⟨i,his,hi⟩ := hex
  have hn : (u i).val≠0 := by intro hz; simp only [hz,inner_zero_right,norm_zero,zero_pow (by norm_num : 2≠0),mul_zero] at hi; exact lt_irrefl _ hi
  obtain ⟨lambda,hl,hb,y,hy,hyu⟩ := source_cutoff Γ h pr e ep sm hg A (u i) (hm i his) hn nu hi
  exact ⟨lambda,hl,hb,i,his,y,hy,hyu⟩

/-- The actual three-generator trial laws and aggregate Rayleigh cutoff derive a
positive low eigenspace of multiplicity at least three. Projection nonvanishing
is proved from the selected overlap, rather than assumed. -/
theorem rotation_family_multiplicity [CompactSpace M]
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
    (hm : ∀ i,(∫ y,(u i).val y ∂μ)=0) (nu : ℝ)
    (hq : ThinPartTemple.energy (ThinPartSourceOperator.laplace Γ h pr e ep sm hg A) Finset.univ u<
      nu*ThinPartTemple.mass (ThinPartSourceOperator.laplace Γ h pr e ep sm hg A) Finset.univ u) :
    ∃ lambda : ℝ,0<lambda ∧ lambda<nu ∧ 3≤Module.finrank ℝ (E lambda) := by
  obtain ⟨lambda,hl,hb,i,_,y,hy,hi⟩ := source_family_cutoff Γ h pr e ep sm hg A Finset.univ u (fun i _ => hm i) nu hq
  letI : FiniteDimensional ℝ (E lambda) := ThinPartSourceOperator.compact_eigenspace_finite Γ h pr e ep sm hg A lambda
  have hn : ThinPartRotationTriple.projected Γ h pr e ep sm hg A B lambda≠0 := by
    intro hz
    have hh := congrArg (fun F : ThinPartRotationTriple.Triple →ₗ[ℝ] Lp ℝ 2 μ => F (ThinPartRotationTriple.axis i)) hz
    have hp := projection_ne_zero Γ h pr e ep sm hg A lambda (u i).val y hy hi
    rw [hu] at hp
    exact hp hh
  exact ⟨lambda,hl,hb,ThinPartRotationTriple.multiplicity_lower Γ h pr e ep sm hg G hG A B hBX hBZ hBC lambda hn⟩

end OriginalSource
end Bolza.ThinPartCyclicSelection
