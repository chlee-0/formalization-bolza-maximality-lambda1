/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThinPartCyclicSelection

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Bolza.ThinPartFourthMinMax
open Set
open scoped InnerProductSpace
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (T : H →ₗ.[ℝ] H) (Z : Submodule ℝ H)

/-- Actual finite domain subspaces with at least four dimensions and a uniform
Rayleigh upper bound. Dimensions count vectors, including eigenvalue multiplicity. -/
def fourthLevels : Set ℝ := {c | ∃ W : Submodule ℝ H,W≤T.domain ∧ W≤Z ∧
  FiniteDimensional ℝ W ∧ 4≤Module.finrank ℝ W ∧
  ∀ u : T.domain,(u : H) ∈ W → inner ℝ (T u) (u : H)≤c*‖(u : H)‖^2}

/-- The fourth variational value on the literal supplied scalar space and entire
operator domain. No eigenvalue enumeration or spectral identification is supplied. -/
def fourthValue : ℝ := sInf (fourthLevels T Z)

theorem levels_bddBelow (hp : ∀ u : T.domain,0≤ inner ℝ (T u) (u : H)) :
    BddBelow (fourthLevels T Z) := by
  refine ⟨0,?_⟩
  rintro c ⟨W,hD,hZ,hf,hd,hc⟩
  letI := hf
  letI : Nontrivial W := Module.nontrivial_of_finrank_pos (R := ℝ) (M := W) (by omega)
  obtain ⟨w,hw⟩ := exists_ne (0 : W)
  have hn : (w : H)≠0 := fun hz => hw (Subtype.ext hz)
  have hm : 0<‖(w : H)‖^2 := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hn)
  have hb := (hp ⟨w.val,hD w.property⟩).trans (hc ⟨w.val,hD w.property⟩ w.property)
  exact (mul_nonneg_iff_of_pos_right hm).mp hb

theorem fourth_le (hp : ∀ u : T.domain,0≤ inner ℝ (T u) (u : H)) {c : ℝ}
    (hc : c ∈ fourthLevels T Z) : fourthValue T Z≤c :=
  csInf_le (levels_bddBelow T Z hp) hc

variable (E : Submodule ℝ H) (hD : E≤T.domain) (hZ : E≤Z)
    (lambda : ℝ) (he : ∀ u : T.domain,(u : H) ∈ E → T u=lambda • (u : H))

include hD hZ he in
/-- Four genuine eigenvectors below a fourth variational cutoff are impossible. -/
theorem eigenspace_rank_le [FiniteDimensional ℝ E]
    (hp : ∀ u : T.domain,0≤ inner ℝ (T u) (u : H)) (nu : ℝ)
    (hnu : nu≤fourthValue T Z) (hl : lambda<nu) : Module.finrank ℝ E≤3 := by
  by_contra! hn
  have hc : lambda ∈ fourthLevels T Z := by
    refine ⟨E,hD,hZ,inferInstance,by omega,?_⟩
    intro u hu
    rw [he u hu,real_inner_smul_left,real_inner_self_eq_norm_sq]
  exact (not_le_of_gt hl) (hnu.trans (fourth_le T Z hp hc))

include he in
/-- The actual orthogonal sum with a domain vector retains exact energy and mass
identities. Only the first operator application is used. -/
theorem orthogonal_split (hs : T.IsFormalAdjoint T) (v : T.domain) (hv : (v : H) ∈ Eᗮ)
    (p : H) (hp : p ∈ E) (r : ℝ) :
    let w : T.domain := ⟨p,hD hp⟩+r • v
    inner ℝ (T w) (w : H)=lambda*‖p‖^2+r^2*inner ℝ (T v) (v : H) ∧
      ‖(w : H)‖^2=‖p‖^2+r^2*‖(v : H)‖^2 := by
  have ho : inner ℝ p (v : H)=0 := hv p hp
  have ho' : inner ℝ (v : H) p=0 := (real_inner_comm _ _).trans ho
  have ht : inner ℝ (T v) p=0 := by
    have hh := hs v ⟨p,hD hp⟩
    rw [he ⟨p,hD hp⟩ hp,real_inner_smul_right] at hh
    change inner ℝ (T v) p=lambda*inner ℝ (v : H) p at hh
    rw [ho',mul_zero] at hh
    exact hh
  dsimp only
  constructor
  · simp only [T.map_add,T.map_smul,Submodule.coe_add,Submodule.coe_smul_of_tower,
      inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,
      he ⟨p,hD hp⟩ hp,real_inner_self_eq_norm_sq,ho,ht]
    ring
  · rw [← real_inner_self_eq_norm_sq]
    simp only [Submodule.coe_add,Submodule.coe_smul_of_tower,inner_add_left,inner_add_right,
      real_inner_smul_left,real_inner_smul_right,real_inner_self_eq_norm_sq,ho,
      ho',norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
    ring

include hD hZ he in
/-- A low vector orthogonal to a three-dimensional eigenspace would create an
actual four-dimensional low Rayleigh subspace. -/
theorem complementary_gap [FiniteDimensional ℝ E]
    (hs : T.IsFormalAdjoint T) (hp : ∀ u : T.domain,0≤ inner ℝ (T u) (u : H))
    (hd : 3≤Module.finrank ℝ E) (nu : ℝ) (hnu : nu≤fourthValue T Z) (hl : lambda<nu)
    (v : T.domain) (hvZ : (v : H) ∈ Z) (hv : (v : H) ∈ Eᗮ) :
    nu*‖(v : H)‖^2≤ inner ℝ (T v) (v : H) := by
  by_contra! hlow
  have hn : (v : H)≠0 := by intro hz; simp [hz] at hlow
  have hm : 0<‖(v : H)‖^2 := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hn)
  let q := inner ℝ (T v) (v : H)/‖(v : H)‖^2
  have hq : q<nu := (div_lt_iff₀ hm).mpr hlow
  have hqe : inner ℝ (T v) (v : H)=q*‖(v : H)‖^2 := by dsimp [q]; field_simp
  let W := E ⊔ ℝ ∙ (v : H)
  have hdis : Disjoint E (ℝ ∙ (v : H)) :=
    Submodule.disjoint_span_singleton.mpr (fun hvE => inner_self_eq_zero.mp (hv _ hvE))
  have hrank : 4≤Module.finrank ℝ W := by
    have hh := Submodule.finrank_sup_add_finrank_inf_eq E (ℝ ∙ (v : H))
    rw [hdis.eq_bot,finrank_bot,add_zero,finrank_span_singleton hn] at hh
    dsimp [W]
    omega
  have hc : max lambda q ∈ fourthLevels T Z := by
    refine ⟨W,sup_le hD (Submodule.span_le.mpr (by intro z hz; rcases Set.mem_singleton_iff.mp hz with rfl; change (v : H) ∈ T.domain; exact v.property)),
      sup_le hZ (Submodule.span_le.mpr (by intro z hz; rcases Set.mem_singleton_iff.mp hz with rfl; change (v : H) ∈ Z; exact hvZ)),inferInstance,hrank,?_⟩
    intro w hw
    obtain ⟨p,hpE,z,hz,hpz⟩ := Submodule.mem_sup.mp hw
    obtain ⟨r,rfl⟩ := Submodule.mem_span_singleton.mp hz
    have hwe : w=⟨p,hD hpE⟩+r • v := Subtype.ext hpz.symm
    obtain ⟨henergy,hmass⟩ := orthogonal_split T E hD lambda he hs v hv p hpE r
    rw [hwe,henergy,hmass,hqe]
    have ha := mul_le_mul_of_nonneg_right (le_max_left lambda q) (sq_nonneg ‖p‖)
    have hb := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (le_max_right lambda q) (sq_nonneg ‖(v : H)‖)) (sq_nonneg r)
    nlinarith
  exact (not_le_of_gt (max_lt hl hq)) (hnu.trans (fourth_le T Z hp hc))
include hD he in
/-- Genuine eigenvectors at distinct values are orthogonal to the entire actual
selected eigenspace, using only formal symmetry on the complete domain. -/
theorem eigen_orthogonal (hs : T.IsFormalAdjoint T) (rho : ℝ) (hn : rho≠lambda)
    (x : T.domain) (hx : T x=rho • (x : H)) : (x : H) ∈ Eᗮ := by
  intro p hp
  have hh := hs ⟨p,hD hp⟩ x
  rw [he ⟨p,hD hp⟩ hp,hx,real_inner_smul_left,real_inner_smul_right] at hh
  change lambda*inner ℝ p (x : H)=rho*inner ℝ p (x : H) at hh
  have hz : (lambda-rho)*inner ℝ p (x : H)=0 := by linarith
  exact (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hn.symm)

/-- A positive lower bound on this real variational value entails an actual
admissible four-dimensional domain plane; the empty-set convention cannot supply it. -/
theorem levels_nonempty (nu : ℝ) (hn : 0<nu) (hv : nu≤fourthValue T Z) :
    (fourthLevels T Z).Nonempty := by
  by_contra he
  have hz : fourthLevels T Z=∅ := Set.not_nonempty_iff_eq_empty.mp he
  have hh : fourthValue T Z=0 := by simp [fourthValue,hz]
  rw [hh] at hv
  exact (not_le_of_gt hn) hv

/-- A genuine nonzero four-dimensional scalar operator has its multiplicity-
counted fourth variational value equal to its actual eigenvalue. -/
theorem scalar_model :
    let T : EuclideanSpace ℝ (Fin 4) →ₗ.[ℝ] EuclideanSpace ℝ (Fin 4) :=
      ((3:ℝ) • LinearMap.id : EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4)).toPMap ⊤
    fourthValue T ⊤=3 := by
  let T : EuclideanSpace ℝ (Fin 4) →ₗ.[ℝ] EuclideanSpace ℝ (Fin 4) :=
    ((3:ℝ) • LinearMap.id : EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4)).toPMap ⊤
  have happ (u : T.domain) : T u=(3:ℝ) • (u : EuclideanSpace ℝ (Fin 4)) := by
    exact (LinearMap.toPMap_apply _ _ u).trans (by simp)
  have hp (u : T.domain) : 0≤ inner ℝ (T u) (u : EuclideanSpace ℝ (Fin 4)) := by
    rw [happ,real_inner_smul_left,real_inner_self_eq_norm_sq]
    positivity
  have h3 : (3:ℝ) ∈ fourthLevels T ⊤ := by
    refine ⟨⊤,le_rfl,le_rfl,inferInstance,by simp,?_⟩
    intro u _
    rw [happ,real_inner_smul_left,real_inner_self_eq_norm_sq]
  apply le_antisymm (fourth_le T ⊤ hp h3)
  apply le_csInf ⟨3,h3⟩
  rintro c ⟨W,hD,_,hf,hd,hc⟩
  letI := hf
  letI : Nontrivial W := Module.nontrivial_of_finrank_pos (R := ℝ) (M := W) (by omega)
  obtain ⟨w,hw⟩ := exists_ne (0 : W)
  have hn : (w : EuclideanSpace ℝ (Fin 4))≠0 := fun hz => hw (Subtype.ext hz)
  have hm : 0<‖(w : EuclideanSpace ℝ (Fin 4))‖^2 := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hn)
  have hb := hc ⟨w.val,hD w.property⟩ w.property
  rw [happ,real_inner_smul_left,real_inner_self_eq_norm_sq] at hb
  exact (mul_le_mul_iff_left₀ hm).mp hb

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

variable [CompactSpace M]
local notation "Op" => ThinPartSourceOperator.laplace Γ h pr e ep sm hg A
local notation "F" => ThinPartSourceThin.firstValue Γ h e A

/-- The literal full original mean-zero L2 subspace. -/
def sourceZeroMean : Submodule ℝ (Lp ℝ 2 μ) := by
  letI : CompactSpace (Ambient Γ) := e.symm.compactSpace
  letI := ThinPartUniformizingAction.finite_volume Γ h ha
  exact (ThinPartAmbientFirstEigenvalue.meanZero (Γ := Γ) (h := h)).comap (U).toLinearEquiv.toLinearMap

theorem sourceZeroMean_iff (x : Lp ℝ 2 μ) : x ∈ sourceZeroMean Γ h pr e ep sm hg ↔ (∫ y,x y ∂μ)=0 := by
  letI : CompactSpace (Ambient Γ) := e.symm.compactSpace
  letI := ThinPartUniformizingAction.finite_volume Γ h ha
  change U x ∈ ThinPartAmbientFirstEigenvalue.meanZero ↔ _
  rw [ThinPartAmbientFirstEigenvalue.meanZero_iff,ThinPartSourceThin.integral_pull Γ h pr e ep sm hg]

/-- Fourth dimension-counted variational value of the entire actual source operator
on its genuine mean-zero space. -/
def sourceFourthValue : ℝ := fourthValue Op (sourceZeroMean Γ h pr e ep sm hg)

theorem source_eigen_domain (lambda : ℝ) : Eig lambda≤(Op).domain := by
  intro x hx
  exact ((ThinPartSourceOperator.eigenspace_iff Γ h pr e ep sm hg A lambda x).mp hx).choose

theorem source_eigen_mean (lambda : ℝ) (hl : lambda≠0) : Eig lambda≤sourceZeroMean Γ h pr e ep sm hg := by
  letI : CompactSpace (Ambient Γ) := e.symm.compactSpace
  letI := ThinPartUniformizingAction.finite_volume Γ h ha
  intro x hx
  exact ThinPartAmbientEigenspaces.eigen_mean_zero A ha lambda hl (U x) hx

theorem source_eigen_equation (lambda : ℝ) (u : (Op).domain) (hu : (u : Lp ℝ 2 μ) ∈ Eig lambda) :
    Op u=lambda • (u : Lp ℝ 2 μ) :=
  ((ThinPartSourceOperator.eigenspace_iff Γ h pr e ep sm hg A lambda u.val).mp hu).choose_spec

/-- Actual fourth variational separation identifies a selected positive low
multiplicity-three eigenspace with the first value and derives the entire
mean-zero complementary operator-domain form gap. -/
theorem source_first_triplet (lambda nu : ℝ) (hl : 0<lambda) (hb : lambda<nu)
    (hd : 3≤Module.finrank ℝ (Eig lambda)) (hfour : nu≤sourceFourthValue Γ h pr e ep sm hg A) :
    lambda=F ∧ Module.finrank ℝ (Eig F)=3 ∧
      ∀ v : (Op).domain,(∫ y,(v : Lp ℝ 2 μ) y ∂μ)=0 → (v : Lp ℝ 2 μ) ∈ (Eig F)ᗮ →
        nu*‖(v : Lp ℝ 2 μ)‖^2≤ inner ℝ (Op v) (v : Lp ℝ 2 μ) := by
  letI := ThinPartSourceOperator.compact_eigenspace_finite Γ h pr e ep sm hg A lambda
  let Z := sourceZeroMean Γ h pr e ep sm hg
  have hD := source_eigen_domain Γ h pr e ep sm hg A lambda
  have hZ := source_eigen_mean Γ h pr e ep sm hg A lambda (ne_of_gt hl)
  have he := source_eigen_equation Γ h pr e ep sm hg A lambda
  have hp := ThinPartSourceOperator.laplace_nonneg Γ h pr e ep sm hg A
  have hs := ThinPartSourceOperator.laplace_formalAdjoint Γ h pr e ep sm hg A
  have hr := eigenspace_rank_le Op Z (Eig lambda) hD hZ lambda he hp nu hfour hb
  have hgap := complementary_gap Op Z (Eig lambda) hD hZ lambda he hs hp hd nu hfour hb
  obtain ⟨x,hx,hxe,hxm⟩ := ThinPartSourceThin.firstValue_attained Γ h pr e ep sm hg A
  obtain ⟨hxD,hxOp⟩ := (ThinPartSourceOperator.eigenspace_iff Γ h pr e ep sm hg A F x).mp hxe
  have hFx : F≤lambda := by
    letI : Nontrivial (Eig lambda) := Module.nontrivial_of_finrank_pos (R := ℝ) (M := Eig lambda) (by omega)
    obtain ⟨y,hy⟩ := exists_ne (0 : Eig lambda)
    exact ThinPartSourceThin.firstValue_le_eigenvalue Γ h pr e ep sm hg A lambda hl y.val y.property
      (fun hz => hy (Subtype.ext hz))
  have hEq : lambda=F := by
    by_contra hn
    have ho := eigen_orthogonal Op (Eig lambda) hD lambda he hs F (Ne.symm hn) ⟨x,hxD⟩ hxOp
    have hh := hgap ⟨x,hxD⟩ ((sourceZeroMean_iff Γ h pr e ep sm hg x).mpr hxm) ho
    rw [hxOp,real_inner_smul_left,real_inner_self_eq_norm_sq] at hh
    have hm : 0<‖x‖^2 := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hx)
    have hFnu : F<nu := hFx.trans_lt hb
    nlinarith
  refine ⟨hEq,?_,?_⟩
  · rw [← hEq]
    omega
  · intro v hm ho
    rw [← hEq] at ho
    exact hgap v ((sourceZeroMean_iff Γ h pr e ep sm hg v.val).mpr hm) ho

/-- The source Temple endpoint needs an actual fourth variational bound rather
than a supplied complementary gap once a positive low multiplicity-three mode
has been selected. Physical Bolza gap and trial inputs remain explicit. -/
theorem intrinsic_lower_bound
    [IsContMDiffRiemannianBundle P 1 ThinPartFermi.Plane (fun y : M => TangentSpace P y)]
    (lambda nu : ℝ) (hl : 0<lambda) (hb : lambda<nu)
    (hd : 3≤Module.finrank ℝ (Eig lambda)) (hfour : nu≤sourceFourthValue Γ h pr e ep sm hg A)
    {ι : Type*} (sigma mu : ℝ) (hmu : mu<nu) (s : Finset ι) (u : ι → (Op).domain)
    (hm : ∀ i ∈ s,(∫ y,(u i : Lp ℝ 2 μ) y ∂μ)=0)
    (hmass : 0<ThinPartTemple.mass Op s u) (henergy : ThinPartTemple.energy Op s u=mu*ThinPartTemple.mass Op s u) :
    mu-(ThinPartTemple.residual Op s u sigma/ThinPartTemple.mass Op s u-(mu-sigma)^2)/(nu-mu)≤
      ThinPartIntrinsicSpectrum.lambda1 (M := M) := by
  obtain ⟨_,_,hgap⟩ := source_first_triplet Γ h pr e ep sm hg A lambda nu hl hb hd hfour
  exact ThinPartSourceTemple.intrinsic_lower_bound Γ h pr e ep sm hg A nu sigma mu hmu s u hm hmass henergy hgap
set_option maxHeartbeats 800000 in
/-- Actual metric-generator laws and aggregate trial data now feed intrinsic
Temple with only an explicit fourth variational bound; low-mode selection,
first-triplet identification and the complete domain gap are derived. -/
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
    (hfour : nu≤sourceFourthValue Γ h pr e ep sm hg A)
    (hmass : 0<ThinPartTemple.mass Op Finset.univ u)
    (henergy : ThinPartTemple.energy Op Finset.univ u=mu*ThinPartTemple.mass Op Finset.univ u) :
    mu-(ThinPartTemple.residual Op Finset.univ u sigma/ThinPartTemple.mass Op Finset.univ u-(mu-sigma)^2)/(nu-mu)≤
      ThinPartIntrinsicSpectrum.lambda1 (M := M) := by
  have hcut : ThinPartTemple.energy Op Finset.univ u<nu*ThinPartTemple.mass Op Finset.univ u := by
    rw [henergy]
    exact mul_lt_mul_of_pos_right hmu hmass
  obtain ⟨lambda,hl,hb,hd⟩ := ThinPartCyclicSelection.rotation_family_multiplicity Γ h pr e ep sm hg A G hG B hBX hBZ hBC u hu hm nu hcut
  exact intrinsic_lower_bound Γ h pr e ep sm hg A lambda nu hl hb hd hfour sigma mu hmu Finset.univ u
    (fun i _ => hm i) hmass henergy
end OriginalSource
end Bolza.ThinPartFourthMinMax
