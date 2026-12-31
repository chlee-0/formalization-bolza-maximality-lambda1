/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThinPartAmbientRellich
public import Bolza.ThinPartUniformizingAction
public import Mathlib.Topology.Sequences

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Bolza.ThinPartAmbientPoincare
open Topology MeasureTheory Set Filter Metric Bundle
open scoped UpperHalfPlane ENNReal ContDiff Manifold InnerProductSpace MatrixGroups
open ThinPartFermi ThinPartEmbeddedCollar ThinPartAmbientCharts ThinPartAmbientScalarH1
local notation "P" => 𝓘(ℝ,Plane)
variable {Γ : Subgroup (ℍ ≃ᵢ ℍ)} {h : LocalDisjoint Γ}
variable (C : ThinPartAmbientL2.Cover Γ h) (ha : AnalyticAction Γ)
local instance : NormedAddCommGroup (ScalarH1 C ha) := scalarNormedGroup C ha
local instance : NormedSpace ℝ (ScalarH1 C ha) := scalarNormedSpace C ha
local instance : InnerProductSpace ℝ (ScalarH1 C ha) := scalarInnerProduct C ha
local instance : CompleteSpace (ScalarH1 C ha) := scalar_complete C ha

/-- The actual Dirichlet energy is the difference of the installed full H1 and L2 squared norms. -/
theorem energy_norm (u : ScalarH1 C ha) :
    ThinPartAmbientResolvent.dirichlet C ha u u = ‖u‖^2-‖value C ha u‖^2 := by
  simp only [ThinPartAmbientResolvent.dirichlet,real_inner_self_eq_norm_sq]

/-- Energy is exactly the sum of the two actual normalized L2 gradient-slot masses. -/
theorem energy_slots (u : ScalarH1 C ha) :
    ThinPartAmbientResolvent.dirichlet C ha u u =
      ‖((scalarH1Equiv C ha).symm u : ThinPartAmbientWeakGraph.State Γ h) 1‖^2+
      ‖((scalarH1Equiv C ha).symm u : ThinPartAmbientWeakGraph.State Γ h) 2‖^2 := by
  let s : ThinPartAmbientWeakGraph.State Γ h := (scalarH1Equiv C ha).symm u
  have hv : s 0 = value C ha u := value_graph C ha u
  have hn : ‖u‖^2 = ‖s 0‖^2+‖s 1‖^2+‖s 2‖^2 := by
    change ‖s‖^2 = _
    conv_lhs => rw [← ThinPartAmbientWeakGraph.state_eta Γ h s,
      ThinPartAmbientWeakGraph.assemble_norm_sq]
  rw [energy_norm,← hv]
  change ‖u‖^2-‖s 0‖^2 = ‖s 1‖^2+‖s 2‖^2
  linarith

/-- Literal real scaling preserves the quadratic energy of the full actual weak domain. -/
theorem energy_smul (c : ℝ) (u : ScalarH1 C ha) :
    ThinPartAmbientResolvent.dirichlet C ha (c • u) (c • u) =
      c^2*ThinPartAmbientResolvent.dirichlet C ha u u := by
  have hv : value C ha (c • u) = c • value C ha u :=
    by simpa only [ThinPartAmbientResolvent.inclusion_apply] using
      (ThinPartAmbientResolvent.inclusion C ha).map_smul c u
  rw [energy_norm,energy_norm,hv,norm_smul,norm_smul,mul_pow,mul_pow,
    Real.norm_eq_abs,sq_abs]
  ring

/-- Vanishing upper bounds for actual L2 square masses give strong zero limits. -/
theorem tendsto_zero_of_square_bound {E : Type*} [NormedAddCommGroup E]
    (f : ℕ → E) (e : ℕ → ℝ) (he : Tendsto e atTop (𝓝 0))
    (hb : ∀ n, ‖f n‖^2 ≤ e n) : Tendsto f atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N,hN⟩ := eventually_atTop.mp (he.eventually (gt_mem_nhds (sq_pos_of_pos hε)))
  refine ⟨N,?_⟩
  intro n hn
  rw [dist_zero_right]
  have hh := hN n hn
  nlinarith [hb n,norm_nonneg (f n)]

/-- Actual L2 value convergence and vanishing energy admit a zero-energy full H1 graph limit. -/
theorem zero_energy_limit (u : ℕ → ScalarH1 C ha)
    (f : ThinPartAmbientWeakGraph.Scalar Γ h)
    (hv : Tendsto (fun n => value C ha (u n)) atTop (𝓝 f))
    (he : Tendsto (fun n => ThinPartAmbientResolvent.dirichlet C ha (u n) (u n)) atTop (𝓝 0)) :
    ∃ v : ScalarH1 C ha, value C ha v = f ∧
      ThinPartAmbientResolvent.dirichlet C ha v v = 0 ∧ Tendsto u atTop (𝓝 v) := by
  let S : ℕ → ThinPartAmbientWeakGraph.State Γ h := fun n => (scalarH1Equiv C ha).symm (u n)
  have h1 : Tendsto (fun n => S n 1) atTop (𝓝 0) :=
    tendsto_zero_of_square_bound _ _ he (fun n => by
      have hh := energy_slots C ha (u n)
      change _ = ‖S n 1‖^2+‖S n 2‖^2 at hh
      nlinarith [sq_nonneg ‖S n 2‖])
  have h2 : Tendsto (fun n => S n 2) atTop (𝓝 0) :=
    tendsto_zero_of_square_bound _ _ he (fun n => by
      have hh := energy_slots C ha (u n)
      change _ = ‖S n 1‖^2+‖S n 2‖^2 at hh
      nlinarith [sq_nonneg ‖S n 1‖])
  let s := ThinPartAmbientWeakGraph.assemble Γ h f 0 0
  have hcoord : Tendsto (fun n => fun i => S n i) atTop (𝓝 (fun i => s i)) := by
    apply tendsto_pi_nhds.mpr
    intro i
    fin_cases i
    · change Tendsto (fun n => S n 0) atTop (𝓝 f)
      exact hv.congr' (Eventually.of_forall (fun n => (value_graph C ha (u n)).symm))
    · exact h1
    · exact h2
  have hS : Tendsto S atTop (𝓝 s) :=
    ((PiLp.continuous_toLp 2 (fun _ : Fin 3 => ThinPartAmbientWeakGraph.Scalar Γ h)).tendsto (fun i => s i)).comp hcoord
  have hs : s ∈ ThinPartAmbientWeakGraph.weakGraph C ha :=
    (ThinPartAmbientWeakGraph.weakGraph_closed C ha).mem_of_tendsto hS
      (Eventually.of_forall (fun n => ((scalarH1Equiv C ha).symm (u n)).property))
  let sg : ThinPartAmbientWeakGraph.weakGraph C ha := ⟨s,hs⟩
  let v := scalarH1Equiv C ha sg
  have hg : (scalarH1Equiv C ha).symm v = sg := LinearEquiv.symm_apply_apply _ _
  have hvf : value C ha v = f := by rw [← value_graph,hg]; rfl
  have he0 : ThinPartAmbientResolvent.dirichlet C ha v v = 0 := by
    rw [energy_slots,hg]
    norm_num [sg,s,ThinPartAmbientWeakGraph.assemble]
  have hsub : Tendsto (fun n => (scalarH1Equiv C ha).symm (u n)) atTop (𝓝 sg) :=
    tendsto_subtype_rng.mpr hS
  have hvcont : Continuous (scalarH1Equiv C ha : ThinPartAmbientWeakGraph.weakGraph C ha → ScalarH1 C ha) :=
    (scalarIsometry C ha).symm.toIsometryEquiv.continuous
  have ht := (hvcont.tendsto sg).comp hsub
  refine ⟨v,hvf,he0,?_⟩
  simpa only [Function.comp_def,LinearEquiv.apply_symm_apply] using ht

section FiniteVolume
variable [IsFiniteMeasure (ThinPartAmbientVolume.metricVolume Γ h)]

/-- The actual unnormalized scalar integral is a continuous L2 functional. -/
def integralMap : ThinPartAmbientWeakGraph.Scalar Γ h →L[ℝ] ℝ :=
  innerSL ℝ (ThinPartAmbientCentering.constantValue (h := h) 1)

theorem integralMap_apply (f : ThinPartAmbientWeakGraph.Scalar Γ h) :
    integralMap (h := h) f = ∫ q, f q ∂ThinPartAmbientVolume.metricVolume Γ h := by
  rw [integralMap,innerSL_apply_apply,real_inner_comm,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [ThinPartAmbientCentering.constantValue_ae (h := h) 1] with q hq
  rw [hq]
  simp

/-- Rellich and the full constant kernel exclude normalized mean-zero zero-energy sequences. -/
theorem no_unit_zero_energy [CompactSpace (Ambient Γ)] (u : ℕ → ScalarH1 C ha)
    (hn : ∀ n, ‖u n‖ = 1)
    (hm : ∀ n, integralMap (h := h) (value C ha (u n)) = 0)
    (he : Tendsto (fun n => ThinPartAmbientResolvent.dirichlet C ha (u n) (u n)) atTop (𝓝 0)) : False := by
  have hc := ThinPartAmbientRellich.inclusion_ball_compact_closure Γ h ha C 1 zero_le_one
  let U := {v : ScalarH1 C ha // ‖v‖ ≤ 1}
  obtain ⟨f,_,φ,hφ,hf⟩ := hc.tendsto_subseq (x := fun n => value C ha (u n)) (fun n =>
    subset_closure ⟨(⟨u n,(hn n).le⟩ : U),rfl⟩)
  obtain ⟨v,hvf,hv0,ht⟩ := zero_energy_limit C ha (u ∘ φ) f hf (he.comp hφ.tendsto_atTop)
  have hmv : integralMap (h := h) (value C ha v) = 0 := by
    have hl := (integralMap (h := h)).continuous.tendsto f |>.comp hf
    have hz : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop
        (𝓝 (integralMap (h := h) f)) := by simpa only [Function.comp_def,hm] using hl
    rw [hvf]
    exact tendsto_nhds_unique hz tendsto_const_nhds
  have hvmean : (∫ q, value C ha v q ∂ThinPartAmbientVolume.metricVolume Γ h) = 0 := by
    rwa [integralMap_apply] at hmv
  have hvzero : v = 0 := ThinPartGlobalRigidity.zero_gradient_mean_zero Γ h ha C v
    ((ThinPartAmbientChartTests.dirichlet_zero_iff_gradient Γ h ha C v).mp hv0) hvmean
  have hnorm : ‖v‖ = 1 := by
    have hl := ht.norm
    have hz : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 ‖v‖) := by
      simpa only [Function.comp_def,hn] using hl
    exact tendsto_nhds_unique hz tendsto_const_nhds
  rw [hvzero,norm_zero] at hnorm
  norm_num at hnorm

/-- A genuine positive full-H1 coercivity constant is derived, rather than assumed as spectral input. -/
theorem poincare_coercive [CompactSpace (Ambient Γ)] :
    ∃ c : ℝ, 0 < c ∧ ∀ u : ScalarH1 C ha,
      integralMap (h := h) (value C ha u) = 0 →
      c*‖u‖^2 ≤ ThinPartAmbientResolvent.dirichlet C ha u u := by
  by_contra! hbad
  have hchoose (n : ℕ) : ∃ v : ScalarH1 C ha, ‖v‖ = 1 ∧
      integralMap (h := h) (value C ha v) = 0 ∧
      ThinPartAmbientResolvent.dirichlet C ha v v < 1/((n : ℝ)+1) := by
    have hc : 0 < 1/((n : ℝ)+1) := by positivity
    obtain ⟨u,hm,hu⟩ := hbad (1/((n : ℝ)+1)) hc
    have hn : u ≠ 0 := by
      intro hz
      rw [hz,norm_zero,zero_pow (by norm_num : 2 ≠ 0),mul_zero] at hu
      exact (not_lt_of_ge (ThinPartAmbientResolvent.dirichlet_nonneg C ha 0)) hu
    have hp : 0 < ‖u‖ := norm_pos_iff.mpr hn
    let v := ‖u‖⁻¹ • u
    have hvn : ‖v‖ = 1 := by
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp),inv_mul_cancel₀ (ne_of_gt hp)]
    have hvm : integralMap (h := h) (value C ha v) = 0 := by
      have hs : value C ha v = ‖u‖⁻¹ • value C ha u :=
        by simpa only [ThinPartAmbientResolvent.inclusion_apply] using
          (ThinPartAmbientResolvent.inclusion C ha).map_smul ‖u‖⁻¹ u
      rw [hs,map_smul,hm,smul_zero]
    have hve : ThinPartAmbientResolvent.dirichlet C ha v v < 1/((n : ℝ)+1) := by
      rw [energy_smul]
      have hh := mul_lt_mul_of_pos_left hu (sq_pos_of_pos (inv_pos.mpr hp))
      have heq : ‖u‖⁻¹^2*((1/((n : ℝ)+1))*‖u‖^2) = 1/((n : ℝ)+1) := by
        field_simp [ne_of_gt hp]
      exact heq ▸ hh
    exact ⟨v,hvn,hvm,hve⟩
  choose u hn hm he using hchoose
  apply no_unit_zero_energy C ha u hn hm
  exact squeeze_zero (fun n => ThinPartAmbientResolvent.dirichlet_nonneg C ha (u n))
    (fun n => (he n).le) tendsto_one_div_add_atTop_nhds_zero_nat

/-- The positive bound applies to every actual mean-zero H1 value and its installed geometric energy. -/
theorem poincare [CompactSpace (Ambient Γ)] :
    ∃ c : ℝ, 0 < c ∧ ∀ u : ScalarH1 C ha,
      (∫ q, value C ha u q ∂ThinPartAmbientVolume.metricVolume Γ h) = 0 →
      c*‖value C ha u‖^2 ≤ ThinPartAmbientResolvent.dirichlet C ha u u := by
  obtain ⟨c,hc,hbound⟩ := poincare_coercive C ha
  refine ⟨c,hc,?_⟩
  intro u hm
  exact (mul_le_mul_of_nonneg_left
    ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr (value_bound C ha u)) hc.le).trans
    (hbound u (by rwa [integralMap_apply]))

/-- Centering retains the full energy, so the same derived gap controls actual scalar variance. -/
theorem poincare_variance [CompactSpace (Ambient Γ)] :
    ∃ c : ℝ, 0 < c ∧ ∀ u : ScalarH1 C ha,
      c*(‖value C ha u‖^2-
        (∫ q, value C ha u q ∂ThinPartAmbientVolume.metricVolume Γ h)^2/
          ThinPartAmbientCentering.area (h := h)) ≤ ThinPartAmbientResolvent.dirichlet C ha u u := by
  obtain ⟨c,hc,hbound⟩ := poincare C ha
  refine ⟨c,hc,?_⟩
  intro u
  have hh := hbound (ThinPartAmbientCentering.center C ha u) (ThinPartAmbientCentering.center_mean_zero C ha u)
  rw [ThinPartAmbientCentering.center_mass] at hh
  have he : ThinPartAmbientResolvent.dirichlet C ha (ThinPartAmbientCentering.center C ha u)
      (ThinPartAmbientCentering.center C ha u) = ThinPartAmbientResolvent.dirichlet C ha u u := by
    letI := chartedSpace Γ h
    letI := analytic_manifold Γ h ha
    letI : RiemannianBundle (fun q : Ambient Γ => TangentSpace P q) := ThinPartAmbientMetric.bundle Γ h ha
    rw [ThinPartAmbientResolvent.dirichlet_self,ThinPartAmbientResolvent.dirichlet_self,
      ThinPartAmbientCentering.center_energy]
  rwa [he] at hh

end FiniteVolume

/-- Compactness derives finite volume and a positive all-mean-zero bound for the actual geometric energy. -/
theorem geometric_poincare [CompactSpace (Ambient Γ)] :
    letI := chartedSpace Γ h
    letI := analytic_manifold Γ h ha
    letI : RiemannianBundle (fun q : Ambient Γ => TangentSpace P q) := ThinPartAmbientMetric.bundle Γ h ha
    ∃ c : ℝ, 0 < c ∧ ∀ u : ScalarH1 C ha,
      (∫ q, value C ha u q ∂ThinPartAmbientVolume.metricVolume Γ h) = 0 →
      c*‖value C ha u‖^2 ≤ ∫ q, @norm (TangentSpace P q) _ (gradient C ha u q)^2
        ∂ThinPartAmbientVolume.metricVolume Γ h := by
  letI := chartedSpace Γ h
  letI := analytic_manifold Γ h ha
  letI : RiemannianBundle (fun q : Ambient Γ => TangentSpace P q) := ThinPartAmbientMetric.bundle Γ h ha
  letI := ThinPartUniformizingAction.finite_volume Γ h ha
  obtain ⟨c,hc,hbound⟩ := poincare C ha
  exact ⟨c,hc,fun u hm => by
    simpa only [ThinPartAmbientResolvent.dirichlet_self] using hbound u hm⟩

/-- The actual compact discrete torsion-free matrix source derives a positive all-H1 gap. -/
theorem source_poincare (Λ : Subgroup SL(2,ℝ)) [DiscreteTopology Λ] [IsMulTorsionFree Λ]
    [CompactSpace (Ambient (ThinPartUniformizingAction.nativeGroup Λ))]
    (A : ThinPartAmbientL2.Cover (ThinPartUniformizingAction.nativeGroup Λ)
      (ThinPartUniformizingAction.nativeGroup_localDisjoint Λ)) :
    ∃ c : ℝ, 0 < c ∧ ∀ u : ScalarH1 A (ThinPartUniformizingAction.nativeGroup_analytic Λ),
      (∫ q, value A (ThinPartUniformizingAction.nativeGroup_analytic Λ) u q
        ∂ThinPartAmbientVolume.metricVolume _ (ThinPartUniformizingAction.nativeGroup_localDisjoint Λ)) = 0 →
      c*‖value A (ThinPartUniformizingAction.nativeGroup_analytic Λ) u‖^2 ≤
        ThinPartAmbientResolvent.dirichlet A (ThinPartUniformizingAction.nativeGroup_analytic Λ) u u := by
  letI := ThinPartUniformizingAction.finite_volume (ThinPartUniformizingAction.nativeGroup Λ)
    (ThinPartUniformizingAction.nativeGroup_localDisjoint Λ) (ThinPartUniformizingAction.nativeGroup_analytic Λ)
  exact poincare A (ThinPartUniformizingAction.nativeGroup_analytic Λ)

end Bolza.ThinPartAmbientPoincare
