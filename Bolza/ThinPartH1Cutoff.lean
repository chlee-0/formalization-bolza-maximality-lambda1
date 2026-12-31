/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThinPartGlobalRigidity

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Bolza.ThinPartH1Cutoff
open Topology MeasureTheory Set Filter Bundle
open scoped UpperHalfPlane ENNReal ContDiff Manifold InnerProductSpace
open ThinPartFermi ThinPartEmbeddedCollar ThinPartAmbientCharts ThinPartAmbientScalarH1
local notation "P" => 𝓘(ℝ,Plane)
local notation "IR" => 𝓘(ℝ,ℝ)
variable (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ) (ha : AnalyticAction Γ)

/-- Compact continuous scalars are actual bounded L2 multipliers without finite total volume. -/
theorem compact_top (g : Ambient Γ → ℝ) (hg : Continuous g) (hc : HasCompactSupport g) :
    MemLp g ∞ (ThinPartAmbientVolume.metricVolume Γ h) := by
  obtain ⟨B,hB⟩ := hc.exists_bound_of_continuous hg
  exact memLp_top_of_bound hg.aestronglyMeasurable B (Eventually.of_forall hB)

variable (C : ThinPartAmbientL2.Cover Γ h)

/-- Normalized coordinates of an actual compact test are bounded, in addition to being L2. -/
theorem test_components_top (X : ThinPartAmbientWeakTests.TestField Γ h ha) :
    MemLp (fun q => (C.components ha X.field q).1) ∞ (ThinPartAmbientVolume.metricVolume Γ h) ∧
    MemLp (fun q => (C.components ha X.field q).2) ∞ (ThinPartAmbientVolume.metricVolume Γ h) := by
  letI := chartedSpace Γ h
  letI := analytic_manifold Γ h ha
  letI : RiemannianBundle (fun q : Ambient Γ => TangentSpace P q) := ThinPartAmbientMetric.bundle Γ h ha
  letI : MeasurableSpace (TangentBundle P (Ambient Γ)) := borel _
  letI : BorelSpace (TangentBundle P (Ambient Γ)) := ⟨rfl⟩
  have hm := C.components_measurable ha X.field X.regular.continuous.measurable
  obtain ⟨B,hB⟩ := (ThinPartAmbientWeakTests.normLoad_compact Γ h ha X).exists_bound_of_continuous
    (ThinPartAmbientWeakTests.normLoad_continuous Γ h ha X)
  have hb (q : Ambient Γ) : (C.components ha X.field q).1^2+(C.components ha X.field q).2^2 ≤ B^2 := by
    have hh := hB q
    change ‖@norm (TangentSpace P q) _ (X.field q)‖ ≤ B at hh
    rw [Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)] at hh
    rw [← C.norm_sq ha X.field q]
    exact (sq_le_sq₀ (@norm_nonneg (TangentSpace P q) _ (X.field q))
      ((@norm_nonneg (TangentSpace P q) _ (X.field q)).trans hh)).mpr hh
  constructor
  · apply memLp_top_of_bound hm.fst.aestronglyMeasurable |B|
    filter_upwards with q
    rw [Real.norm_eq_abs]
    exact (sq_le_sq).mp (by nlinarith [hb q,sq_nonneg (C.components ha X.field q).2])
  · apply memLp_top_of_bound hm.snd.aestronglyMeasurable |B|
    filter_upwards with q
    rw [Real.norm_eq_abs]
    exact (sq_le_sq).mp (by nlinarith [hb q,sq_nonneg (C.components ha X.field q).1])

/-- Multiplication in the actual scalar L2 carrier. -/
def multiply (g : Ambient Γ → ℝ) (hg : MemLp g ∞ (ThinPartAmbientVolume.metricVolume Γ h))
    (u : ThinPartAmbientWeakGraph.Scalar Γ h) : ThinPartAmbientWeakGraph.Scalar Γ h :=
  (show MemLp (fun q => g q*u q) 2 (ThinPartAmbientVolume.metricVolume Γ h) from
    hg.fun_mul (Lp.memLp u)).toLp _

theorem multiply_ae (g : Ambient Γ → ℝ) (hg : MemLp g ∞ (ThinPartAmbientVolume.metricVolume Γ h))
    (u : ThinPartAmbientWeakGraph.Scalar Γ h) :
    ∀ᵐ q ∂ThinPartAmbientVolume.metricVolume Γ h, multiply Γ h g hg u q = g q*u q :=
  (hg.fun_mul (Lp.memLp u)).coeFn_toLp

variable (g : Ambient Γ → ℝ)
variable (hg : letI := chartedSpace Γ h; letI := analytic_manifold Γ h ha; ContMDiff P IR ∞ g)
variable (hc : HasCompactSupport g)

def state (s : ThinPartAmbientWeakGraph.State Γ h) : ThinPartAmbientWeakGraph.State Γ h := by
  letI := chartedSpace Γ h
  letI := analytic_manifold Γ h ha
  exact
  let G := ThinPartAmbientSmoothScalar.gradientTest Γ h ha g hg hc
  ThinPartAmbientWeakGraph.assemble Γ h
    (multiply Γ h g (compact_top Γ h g hg.continuous hc) (s 0))
    (multiply Γ h g (compact_top Γ h g hg.continuous hc) (s 1) +
      multiply Γ h (fun q => (C.components ha G.field q).1) (test_components_top Γ h ha C G).1 (s 0))
    (multiply Γ h g (compact_top Γ h g hg.continuous hc) (s 2) +
      multiply Γ h (fun q => (C.components ha G.field q).2) (test_components_top Γ h ha C G).2 (s 0))

theorem state_ae (s : ThinPartAmbientWeakGraph.State Γ h) :
    ∀ᵐ q ∂ThinPartAmbientVolume.metricVolume Γ h,
      state Γ h ha C g hg hc s 0 q = g q*s 0 q ∧
      state Γ h ha C g hg hc s 1 q = g q*s 1 q+s 0 q*(C.components ha (ThinPartAmbientSmoothScalar.smoothGradient Γ h g) q).1 ∧
      state Γ h ha C g hg hc s 2 q = g q*s 2 q+s 0 q*(C.components ha (ThinPartAmbientSmoothScalar.smoothGradient Γ h g) q).2 := by
  letI := chartedSpace Γ h
  letI := analytic_manifold Γ h ha
  let G := ThinPartAmbientSmoothScalar.gradientTest Γ h ha g hg hc
  let a := compact_top Γ h g hg.continuous hc
  let b := test_components_top Γ h ha C G
  filter_upwards [multiply_ae Γ h g a (s 0),multiply_ae Γ h g a (s 1),multiply_ae Γ h g a (s 2),
    multiply_ae Γ h (fun q => (C.components ha G.field q).1) b.1 (s 0),
    multiply_ae Γ h (fun q => (C.components ha G.field q).2) b.2 (s 0),
    Lp.coeFn_add (multiply Γ h g a (s 1)) (multiply Γ h (fun q => (C.components ha G.field q).1) b.1 (s 0)),
    Lp.coeFn_add (multiply Γ h g a (s 2)) (multiply Γ h (fun q => (C.components ha G.field q).2) b.2 (s 0))]
    with q h0 h1 h2 hb1 hb2 ha1 ha2
  refine ⟨h0,?_,?_⟩
  · change (multiply Γ h g a (s 1)+multiply Γ h (fun q => (C.components ha G.field q).1) b.1 (s 0)) q = _
    rw [ha1,Pi.add_apply,h1,hb1]
    change g q*s 1 q+(C.components ha (ThinPartAmbientSmoothScalar.smoothGradient Γ h g) q).1*s 0 q = _
    ring
  · change (multiply Γ h g a (s 2)+multiply Γ h (fun q => (C.components ha G.field q).2) b.2 (s 0)) q = _
    rw [ha2,Pi.add_apply,h2,hb2]
    change g q*s 2 q+(C.components ha (ThinPartAmbientSmoothScalar.smoothGradient Γ h g) q).2*s 0 q = _
    ring

open scoped Bundle in
/-- The coordinate realization gives the actual intrinsic Leibniz gradient, a.e. -/
theorem state_gradient (s : ThinPartAmbientWeakGraph.State Γ h) :
    letI := chartedSpace Γ h
    letI := analytic_manifold Γ h ha
    letI : RiemannianBundle (fun q : Ambient Γ => TangentSpace P q) := ThinPartAmbientMetric.bundle Γ h ha
    ∀ᵐ q ∂ThinPartAmbientVolume.metricVolume Γ h,
      ThinPartAmbientWeakGraph.gradientField C ha (state Γ h ha C g hg hc s) q =
        g q • ThinPartAmbientWeakGraph.gradientField C ha s q + s 0 q • ThinPartAmbientSmoothScalar.smoothGradient Γ h g q := by
  letI := chartedSpace Γ h
  letI := analytic_manifold Γ h ha
  letI : RiemannianBundle (fun q : Ambient Γ => TangentSpace P q) := ThinPartAmbientMetric.bundle Γ h ha
  filter_upwards [state_ae Γ h ha C g hg hc s] with q hq
  apply ext_inner_right ℝ (E := TangentSpace P q)
  intro v
  change @inner ℝ (TangentSpace P q) _ (ThinPartAmbientWeakGraph.gradientField C ha (state Γ h ha C g hg hc s) q) v =
    @inner ℝ (TangentSpace P q) _ (g q • ThinPartAmbientWeakGraph.gradientField C ha s q+s 0 q • ThinPartAmbientSmoothScalar.smoothGradient Γ h g q) v
  rw [inner_add_left,real_inner_smul_left,real_inner_smul_left]
  rw [ThinPartAmbientWeakGraph.gradient_pairing C ha _ (fun _ => v) q,
    ThinPartAmbientWeakGraph.gradient_pairing C ha s (fun _ => v) q,hq.2.1,hq.2.2]
  have he := C.field_metric ha (C.components ha (ThinPartAmbientSmoothScalar.smoothGradient Γ h g))
    (C.components ha (fun _ => v)) q
  rw [C.field_components ha,C.field_components ha] at he
  rw [ThinPartAmbientMetric.installed_inner,he]
  ring

/-- Every multiplied state satisfies the full original weak identities; no H1 core is assumed. -/
theorem state_weak (s : ThinPartAmbientWeakGraph.weakGraph C ha) :
    state Γ h ha C g hg hc s ∈ ThinPartAmbientWeakGraph.weakGraph C ha := by
  letI := chartedSpace Γ h
  letI := analytic_manifold Γ h ha
  letI : RiemannianBundle (fun q : Ambient Γ => TangentSpace P q) := ThinPartAmbientMetric.bundle Γ h ha
  apply (ThinPartAmbientWeakGraph.weakGraph_iff_manifold C ha _).mpr
  intro X
  let Y := ThinPartAmbientLocalTests.scalarTest Γ h ha X g hg
  have hw := (ThinPartAmbientWeakGraph.weakGraph_iff_manifold C ha (s : ThinPartAmbientWeakGraph.State Γ h)).mp s.property Y
  have he : (∫ q, state Γ h ha C g hg hc s 0 q*ThinPartAmbientDivergence.divergence Γ h X.field q ∂ThinPartAmbientVolume.metricVolume Γ h) +
      (∫ q, @inner ℝ (TangentSpace P q) _ (ThinPartAmbientWeakGraph.gradientField C ha (state Γ h ha C g hg hc s) q) (X.field q) ∂ThinPartAmbientVolume.metricVolume Γ h) =
      (∫ q, s.val 0 q*ThinPartAmbientDivergence.divergence Γ h Y.field q ∂ThinPartAmbientVolume.metricVolume Γ h) +
      (∫ q, @inner ℝ (TangentSpace P q) _ (ThinPartAmbientWeakGraph.gradientField C ha s q) (Y.field q) ∂ThinPartAmbientVolume.metricVolume Γ h) := by
    rw [← integral_add (ThinPartAmbientWeakGraph.value_product_integrable ha _ X) (ThinPartAmbientWeakGraph.pairing_integrable C ha _ X),
      ← integral_add (ThinPartAmbientWeakGraph.value_product_integrable ha _ Y) (ThinPartAmbientWeakGraph.pairing_integrable C ha _ Y)]
    apply integral_congr_ae
    filter_upwards [state_ae Γ h ha C g hg hc s,state_gradient Γ h ha C g hg hc s] with q hq hG
    rw [hq.1,hG,inner_add_left,real_inner_smul_left,real_inner_smul_left]
    change _ = s.val 0 q*ThinPartAmbientDivergence.divergence Γ h (fun q => g q • X.field q) q +
      @inner ℝ (TangentSpace P q) _ (ThinPartAmbientWeakGraph.gradientField C ha s q) (g q • X.field q)
    rw [ThinPartAmbientSmoothScalar.divergence_smul Γ h ha g hg X q,real_inner_smul_right]
    have hp := ThinPartAmbientSmoothScalar.smoothGradient_pair Γ h ha g hg q (X.field q)
    rw [← hp,← ThinPartAmbientMetric.installed_inner]
    ring
  rw [hw] at he
  linarith

def cutoff (u : ScalarH1 C ha) : ScalarH1 C ha :=
  scalarH1Equiv C ha ⟨state Γ h ha C g hg hc ((scalarH1Equiv C ha).symm u),
    state_weak Γ h ha C g hg hc ((scalarH1Equiv C ha).symm u)⟩

theorem cutoff_value_ae (u : ScalarH1 C ha) :
    ∀ᵐ q ∂ThinPartAmbientVolume.metricVolume Γ h,
      value C ha (cutoff Γ h ha C g hg hc u) q = g q*value C ha u q := by
  have hv : value C ha (cutoff Γ h ha C g hg hc u) =
      ThinPartAmbientWeakGraph.valueMap C ha
        ⟨state Γ h ha C g hg hc ((scalarH1Equiv C ha).symm u),
          state_weak Γ h ha C g hg hc ((scalarH1Equiv C ha).symm u)⟩ := by
    rw [← value_graph]
    unfold cutoff
    rw [LinearEquiv.symm_apply_apply]
  rw [hv,← value_graph C ha u]
  exact (state_ae Γ h ha C g hg hc ((scalarH1Equiv C ha).symm u)).mono fun q hq => hq.1

open scoped Bundle in
theorem cutoff_gradient_ae (u : ScalarH1 C ha) :
    letI := chartedSpace Γ h
    letI := analytic_manifold Γ h ha
    letI : RiemannianBundle (fun q : Ambient Γ => TangentSpace P q) := ThinPartAmbientMetric.bundle Γ h ha
    ∀ᵐ q ∂ThinPartAmbientVolume.metricVolume Γ h,
      gradient C ha (cutoff Γ h ha C g hg hc u) q =
        g q • gradient C ha u q + value C ha u q • ThinPartAmbientSmoothScalar.smoothGradient Γ h g q := by
  letI := chartedSpace Γ h
  letI := analytic_manifold Γ h ha
  letI : RiemannianBundle (fun q : Ambient Γ => TangentSpace P q) := ThinPartAmbientMetric.bundle Γ h ha
  unfold gradient cutoff
  rw [LinearEquiv.symm_apply_apply]
  have hh := state_gradient Γ h ha C g hg hc ((scalarH1Equiv C ha).symm u)
  have hv := value_graph C ha u
  simpa only [← hv,ThinPartAmbientWeakGraph.valueMap_apply] using hh

/-- Actual L2 multiplier norm bound from a literal pointwise scalar bound. -/
theorem multiply_norm (a : Ambient Γ → ℝ)
    (ha' : MemLp a ∞ (ThinPartAmbientVolume.metricVolume Γ h))
    (u : ThinPartAmbientWeakGraph.Scalar Γ h) (M : ℝ) (hM : ∀ q, ‖a q‖ ≤ M) :
    ‖multiply Γ h a ha' u‖ ≤ M*‖u‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [multiply_ae Γ h a ha' u] with q hq
  rw [hq,norm_mul]
  exact mul_le_mul_of_nonneg_right (hM q) (norm_nonneg _)

include hg hc in
/-- The compact scalar and the installed smooth gradient admit derived common bounds. -/
theorem exists_bounds : ∃ M N : ℝ, 0 ≤ M ∧ 0 ≤ N ∧ (∀ q, ‖g q‖ ≤ M) ∧
    (∀ q, ‖(C.components ha (ThinPartAmbientSmoothScalar.smoothGradient Γ h g) q).1‖ ≤ N) ∧
    (∀ q, ‖(C.components ha (ThinPartAmbientSmoothScalar.smoothGradient Γ h g) q).2‖ ≤ N) := by
  letI := chartedSpace Γ h
  letI := analytic_manifold Γ h ha
  letI : RiemannianBundle (fun q : Ambient Γ => TangentSpace P q) := ThinPartAmbientMetric.bundle Γ h ha
  obtain ⟨M,hM⟩ := hc.exists_bound_of_continuous hg.continuous
  let G := ThinPartAmbientSmoothScalar.gradientTest Γ h ha g hg hc
  obtain ⟨N,hN⟩ := (ThinPartAmbientWeakTests.normLoad_compact Γ h ha G).exists_bound_of_continuous
    (ThinPartAmbientWeakTests.normLoad_continuous Γ h ha G)
  have hb (q : Ambient Γ) : (C.components ha G.field q).1^2+(C.components ha G.field q).2^2 ≤ N^2 := by
    have hh := hN q
    change ‖@norm (TangentSpace P q) _ (G.field q)‖ ≤ N at hh
    rw [Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)] at hh
    rw [← C.norm_sq ha G.field q]
    exact (sq_le_sq₀ (@norm_nonneg (TangentSpace P q) _ (G.field q))
      ((@norm_nonneg (TangentSpace P q) _ (G.field q)).trans hh)).mpr hh
  refine ⟨|M|,|N|,abs_nonneg _,abs_nonneg _,fun q => (hM q).trans (le_abs_self _),?_,?_⟩
  · intro q
    rw [Real.norm_eq_abs]
    change |(C.components ha G.field q).1| ≤ |N|
    exact sq_le_sq.mp (by nlinarith [hb q,sq_nonneg (C.components ha G.field q).2])
  · intro q
    rw [Real.norm_eq_abs]
    change |(C.components ha G.field q).2| ≤ |N|
    exact sq_le_sq.mp (by nlinarith [hb q,sq_nonneg (C.components ha G.field q).1])

/-- The multiplication map is bounded in the actual mass-plus-energy graph norm. -/
theorem state_norm_sq (s : ThinPartAmbientWeakGraph.State Γ h) (M N : ℝ)
    (hM : 0 ≤ M) (hN : 0 ≤ N) (hgM : ∀ q, ‖g q‖ ≤ M)
    (hN1 : ∀ q, ‖(C.components ha (ThinPartAmbientSmoothScalar.smoothGradient Γ h g) q).1‖ ≤ N)
    (hN2 : ∀ q, ‖(C.components ha (ThinPartAmbientSmoothScalar.smoothGradient Γ h g) q).2‖ ≤ N) :
    ‖state Γ h ha C g hg hc s‖^2 ≤ (3*M^2+4*N^2)*‖s‖^2 := by
  letI := chartedSpace Γ h
  letI := analytic_manifold Γ h ha
  let G := ThinPartAmbientSmoothScalar.gradientTest Γ h ha g hg hc
  let a := compact_top Γ h g hg.continuous hc
  let b := test_components_top Γ h ha C G
  have h0 := multiply_norm Γ h g a (s 0) M hgM
  have h1 : ‖multiply Γ h g a (s 1)+multiply Γ h (fun q => (C.components ha G.field q).1) b.1 (s 0)‖ ≤
      M*‖s 1‖+N*‖s 0‖ :=
    (norm_add_le _ _).trans (add_le_add (multiply_norm Γ h g a (s 1) M hgM)
      (multiply_norm Γ h _ b.1 (s 0) N hN1))
  have h2 : ‖multiply Γ h g a (s 2)+multiply Γ h (fun q => (C.components ha G.field q).2) b.2 (s 0)‖ ≤
      M*‖s 2‖+N*‖s 0‖ :=
    (norm_add_le _ _).trans (add_le_add (multiply_norm Γ h g a (s 2) M hgM)
      (multiply_norm Γ h _ b.2 (s 0) N hN2))
  have H0 := (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hM (norm_nonneg (s 0)))).mpr h0
  have H1 := (sq_le_sq₀ (norm_nonneg _) (add_nonneg (mul_nonneg hM (norm_nonneg (s 1)))
    (mul_nonneg hN (norm_nonneg (s 0))))).mpr h1
  have H2 := (sq_le_sq₀ (norm_nonneg _) (add_nonneg (mul_nonneg hM (norm_nonneg (s 2)))
    (mul_nonneg hN (norm_nonneg (s 0))))).mpr h2
  change ‖ThinPartAmbientWeakGraph.assemble Γ h _ _ _‖^2 ≤ _
  have hs := ThinPartAmbientWeakGraph.assemble_norm_sq Γ h (s 0) (s 1) (s 2)
  rw [ThinPartAmbientWeakGraph.state_eta] at hs
  rw [ThinPartAmbientWeakGraph.assemble_norm_sq,hs]
  nlinarith [sq_nonneg (M*‖s 1‖-N*‖s 0‖),sq_nonneg (M*‖s 2‖-N*‖s 0‖),
    mul_nonneg (sq_nonneg M) (sq_nonneg ‖s 0‖),
    mul_nonneg (sq_nonneg M) (sq_nonneg ‖s 1‖),
    mul_nonneg (sq_nonneg M) (sq_nonneg ‖s 2‖),
    mul_nonneg (sq_nonneg N) (sq_nonneg ‖s 1‖),
    mul_nonneg (sq_nonneg N) (sq_nonneg ‖s 2‖)]

/-- A single finite bound controls this actual multiplier on every complete H1 value. -/
theorem cutoff_bounded :
    letI := scalarNormedGroup C ha
    ∃ K : ℝ, 0 ≤ K ∧ ∀ u : ScalarH1 C ha, ‖cutoff Γ h ha C g hg hc u‖ ≤ K*‖u‖ := by
  letI := scalarNormedGroup C ha
  obtain ⟨M,N,hM,hN,hgM,hN1,hN2⟩ := exists_bounds Γ h ha C g hg hc
  refine ⟨Real.sqrt (3*M^2+4*N^2),Real.sqrt_nonneg _,?_⟩
  intro u
  have hh := state_norm_sq Γ h ha C g hg hc ((scalarH1Equiv C ha).symm u) M N hM hN hgM hN1 hN2
  have he : ‖cutoff Γ h ha C g hg hc u‖ = ‖state Γ h ha C g hg hc ((scalarH1Equiv C ha).symm u)‖ := by
    change ‖(scalarH1Equiv C ha).symm (scalarH1Equiv C ha _)‖ = _
    rw [LinearEquiv.symm_apply_apply]
    rfl
  rw [← he] at hh
  change ‖cutoff Γ h ha C g hg hc u‖^2 ≤ (3*M^2+4*N^2)*‖u‖^2 at hh
  have hk : 0 ≤ 3*M^2+4*N^2 := by positivity
  apply (sq_le_sq₀ (norm_nonneg (cutoff Γ h ha C g hg hc u))
    (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg u))).mp
  rw [mul_pow,Real.sq_sqrt hk]
  exact hh

/-- Actual scalar support localization holds a.e. for arbitrary H1 representatives. -/
theorem cutoff_zero_off_support (u : ScalarH1 C ha) :
    ∀ᵐ q ∂ThinPartAmbientVolume.metricVolume Γ h,
      q ∉ tsupport g → value C ha (cutoff Γ h ha C g hg hc u) q = 0 := by
  filter_upwards [cutoff_value_ae Γ h ha C g hg hc u] with q hq hqs
  rw [hq,image_eq_zero_of_notMem_tsupport hqs,zero_mul]

/-- The installed selected gradient also vanishes a.e. off the actual compact cutoff support. -/
theorem cutoff_gradient_zero_off_support (u : ScalarH1 C ha) :
    ∀ᵐ q ∂ThinPartAmbientVolume.metricVolume Γ h,
      q ∉ tsupport g → gradient C ha (cutoff Γ h ha C g hg hc u) q = 0 := by
  letI := chartedSpace Γ h
  letI := analytic_manifold Γ h ha
  letI : RiemannianBundle (fun q : Ambient Γ => TangentSpace P q) := ThinPartAmbientMetric.bundle Γ h ha
  filter_upwards [cutoff_gradient_ae Γ h ha C g hg hc u] with q hq hqs
  have hg0 : g q = 0 := image_eq_zero_of_notMem_tsupport hqs
  have hG0 : ThinPartAmbientSmoothScalar.smoothGradient Γ h g q = 0 := by
    by_contra hn
    exact hqs (ThinPartAmbientSmoothScalar.smoothGradient_support Γ h ha g hn)
  rw [hq,hg0,hG0,zero_smul,smul_zero,add_zero]

/-- Actual H1 multiplication is linear on the complete scalar carrier. -/
def cutoffLinear : ScalarH1 C ha →ₗ[ℝ] ScalarH1 C ha where
  toFun := cutoff Γ h ha C g hg hc
  map_add' u v := by
    apply Subtype.ext
    change value C ha (cutoff Γ h ha C g hg hc (u+v)) =
      value C ha (cutoff Γ h ha C g hg hc u)+value C ha (cutoff Γ h ha C g hg hc v)
    apply Lp.ext
    filter_upwards [cutoff_value_ae Γ h ha C g hg hc (u+v),
      cutoff_value_ae Γ h ha C g hg hc u,cutoff_value_ae Γ h ha C g hg hc v,
      Lp.coeFn_add (value C ha u) (value C ha v),
      Lp.coeFn_add (value C ha (cutoff Γ h ha C g hg hc u)) (value C ha (cutoff Γ h ha C g hg hc v))]
      with q hsum hu hv huv hcut
    have he : value C ha (u+v) = value C ha u+value C ha v := rfl
    rw [hsum,he,huv,Pi.add_apply,hcut,Pi.add_apply,hu,hv,mul_add]
  map_smul' c u := by
    apply Subtype.ext
    change value C ha (cutoff Γ h ha C g hg hc (c • u)) = c • value C ha (cutoff Γ h ha C g hg hc u)
    apply Lp.ext
    filter_upwards [cutoff_value_ae Γ h ha C g hg hc (c • u),
      cutoff_value_ae Γ h ha C g hg hc u,Lp.coeFn_smul c (value C ha u),
      Lp.coeFn_smul c (value C ha (cutoff Γ h ha C g hg hc u))] with q hcu hu hcs hcut
    have he : value C ha (c • u) = c • value C ha u := rfl
    rw [hcu,he,hcs,Pi.smul_apply,hcut,Pi.smul_apply,hu]
    simp only [smul_eq_mul]
    ring

/-- The multiplier is a continuous linear map for the actual H1 graph topology. -/
def cutoffCLM :
    letI := scalarNormedGroup C ha
    letI := scalarNormedSpace C ha
    ScalarH1 C ha →L[ℝ] ScalarH1 C ha := by
  letI := scalarNormedGroup C ha
  letI := scalarNormedSpace C ha
  let K := (cutoff_bounded Γ h ha C g hg hc).choose
  exact (cutoffLinear Γ h ha C g hg hc).mkContinuous K
    (cutoff_bounded Γ h ha C g hg hc).choose_spec.2

theorem cutoffCLM_apply (u : ScalarH1 C ha) :
    cutoffCLM Γ h ha C g hg hc u = cutoff Γ h ha C g hg hc u := rfl

/-- A nonzero compact smooth scalar gives a nonzero genuinely multiplied H1 value. -/
theorem cutoff_smooth_self_nonzero (q : Ambient Γ) (hq : g q ≠ 0) :
    cutoff Γ h ha C g hg hc (ThinPartAmbientSmoothScalar.smoothH1 Γ h ha C g hg hc) ≠ 0 := by
  letI := chartedSpace Γ h
  letI := analytic_manifold Γ h ha
  letI := ThinPartAmbientVolume.metricVolume_fullSupport Γ h ha
  intro hz
  let u := ThinPartAmbientSmoothScalar.smoothH1 Γ h ha C g hg hc
  have hv : value C ha (cutoff Γ h ha C g hg hc u) = 0 := congrArg (value C ha) hz
  have hcut := cutoff_value_ae Γ h ha C g hg hc u
  have hu : ∀ᵐ x ∂ThinPartAmbientVolume.metricVolume Γ h, value C ha u x = g x :=
    (ThinPartAmbientWeakTests.compact_memLp Γ h ha g hg.continuous hc).coeFn_toLp
  have hae : (fun x => g x*g x) =ᵐ[ThinPartAmbientVolume.metricVolume Γ h] (fun _ => 0) := by
    filter_upwards [hcut,hu,Lp.coeFn_zero ℝ 2 (ThinPartAmbientVolume.metricVolume Γ h)] with x hx hux hz0
    rw [hv,hz0,hux] at hx
    exact hx.symm
  have he : (fun x => g x*g x) = (fun _ => 0) :=
    (Continuous.ae_eq_iff_eq (ThinPartAmbientVolume.metricVolume Γ h)
      (hg.continuous.mul hg.continuous) continuous_const).mp hae
  exact mul_ne_zero hq hq (congrFun he q)

/-- Every actual quotient point admits a compact smooth cutoff with a nonzero H1 multiplier image. -/
theorem exists_nonzero_cutoff (q : Ambient Γ) :
    letI := chartedSpace Γ h
    letI := analytic_manifold Γ h ha
    ∃ (g : Ambient Γ → ℝ) (hg : ContMDiff P IR ∞ g) (hc : HasCompactSupport g),
      g q = 1 ∧ cutoff Γ h ha C g hg hc (ThinPartAmbientSmoothScalar.smoothH1 Γ h ha C g hg hc) ≠ 0 := by
  letI := chartedSpace Γ h
  letI := analytic_manifold Γ h ha
  letI := ThinPartAmbientLocalTests.ambient_t2 Γ h
  letI := ThinPartAmbientLocalTests.ambient_locallyCompact Γ h
  obtain ⟨b,_,hb⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := P) q).mem_iff.mp
    (univ_mem : (univ : Set (Ambient Γ)) ∈ 𝓝 q)
  exact ⟨b,b.contMDiff,b.hasCompactSupport,b.eq_one,
    cutoff_smooth_self_nonzero Γ h ha C b b.contMDiff b.hasCompactSupport q (by rw [b.eq_one]; norm_num)⟩

/-- Genuine period-one cyclic data realize the complete nonzero compact H1 multiplication construction. -/
theorem genuine_cyclic_cutoff :
    let Γ := periodGroup 1
    let h := cyclic_localDisjoint 1
    let ha := cyclic_analytic 1
    let C := ThinPartAmbientL2.canonicalCover Γ h
    let q := ambientProjection Γ (lift 1 (0,0))
    letI := chartedSpace Γ h
    letI := analytic_manifold Γ h ha
    ∃ (g : Ambient Γ → ℝ) (hg : ContMDiff P IR ∞ g) (hc : HasCompactSupport g),
      g q = 1 ∧ cutoff Γ h ha C g hg hc (ThinPartAmbientSmoothScalar.smoothH1 Γ h ha C g hg hc) ≠ 0 :=
  exists_nonzero_cutoff (periodGroup 1) (cyclic_localDisjoint 1) (cyclic_analytic 1)
    (ThinPartAmbientL2.canonicalCover (periodGroup 1) (cyclic_localDisjoint 1))
    (ambientProjection (periodGroup 1) (lift 1 (0,0)))

/-- Finite actual L2 sums agree with pointwise sums a.e., keeping selected representatives explicit. -/
theorem scalar_sum_ae {ι : Type*} (S : Finset ι) (f : ι → ThinPartAmbientWeakGraph.Scalar Γ h) :
    ∀ᵐ q ∂ThinPartAmbientVolume.metricVolume Γ h, (∑ i ∈ S, f i) q = ∑ i ∈ S, f i q := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    filter_upwards [Lp.coeFn_zero ℝ 2 (ThinPartAmbientVolume.metricVolume Γ h)] with q hq
    simpa only [Finset.sum_empty,Pi.zero_apply] using hq
  | @insert i S hi ih =>
    filter_upwards [ih,Lp.coeFn_add (f i) (∑ j ∈ S, f j)] with q hq hqa
    simp only [Finset.sum_insert hi]
    rw [hqa,Pi.add_apply,hq]

/-- A finite smooth partition reconstructs every actual H1 scalar through its bounded multipliers. -/
theorem cutoff_partition_sum {ι : Type*} [Fintype ι] (rho : ι → Ambient Γ → ℝ)
    (hr : ∀ i, letI := chartedSpace Γ h; letI := analytic_manifold Γ h ha; ContMDiff P IR ∞ (rho i))
    (hc' : ∀ i, HasCompactSupport (rho i)) (hsum : ∀ q, ∑ i, rho i q = 1)
    (u : ScalarH1 C ha) : ∑ i, cutoff Γ h ha C (rho i) (hr i) (hc' i) u = u := by
  classical
  letI := scalarNormedGroup C ha
  letI := scalarNormedSpace C ha
  apply Subtype.ext
  change value C ha (∑ i, cutoff Γ h ha C (rho i) (hr i) (hc' i) u) = value C ha u
  have hv : value C ha (∑ i, cutoff Γ h ha C (rho i) (hr i) (hc' i) u) =
      ∑ i, value C ha (cutoff Γ h ha C (rho i) (hr i) (hc' i) u) := by
    calc
      _ = (ThinPartAmbientResolvent.inclusion C ha)
          (∑ i, cutoff Γ h ha C (rho i) (hr i) (hc' i) u) :=
        (ThinPartAmbientResolvent.inclusion_apply C ha _).symm
      _ = ∑ i, (ThinPartAmbientResolvent.inclusion C ha)
          (cutoff Γ h ha C (rho i) (hr i) (hc' i) u) :=
        map_sum (ThinPartAmbientResolvent.inclusion C ha) _ _
      _ = _ := Finset.sum_congr rfl (fun i _ => ThinPartAmbientResolvent.inclusion_apply C ha _)

  rw [hv]
  apply Lp.ext
  filter_upwards [scalar_sum_ae Γ h Finset.univ (fun i => value C ha (cutoff Γ h ha C (rho i) (hr i) (hc' i) u)),
    ae_all_iff.mpr (fun i => cutoff_value_ae Γ h ha C (rho i) (hr i) (hc' i) u)] with q hq hqi
  rw [hq]
  simp_rw [hqi]
  rw [← Finset.sum_mul,hsum,one_mul]

/-- Compactness constructs a genuine finite smooth chart partition and exact H1 localization. -/
theorem finite_chart_localization [CompactSpace (Ambient Γ)] :
    letI := chartedSpace Γ h
    letI := analytic_manifold Γ h ha
    ∃ (t : Finset (Ambient Γ)) (rho : t → Ambient Γ → ℝ)
      (hr : ∀ i, ContMDiff P IR ∞ (rho i)) (hc' : ∀ i, HasCompactSupport (rho i)),
      (∀ i, tsupport (rho i) ⊆ (localChart Γ h i.val.out).source) ∧
      (∀ q, ∑ i, rho i q = 1) ∧
      (∀ u : ScalarH1 C ha, ∑ i, cutoff Γ h ha C (rho i) (hr i) (hc' i) u = u) := by
  classical
  letI := chartedSpace Γ h
  letI := analytic_manifold Γ h ha
  letI := ThinPartAmbientLocalTests.ambient_t2 Γ h
  letI := ThinPartAmbientLocalTests.ambient_sigmaCompact Γ h
  have hcover : (univ : Set (Ambient Γ)) ⊆ ⋃ q : Ambient Γ, (localChart Γ h q.out).source := by
    intro q _
    refine mem_iUnion.mpr ⟨q,?_⟩
    have hh := localChart_cover Γ h q.out
    change Quotient.mk'' q.out ∈ (localChart Γ h q.out).source at hh
    simpa only [Quotient.out_eq] using hh
  obtain ⟨t,ht⟩ := isCompact_univ.elim_finite_subcover
    (fun q : Ambient Γ => (localChart Γ h q.out).source)
    (fun q => (localChart Γ h q.out).open_source) hcover
  let U : t → Set (Ambient Γ) := fun i => (localChart Γ h i.val.out).source
  have hUcover : (univ : Set (Ambient Γ)) ⊆ ⋃ i, U i := by
    intro q hq
    obtain ⟨i,hi⟩ := mem_iUnion.mp (ht hq)
    obtain ⟨hit,hqi⟩ := mem_iUnion.mp hi
    exact mem_iUnion.mpr ⟨⟨i,hit⟩,hqi⟩
  obtain ⟨rho,hrho⟩ := SmoothPartitionOfUnity.exists_isSubordinate P isClosed_univ
    U (fun i => (localChart Γ h i.val.out).open_source) hUcover
  have hr (i : t) : ContMDiff P IR ∞ (rho i) := (rho i).contMDiff
  have hcompact (i : t) : HasCompactSupport (rho i) :=
    isCompact_univ.of_isClosed_subset (isClosed_tsupport _) (subset_univ _)
  have hsum (q : Ambient Γ) : ∑ i : t, rho i q = 1 := by
    have hh := rho.sum_eq_one (mem_univ q)
    rwa [finsum_eq_sum_of_fintype] at hh
  exact ⟨t,(fun i => rho i),hr,hcompact,hrho,hsum,
    cutoff_partition_sum Γ h ha C _ hr hcompact hsum⟩

end Bolza.ThinPartH1Cutoff
