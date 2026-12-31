/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThinPartAmbientL2

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Bolza.ThinPartAmbientWeakGraph
open Topology MeasureTheory Set Filter Bundle
open scoped UpperHalfPlane ENNReal ContDiff Manifold InnerProductSpace
open ThinPartFermi ThinPartEmbeddedCollar ThinPartAmbientCharts
local notation "P" => 𝓘(ℝ, Plane)
variable (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ)
abbrev Scalar := ThinPartAmbientL2.Scalar Γ h
/-- Actual value and two normalized tangent L2 slots, with the Hilbert sum norm. -/
abbrev State := PiLp 2 (fun _ : Fin 3 => Scalar Γ h)

def assemble (u r a : Scalar Γ h) : State Γ h := WithLp.toLp 2 ![u,r,a]

theorem state_eta (s : State Γ h) : assemble Γ h (s 0) (s 1) (s 2) = s := by
  apply (WithLp.equiv 2 _).injective
  funext i
  fin_cases i <;> rfl

theorem assemble_inner (u r a v b c : Scalar Γ h) :
    inner ℝ (assemble Γ h u r a) (assemble Γ h v b c) =
      inner ℝ u v+inner ℝ r b+inner ℝ a c := by
  simp [PiLp.inner_apply,assemble,Fin.sum_univ_succ,add_assoc]

theorem assemble_norm_sq (u r a : Scalar Γ h) :
    ‖assemble Γ h u r a‖^2 = ‖u‖^2+‖r‖^2+‖a‖^2 := by
  rw [← real_inner_self_eq_norm_sq,assemble_inner]
  simp only [real_inner_self_eq_norm_sq]

def gradientSlots (s : State Γ h) : ThinPartAmbientL2.Tangent Γ h := WithLp.toLp 2 ![s 1,s 2]

variable {Γ h} (C : ThinPartAmbientL2.Cover Γ h) (ha : AnalyticAction Γ)

def gradientField (s : State Γ h) : Ambient Γ → Plane := C.realization ha (gradientSlots Γ h s)

theorem gradient_measurable (s : State Γ h) :
    letI := chartedSpace Γ h
    letI := analytic_manifold Γ h ha
    @Measurable (Ambient Γ) (TangentBundle P (Ambient Γ)) inferInstance (borel _)
      (fun q => (⟨q,gradientField C ha s q⟩ : TangentBundle P (Ambient Γ))) :=
  C.realization_measurable ha _

open scoped Bundle in
theorem gradient_pairing (s : State Γ h) (X : Ambient Γ → Plane) (q : Ambient Γ) :
    letI := chartedSpace Γ h
    letI := analytic_manifold Γ h ha
    letI : RiemannianBundle (fun q : Ambient Γ => TangentSpace P q) := ThinPartAmbientMetric.bundle Γ h ha
    @inner ℝ (TangentSpace P q) _ (gradientField C ha s q) (X q) =
      s 1 q*(C.components ha X q).1+s 2 q*(C.components ha X q).2 :=
  C.realization_pairing ha _ X q

open scoped Bundle in
theorem gradient_energy (s : State Γ h) :
    letI := chartedSpace Γ h
    letI := analytic_manifold Γ h ha
    letI : RiemannianBundle (fun q : Ambient Γ => TangentSpace P q) := ThinPartAmbientMetric.bundle Γ h ha
    Integrable (fun q => @norm (TangentSpace P q) _ (gradientField C ha s q)^2)
      (ThinPartAmbientVolume.metricVolume Γ h) ∧
    (∫ q, @norm (TangentSpace P q) _ (gradientField C ha s q)^2 ∂ThinPartAmbientVolume.metricVolume Γ h) =
      ‖s 1‖^2+‖s 2‖^2 := by
  letI := chartedSpace Γ h
  letI := analytic_manifold Γ h ha
  letI : RiemannianBundle (fun q : Ambient Γ => TangentSpace P q) := ThinPartAmbientMetric.bundle Γ h ha
  have he := C.realization_energy ha (gradientSlots Γ h s)
  exact ⟨he.1,he.2.trans (ThinPartAmbientL2.tangent_norm_sq Γ h _)⟩

/-- Actual divergence and normalized tangent component loads; all are derived L2. -/
def testState (X : ThinPartAmbientWeakTests.TestField Γ h ha) : State Γ h :=
  assemble Γ h ((ThinPartAmbientWeakTests.divergence_memLp Γ h ha X).toLp (ThinPartAmbientDivergence.divergence Γ h X.field))
    ((C.test_components_memLp ha X).1.toLp (fun q => (C.components ha X.field q).1))
    ((C.test_components_memLp ha X).2.toLp (fun q => (C.components ha X.field q).2))

def weakFunctional (X : ThinPartAmbientWeakTests.TestField Γ h ha) : State Γ h →L[ℝ] ℝ :=
  innerSL ℝ (testState C ha X)

/-- Explicit continuous distributional constraints, without a scalar H1 identification. -/
def weakGraph : ClosedSubmodule ℝ (State Γ h) where
  carrier := {s | ∀ X : ThinPartAmbientWeakTests.TestField Γ h ha, weakFunctional C ha X s = 0}
  zero_mem' := by intro X; exact map_zero _
  add_mem' := by intro s t hs ht X; rw [map_add,hs X,ht X,add_zero]
  smul_mem' := by intro c s hs X; rw [map_smul,hs X,smul_zero]
  isClosed' := by
    have hc : IsClosed (⋂ X : ThinPartAmbientWeakTests.TestField Γ h ha,
        ((weakFunctional C ha X).ker : Set (State Γ h))) :=
      isClosed_iInter (fun X => (weakFunctional C ha X).isClosed_ker)
    convert hc using 1
    ext s
    simp

theorem weakGraph_mem (s : State Γ h) :
    s ∈ weakGraph C ha ↔ ∀ X : ThinPartAmbientWeakTests.TestField Γ h ha, weakFunctional C ha X s = 0 := Iff.rfl

theorem weakGraph_closed : IsClosed (weakGraph C ha : Set (State Γ h)) := (weakGraph C ha).isClosed'

theorem weakGraph_complete : CompleteSpace (weakGraph C ha) := inferInstance

def graphInnerProduct : InnerProductSpace ℝ (weakGraph C ha) := inferInstance

/-- The actual scalar value map is continuous; injectivity is still a separate obligation. -/
def valueMap : weakGraph C ha →L[ℝ] Scalar Γ h :=
  (PiLp.proj 2 (fun _ : Fin 3 => Scalar Γ h) 0).comp (weakGraph C ha).subtypeL

theorem valueMap_apply (s : weakGraph C ha) : valueMap C ha s = (s : State Γ h) 0 := rfl

theorem valueMap_bound (s : weakGraph C ha) : ‖valueMap C ha s‖ ≤ ‖s‖ :=
  PiLp.norm_apply_le (s : State Γ h) 0

/-- Actual scalar L2 pairings against a genuine L2 test load. -/
theorem scalar_pair (f : Ambient Γ → ℝ) (hf : MemLp f 2 (ThinPartAmbientVolume.metricVolume Γ h))
    (u : Scalar Γ h) : inner ℝ (hf.toLp f) u = ∫ q, f q*u q ∂ThinPartAmbientVolume.metricVolume Γ h := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp] with q hq
  rw [hq]
  simp [mul_comm]

open scoped Bundle in
theorem pairing_integrable (s : State Γ h) (X : ThinPartAmbientWeakTests.TestField Γ h ha) :
    letI := chartedSpace Γ h
    letI := analytic_manifold Γ h ha
    letI : RiemannianBundle (fun q : Ambient Γ => TangentSpace P q) := ThinPartAmbientMetric.bundle Γ h ha
    Integrable (fun q => @inner ℝ (TangentSpace P q) _ (gradientField C ha s q) (X.field q))
      (ThinPartAmbientVolume.metricVolume Γ h) := C.test_pairing_integrable ha _ X

/-- The value-divergence product is genuinely integrable for every L2 value. -/
theorem value_product_integrable (s : State Γ h) (X : ThinPartAmbientWeakTests.TestField Γ h ha) :
    Integrable (fun q => s 0 q*ThinPartAmbientDivergence.divergence Γ h X.field q)
      (ThinPartAmbientVolume.metricVolume Γ h) :=
  (Lp.memLp (s 0)).integrable_mul (ThinPartAmbientWeakTests.divergence_memLp Γ h ha X)

open scoped Bundle in
/-- Every graph constraint is the literal intrinsic-divergence/installed-inner weak identity. -/
theorem weakFunctional_integral (s : State Γ h) (X : ThinPartAmbientWeakTests.TestField Γ h ha) :
    letI := chartedSpace Γ h
    letI := analytic_manifold Γ h ha
    letI : RiemannianBundle (fun q : Ambient Γ => TangentSpace P q) := ThinPartAmbientMetric.bundle Γ h ha
    weakFunctional C ha X s =
      (∫ q, s 0 q*ThinPartAmbientDivergence.divergence Γ h X.field q ∂ThinPartAmbientVolume.metricVolume Γ h)+
      (∫ q, @inner ℝ (TangentSpace P q) _ (gradientField C ha s q) (X.field q) ∂ThinPartAmbientVolume.metricVolume Γ h) := by
  letI := chartedSpace Γ h
  letI := analytic_manifold Γ h ha
  letI : RiemannianBundle (fun q : Ambient Γ => TangentSpace P q) := ThinPartAmbientMetric.bundle Γ h ha
  change inner ℝ (testState C ha X) s = _
  conv_lhs => rw [← state_eta Γ h s,testState,assemble_inner]
  rw [scalar_pair (Γ := Γ) (h := h),scalar_pair (Γ := Γ) (h := h),scalar_pair (Γ := Γ) (h := h)]
  simp_rw [gradient_pairing]
  have hi1 : Integrable (fun q => s 1 q*(C.components ha X.field q).1) (ThinPartAmbientVolume.metricVolume Γ h) :=
    (Lp.memLp (s 1)).integrable_mul (C.test_components_memLp ha X).1
  have hi2 : Integrable (fun q => s 2 q*(C.components ha X.field q).2) (ThinPartAmbientVolume.metricVolume Γ h) :=
    (Lp.memLp (s 2)).integrable_mul (C.test_components_memLp ha X).2
  rw [integral_add hi1 hi2]
  have hc (f g : Ambient Γ → ℝ) : (∫ q, f q*g q ∂ThinPartAmbientVolume.metricVolume Γ h) =
      ∫ q, g q*f q ∂ThinPartAmbientVolume.metricVolume Γ h := by
    congr 1
    funext q
    ring
  rw [hc (ThinPartAmbientDivergence.divergence Γ h X.field),hc (fun q => (C.components ha X.field q).1),
    hc (fun q => (C.components ha X.field q).2)]
  ring

open scoped Bundle in
theorem weakGraph_iff_manifold (s : State Γ h) :
    letI := chartedSpace Γ h
    letI := analytic_manifold Γ h ha
    letI : RiemannianBundle (fun q : Ambient Γ => TangentSpace P q) := ThinPartAmbientMetric.bundle Γ h ha
    s ∈ weakGraph C ha ↔ ∀ X : ThinPartAmbientWeakTests.TestField Γ h ha,
      (∫ q, s 0 q*ThinPartAmbientDivergence.divergence Γ h X.field q ∂ThinPartAmbientVolume.metricVolume Γ h) =
      -(∫ q, @inner ℝ (TangentSpace P q) _ (gradientField C ha s q) (X.field q) ∂ThinPartAmbientVolume.metricVolume Γ h) := by
  letI := chartedSpace Γ h
  letI := analytic_manifold Γ h ha
  letI : RiemannianBundle (fun q : Ambient Γ => TangentSpace P q) := ThinPartAmbientMetric.bundle Γ h ha
  rw [weakGraph_mem]
  simp_rw [weakFunctional_integral,eq_neg_iff_add_eq_zero]

open scoped Bundle in
theorem graph_norm_energy (s : weakGraph C ha) :
    letI := chartedSpace Γ h
    letI := analytic_manifold Γ h ha
    letI : RiemannianBundle (fun q : Ambient Γ => TangentSpace P q) := ThinPartAmbientMetric.bundle Γ h ha
    ‖s‖^2 = ‖valueMap C ha s‖^2+
      ∫ q, @norm (TangentSpace P q) _ (gradientField C ha (s : State Γ h) q)^2 ∂ThinPartAmbientVolume.metricVolume Γ h := by
  letI := chartedSpace Γ h
  letI := analytic_manifold Γ h ha
  letI : RiemannianBundle (fun q : Ambient Γ => TangentSpace P q) := ThinPartAmbientMetric.bundle Γ h ha
  rw [(gradient_energy C ha (s : State Γ h)).2,valueMap_apply]
  change ‖(s : State Γ h)‖^2 = _
  conv_lhs => rw [← state_eta Γ h (s : State Γ h),assemble_norm_sq]
  ring

/-- Encode actual measurable square-integrable tangent data; no weak identity is assumed here. -/
def stateOfField (u : Scalar Γ h) (V : Ambient Γ → Plane) :
    letI := chartedSpace Γ h
    letI := analytic_manifold Γ h ha
    letI : RiemannianBundle (fun q : Ambient Γ => TangentSpace P q) := ThinPartAmbientMetric.bundle Γ h ha
    (@Measurable (Ambient Γ) (TangentBundle P (Ambient Γ)) inferInstance (borel _)
      (fun q => (⟨q,V q⟩ : TangentBundle P (Ambient Γ)))) →
    Integrable (fun q => @norm (TangentSpace P q) _ (V q)^2) (ThinPartAmbientVolume.metricVolume Γ h) → State Γ h := by
  letI := chartedSpace Γ h
  letI := analytic_manifold Γ h ha
  letI : RiemannianBundle (fun q : Ambient Γ => TangentSpace P q) := ThinPartAmbientMetric.bundle Γ h ha
  intro hV hE
  let hm := C.components_memLp ha V hV hE
  exact assemble Γ h u (hm.1.toLp (fun q => (C.components ha V q).1)) (hm.2.toLp (fun q => (C.components ha V q).2))

/-- The actual value slot of every encoded tangent datum is exactly the supplied L2 value. -/
theorem stateOfField_value (u : Scalar Γ h) (V : Ambient Γ → Plane) :
    letI := chartedSpace Γ h
    letI := analytic_manifold Γ h ha
    letI : RiemannianBundle (fun q : Ambient Γ => TangentSpace P q) := ThinPartAmbientMetric.bundle Γ h ha
    ∀ hV hE, (stateOfField C ha u V hV hE) 0 = u := by
  letI := chartedSpace Γ h
  letI := analytic_manifold Γ h ha
  letI : RiemannianBundle (fun q : Ambient Γ => TangentSpace P q) := ThinPartAmbientMetric.bundle Γ h ha
  intro hV hE
  rfl

open scoped Bundle in
theorem stateOfField_gradient (u : Scalar Γ h) (V : Ambient Γ → Plane) :
    letI := chartedSpace Γ h
    letI := analytic_manifold Γ h ha
    letI : RiemannianBundle (fun q : Ambient Γ => TangentSpace P q) := ThinPartAmbientMetric.bundle Γ h ha
    ∀ hV hE, ∀ᵐ q ∂ThinPartAmbientVolume.metricVolume Γ h,
      gradientField C ha (stateOfField C ha u V hV hE) q = V q := by
  letI := chartedSpace Γ h
  letI := analytic_manifold Γ h ha
  letI : RiemannianBundle (fun q : Ambient Γ => TangentSpace P q) := ThinPartAmbientMetric.bundle Γ h ha
  intro hV hE
  have hm := C.components_memLp ha V hV hE
  filter_upwards [hm.1.coeFn_toLp,hm.2.coeFn_toLp] with q hq hq'
  change C.field ha (fun q => ((hm.1.toLp _) q,(hm.2.toLp _) q)) q = V q
  obtain ⟨n,hn⟩ := C.mem_cell q
  rw [C.field_of_mem ha _ hn,hq,hq']
  change ThinPartAmbientL2.localField Γ h ha (C.point n) q (C.components ha V q) = V q
  rw [C.components_of_mem ha V hn]
  exact (ThinPartAmbientL2.local_inverse Γ h ha (C.point n) q (C.cell_subset n hn) (V q)).2

open scoped Bundle in
/-- Actual weak-gradient data enter the closed graph through the literal manifold identity. -/
theorem stateOfField_mem (u : Scalar Γ h) (V : Ambient Γ → Plane) :
    letI := chartedSpace Γ h
    letI := analytic_manifold Γ h ha
    letI : RiemannianBundle (fun q : Ambient Γ => TangentSpace P q) := ThinPartAmbientMetric.bundle Γ h ha
    ∀ hV hE, (∀ X : ThinPartAmbientWeakTests.TestField Γ h ha,
      (∫ q, u q*ThinPartAmbientDivergence.divergence Γ h X.field q ∂ThinPartAmbientVolume.metricVolume Γ h) =
      -(∫ q, @inner ℝ (TangentSpace P q) _ (V q) (X.field q) ∂ThinPartAmbientVolume.metricVolume Γ h)) →
      stateOfField C ha u V hV hE ∈ weakGraph C ha := by
  letI := chartedSpace Γ h
  letI := analytic_manifold Γ h ha
  letI : RiemannianBundle (fun q : Ambient Γ => TangentSpace P q) := ThinPartAmbientMetric.bundle Γ h ha
  intro hV hE hw
  apply (weakGraph_iff_manifold C ha _).mpr
  intro X
  change (∫ q, u q*ThinPartAmbientDivergence.divergence Γ h X.field q ∂ThinPartAmbientVolume.metricVolume Γ h) = _
  rw [hw X]
  congr 1
  apply integral_congr_ae
  filter_upwards [stateOfField_gradient C ha u V hV hE] with q hq
  rw [hq]

/-- The literal scalar value range; its inherited L2 norm is not asserted to be complete. -/
def valueDomain : Submodule ℝ (Scalar Γ h) := (valueMap C ha).toLinearMap.range

open scoped Bundle in
/-- The scalar range is exactly existence of an actual Borel L2 tangent weak gradient.
Completeness is proved for the graph, not yet transported to this scalar range. -/
theorem valueDomain_iff_manifold (u : Scalar Γ h) :
    letI := chartedSpace Γ h
    letI := analytic_manifold Γ h ha
    letI : RiemannianBundle (fun q : Ambient Γ => TangentSpace P q) := ThinPartAmbientMetric.bundle Γ h ha
    u ∈ valueDomain C ha ↔ ∃ V : Ambient Γ → Plane,
      (@Measurable (Ambient Γ) (TangentBundle P (Ambient Γ)) inferInstance (borel _)
        (fun q => (⟨q,V q⟩ : TangentBundle P (Ambient Γ)))) ∧
      Integrable (fun q => @norm (TangentSpace P q) _ (V q)^2) (ThinPartAmbientVolume.metricVolume Γ h) ∧
      ∀ X : ThinPartAmbientWeakTests.TestField Γ h ha,
        Integrable (fun q => u q*ThinPartAmbientDivergence.divergence Γ h X.field q) (ThinPartAmbientVolume.metricVolume Γ h) ∧
        Integrable (fun q => @inner ℝ (TangentSpace P q) _ (V q) (X.field q)) (ThinPartAmbientVolume.metricVolume Γ h) ∧
        (∫ q, u q*ThinPartAmbientDivergence.divergence Γ h X.field q ∂ThinPartAmbientVolume.metricVolume Γ h) =
        -(∫ q, @inner ℝ (TangentSpace P q) _ (V q) (X.field q) ∂ThinPartAmbientVolume.metricVolume Γ h) := by
  letI := chartedSpace Γ h
  letI := analytic_manifold Γ h ha
  letI : RiemannianBundle (fun q : Ambient Γ => TangentSpace P q) := ThinPartAmbientMetric.bundle Γ h ha
  constructor
  · rintro ⟨s,rfl⟩
    refine ⟨gradientField C ha (s : State Γ h),gradient_measurable C ha _,(gradient_energy C ha _).1,fun X => ?_⟩
    exact ⟨value_product_integrable ha (s : State Γ h) X,pairing_integrable C ha (s : State Γ h) X,
      (weakGraph_iff_manifold C ha (s : State Γ h)).mp s.property X⟩
  · rintro ⟨V,hV,hE,hw⟩
    refine ⟨⟨stateOfField C ha u V hV hE,stateOfField_mem C ha u V hV hE (fun X => (hw X).2.2)⟩,?_⟩
    rfl

/-- The actual scalar weak domain is independent of the selected countable Borel frame. -/
theorem valueDomain_eq (D : ThinPartAmbientL2.Cover Γ h) : valueDomain C ha = valueDomain D ha := by
  letI := chartedSpace Γ h
  letI := analytic_manifold Γ h ha
  letI : RiemannianBundle (fun q : Ambient Γ => TangentSpace P q) := ThinPartAmbientMetric.bundle Γ h ha
  ext u
  rw [valueDomain_iff_manifold C ha,valueDomain_iff_manifold D ha]

variable (ell : ℝ) [NeZero ell]

def trialValue (hell : 0 < ell) (hΓ : periodGroup ell ≤ Γ) (W : ℝ) (hsep : Separated ell Γ W)
    (w : ℝ) (hw : 0 < w) : Scalar Γ h :=
  (ThinPartCollarWeakExtension.trialExtension_memLp ell Γ hell h ha hΓ W hsep w hw).toLp
    (zeroExtension ell Γ hΓ W hsep (ThinPartFermiQuotient.trial ell (NeZero.ne ell) w))

/-- Encode the previously proved actual zero-extended tangent field. -/
def trialState (hell : 0 < ell) (hΓ : periodGroup ell ≤ Γ) (W : ℝ) (hsep : Separated ell Γ W)
    (w : ℝ) (hw : 0 < w) : State Γ h :=
  stateOfField C ha (trialValue (h := h) ha ell hell hΓ W hsep w hw)
    (ThinPartCollarWeakExtension.gradientExtension ell Γ h hΓ W hsep w)
    (ThinPartCollarWeakExtension.gradientExtension_measurable ell Γ h ha hΓ W hsep w)
    (ThinPartCollarWeakExtension.gradientExtension_energy_integrable ell Γ hell h ha hΓ W hsep w)

open scoped Bundle in
theorem trialGradient_ae (hell : 0 < ell) (hΓ : periodGroup ell ≤ Γ) (W : ℝ)
    (hsep : Separated ell Γ W) (w : ℝ) (hw : 0 < w) :
    ∀ᵐ q ∂ThinPartAmbientVolume.metricVolume Γ h,
      gradientField C ha (trialState C ha ell hell hΓ W hsep w hw) q =
        ThinPartCollarWeakExtension.gradientExtension ell Γ h hΓ W hsep w q :=
  stateOfField_gradient C ha _ _ _ _

/-- Admission is derived from the actual full ambient-volume manifold weak identity. -/
theorem trialState_mem (hell : 0 < ell) (hΓ : periodGroup ell ≤ Γ) (W : ℝ)
    (hsep : Separated ell Γ W) (w : ℝ) (hw : 0 < w) (hwW : w < W) :
    trialState C ha ell hell hΓ W hsep w hw ∈ weakGraph C ha := by
  letI := chartedSpace Γ h
  letI := analytic_manifold Γ h ha
  letI : RiemannianBundle (fun q : Ambient Γ => TangentSpace P q) := ThinPartAmbientMetric.bundle Γ h ha
  apply stateOfField_mem C ha
  intro X
  have hwk := ThinPartCollarWeakExtension.weak_installed_pairing ell Γ hell h ha hΓ W hsep w hw hwW X.field X.regular
  rw [← hwk]
  apply integral_congr_ae
  filter_upwards [(ThinPartCollarWeakExtension.trialExtension_memLp ell Γ hell h ha hΓ W hsep w hw).coeFn_toLp] with q hq
  change (trialValue (h := h) ha ell hell hΓ W hsep w hw) q = _ at hq
  rw [hq]

/-- The admitted class has the literal scalar trial as its value, modulo the actual L2 relation. -/
def trialElement (hell : 0 < ell) (hΓ : periodGroup ell ≤ Γ) (W : ℝ)
    (hsep : Separated ell Γ W) (w : ℝ) (hw : 0 < w) (hwW : w < W) : weakGraph C ha :=
  ⟨trialState C ha ell hell hΓ W hsep w hw,trialState_mem C ha ell hell hΓ W hsep w hw hwW⟩

theorem trialElement_value (hell : 0 < ell) (hΓ : periodGroup ell ≤ Γ) (W : ℝ)
    (hsep : Separated ell Γ W) (w : ℝ) (hw : 0 < w) (hwW : w < W) :
    valueMap C ha (trialElement C ha ell hell hΓ W hsep w hw hwW) = trialValue (h := h) ha ell hell hΓ W hsep w hw := rfl

theorem trialValue_norm_sq (hell : 0 < ell) (hΓ : periodGroup ell ≤ Γ) (W : ℝ)
    (hsep : Separated ell Γ W) (w : ℝ) (hw : 0 < w) (hwW : w < W) :
    ‖trialValue (h := h) ha ell hell hΓ W hsep w hw‖^2 = ell*w := by
  rw [ThinPartAmbientL2.scalar_norm_sq Γ h]
  have hm := ThinPartCollarWeakExtension.trialExtension_memLp ell Γ hell h ha hΓ W hsep w hw
  have he : (∫ q, (trialValue (h := h) ha ell hell hΓ W hsep w hw q)^2 ∂ThinPartAmbientVolume.metricVolume Γ h) =
      ∫ q, (zeroExtension ell Γ hΓ W hsep (ThinPartFermiQuotient.trial ell (NeZero.ne ell) w) q)^2
        ∂ThinPartAmbientVolume.metricVolume Γ h := by
    apply integral_congr_ae
    filter_upwards [hm.coeFn_toLp] with q hq
    change (trialValue (h := h) ha ell hell hΓ W hsep w hw) q = _ at hq
    rw [hq]
  exact he.trans (ThinPartCollarWeakExtension.trialExtension_mass ell Γ hell h ha hΓ W hsep w hw hwW)

open scoped Bundle in
theorem trialElement_norm_sq (hell : 0 < ell) (hΓ : periodGroup ell ≤ Γ) (W : ℝ)
    (hsep : Separated ell Γ W) (w : ℝ) (hw : 0 < w) (hwW : w < W) :
    ‖trialElement C ha ell hell hΓ W hsep w hw hwW‖^2 =
      ell*w+ell*(∫ r in -w..w, deriv (ThinPartCollarIntegrals.psi w) r^2*Real.cosh r) := by
  letI := chartedSpace Γ h
  letI := analytic_manifold Γ h ha
  letI : RiemannianBundle (fun q : Ambient Γ => TangentSpace P q) := ThinPartAmbientMetric.bundle Γ h ha
  rw [graph_norm_energy,trialElement_value,trialValue_norm_sq (h := h) ha ell hell hΓ W hsep w hw hwW]
  have he : (∫ q, @norm (TangentSpace P q) _ (gradientField C ha (trialState C ha ell hell hΓ W hsep w hw) q)^2
      ∂ThinPartAmbientVolume.metricVolume Γ h) =
      ∫ q, @norm (TangentSpace P q) _ (ThinPartCollarWeakExtension.gradientExtension ell Γ h hΓ W hsep w q)^2
        ∂ThinPartAmbientVolume.metricVolume Γ h := by
    apply integral_congr_ae
    filter_upwards [trialGradient_ae C ha ell hell hΓ W hsep w hw] with q hq
    rw [hq]
  exact congrArg (fun E : ℝ => ell*w+E)
    (he.trans (ThinPartCollarWeakExtension.gradientExtension_energy ell Γ hell h ha hΓ W hsep w hw hwW))

theorem trialElement_norm_upper (hell : 0 < ell) (hΓ : periodGroup ell ≤ Γ) (W : ℝ)
    (hsep : Separated ell Γ W) (w : ℝ) (hw : 0 < w) (hwW : w < W) :
    ‖trialElement C ha ell hell hΓ W hsep w hw hwW‖^2 ≤ ell*w*(3/2+Real.pi^2/(4*w^2)) := by
  rw [trialElement_norm_sq]
  have hb := ThinPartCollarIntegrals.energy_upper w hw
  have hh := mul_le_mul_of_nonneg_left hb hell.le
  nlinarith

theorem trialElement_ne_zero (hell : 0 < ell) (hΓ : periodGroup ell ≤ Γ) (W : ℝ)
    (hsep : Separated ell Γ W) (w : ℝ) (hw : 0 < w) (hwW : w < W) :
    trialElement C ha ell hell hΓ W hsep w hw hwW ≠ 0 := by
  intro hz
  have hv : trialValue (h := h) ha ell hell hΓ W hsep w hw = 0 :=
    (congrArg (valueMap C ha) hz).trans ((valueMap C ha).map_zero)
  have hn := trialValue_norm_sq (h := h) ha ell hell hΓ W hsep w hw hwW
  rw [hv,norm_zero,zero_pow (by norm_num : (2 : ℕ) ≠ 0)] at hn
  exact (ne_of_gt (mul_pos hell hw)) hn.symm

theorem trialValue_mem (hell : 0 < ell) (hΓ : periodGroup ell ≤ Γ) (W : ℝ)
    (hsep : Separated ell Γ W) (w : ℝ) (hw : 0 < w) (hwW : w < W) :
    trialValue (h := h) ha ell hell hΓ W hsep w hw ∈ valueDomain C ha :=
  ⟨trialElement C ha ell hell hΓ W hsep w hw hwW,rfl⟩

/-- The actual cyclic action gives a nonzero complete-graph element with scalar mass one. -/
theorem genuine_cyclic_trial :
    let C := ThinPartAmbientL2.canonicalCover (periodGroup 1) (cyclic_localDisjoint 1)
    ∃ s : weakGraph C (cyclic_analytic 1), s ≠ 0 ∧ ‖valueMap C (cyclic_analytic 1) s‖^2 = 1 := by
  let C := ThinPartAmbientL2.canonicalCover (periodGroup 1) (cyclic_localDisjoint 1)
  let s := trialElement C (cyclic_analytic 1) 1 zero_lt_one le_rfl 2 (cyclic_separated 1 2) 1 zero_lt_one (by norm_num)
  refine ⟨s,trialElement_ne_zero C (cyclic_analytic 1) 1 zero_lt_one le_rfl 2 (cyclic_separated 1 2) 1 zero_lt_one (by norm_num),?_⟩
  rw [trialElement_value]
  simpa using trialValue_norm_sq (h := cyclic_localDisjoint 1) (cyclic_analytic 1) 1 zero_lt_one le_rfl 2 (cyclic_separated 1 2) 1 zero_lt_one (by norm_num)

end Bolza.ThinPartAmbientWeakGraph
