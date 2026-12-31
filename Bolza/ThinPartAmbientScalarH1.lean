/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThinPartAmbientLocalTests

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Bolza.ThinPartAmbientScalarH1
open Topology MeasureTheory Set Filter Bundle
open scoped UpperHalfPlane ENNReal ContDiff Manifold InnerProductSpace
open ThinPartFermi ThinPartEmbeddedCollar ThinPartAmbientCharts
local notation "P" => 𝓘(ℝ, Plane)
variable {Γ : Subgroup (ℍ ≃ᵢ ℍ)} {h : LocalDisjoint Γ}
variable (C : ThinPartAmbientL2.Cover Γ h) (ha : AnalyticAction Γ)

/-- Actual scalar weak domain and complete graph are algebraically identical by derived uniqueness. -/
def scalarEquiv : ThinPartAmbientWeakGraph.weakGraph C ha ≃ₗ[ℝ] ThinPartAmbientWeakGraph.valueDomain C ha :=
  LinearEquiv.ofInjective (ThinPartAmbientWeakGraph.valueMap C ha).toLinearMap
    (ThinPartAmbientLocalTests.value_injective C ha)

/-- A scalar-domain type synonym gives H1 its graph topology without overriding L2 instances. -/
def ScalarH1 : Type := ↥(ThinPartAmbientWeakGraph.valueDomain C ha)

def scalarH1AddCommGroup : AddCommGroup (ScalarH1 C ha) :=
  inferInstanceAs (AddCommGroup (ThinPartAmbientWeakGraph.valueDomain C ha))
attribute [instance] scalarH1AddCommGroup

def scalarH1Module : Module ℝ (ScalarH1 C ha) :=
  inferInstanceAs (Module ℝ (ThinPartAmbientWeakGraph.valueDomain C ha))
attribute [instance] scalarH1Module

def scalarH1Equiv : ThinPartAmbientWeakGraph.weakGraph C ha ≃ₗ[ℝ] ScalarH1 C ha :=
  scalarEquiv C ha

/-- Transport the graph norm to the literal scalar domain; this is not its inherited L2 norm. -/
def scalarNormedGroup : NormedAddCommGroup (ScalarH1 C ha) :=
  NormedAddCommGroup.induced _ _ (scalarH1Equiv C ha).symm (scalarH1Equiv C ha).symm.injective

def scalarNormedSpace :
    letI := scalarNormedGroup C ha
    NormedSpace ℝ (ScalarH1 C ha) := by
  letI := scalarNormedGroup C ha
  exact NormedSpace.induced ℝ _ _ (scalarH1Equiv C ha).symm

def scalarInnerProduct :
    letI := scalarNormedGroup C ha
    InnerProductSpace ℝ (ScalarH1 C ha) := by
  letI := scalarNormedGroup C ha
  exact InnerProductSpace.induced (scalarH1Equiv C ha).symm

/-- Actual scalar H1 and the complete weak graph are linearly isometric for the graph norm. -/
def scalarIsometry :
    letI := scalarNormedGroup C ha
    letI := scalarNormedSpace C ha
    ScalarH1 C ha ≃ₗᵢ[ℝ] ThinPartAmbientWeakGraph.weakGraph C ha := by
  letI := scalarNormedGroup C ha
  letI := scalarNormedSpace C ha
  exact { (scalarH1Equiv C ha).symm with norm_map' := fun _ => rfl }

theorem scalar_complete :
    letI := scalarNormedGroup C ha
    CompleteSpace (ScalarH1 C ha) := by
  letI := scalarNormedGroup C ha
  letI := scalarNormedSpace C ha
  exact (scalarIsometry C ha).toIsometryEquiv.completeSpace

open scoped Bundle in
/-- The scalar-domain norm is actual L2 value norm plus installed tangent-gradient energy. -/
theorem scalar_norm_energy (u : ScalarH1 C ha) :
    letI := scalarNormedGroup C ha
    letI := chartedSpace Γ h
    letI := analytic_manifold Γ h ha
    letI : RiemannianBundle (fun q : Ambient Γ => TangentSpace P q) := ThinPartAmbientMetric.bundle Γ h ha
    ‖u‖^2 = ‖((show ThinPartAmbientWeakGraph.valueDomain C ha from u) : ThinPartAmbientWeakGraph.Scalar Γ h)‖^2+
      ∫ q, @norm (TangentSpace P q) _ (ThinPartAmbientWeakGraph.gradientField C ha ((scalarH1Equiv C ha).symm u : ThinPartAmbientWeakGraph.State Γ h) q)^2
        ∂ThinPartAmbientVolume.metricVolume Γ h := by
  letI := scalarNormedGroup C ha
  letI := chartedSpace Γ h
  letI := analytic_manifold Γ h ha
  letI : RiemannianBundle (fun q : Ambient Γ => TangentSpace P q) := ThinPartAmbientMetric.bundle Γ h ha
  have hv : ThinPartAmbientWeakGraph.valueMap C ha ((scalarH1Equiv C ha).symm u) =
      ((show ThinPartAmbientWeakGraph.valueDomain C ha from u) : ThinPartAmbientWeakGraph.Scalar Γ h) :=
    LinearEquiv.ofInjective_symm_apply (h := ThinPartAmbientLocalTests.value_injective C ha) _ _
  change ‖(scalarH1Equiv C ha).symm u‖^2 = _
  rw [ThinPartAmbientWeakGraph.graph_norm_energy,hv]


/-- The actual scalar value, with its inherited L2 topology used only in the target. -/
def value (u : ScalarH1 C ha) : ThinPartAmbientWeakGraph.Scalar Γ h :=
  (show ThinPartAmbientWeakGraph.valueDomain C ha from u).val

/-- The unique actual Borel L2 tangent gradient, as a selected representative. -/
def gradient (u : ScalarH1 C ha) : Ambient Γ → Plane :=
  ThinPartAmbientWeakGraph.gradientField C ha ((scalarH1Equiv C ha).symm u)

theorem value_graph (u : ScalarH1 C ha) :
    ThinPartAmbientWeakGraph.valueMap C ha ((scalarH1Equiv C ha).symm u) = value C ha u :=
  LinearEquiv.ofInjective_symm_apply (h := ThinPartAmbientLocalTests.value_injective C ha) _ _

theorem value_bound (u : ScalarH1 C ha) :
    letI := scalarNormedGroup C ha
    ‖value C ha u‖ ≤ ‖u‖ := by
  letI := scalarNormedGroup C ha
  rw [← value_graph C ha u]
  exact ThinPartAmbientWeakGraph.valueMap_bound C ha _

/-- Two complete-graph representatives of one scalar value have equal gradient fields a.e. -/
theorem gradient_unique (s t : ThinPartAmbientWeakGraph.weakGraph C ha)
    (hv : ThinPartAmbientWeakGraph.valueMap C ha s = ThinPartAmbientWeakGraph.valueMap C ha t) :
    ∀ᵐ q ∂ThinPartAmbientVolume.metricVolume Γ h,
      ThinPartAmbientWeakGraph.gradientField C ha s q = ThinPartAmbientWeakGraph.gradientField C ha t q := by
  rw [ThinPartAmbientLocalTests.value_injective C ha hv]
  exact Filter.Eventually.of_forall (fun _ => rfl)

open scoped Bundle in
/-- Every actual Borel L2 weak gradient of an admitted scalar agrees with the selected one a.e. -/
theorem field_unique (u : ScalarH1 C ha) (V : Ambient Γ → Plane) :
    letI := chartedSpace Γ h
    letI := analytic_manifold Γ h ha
    letI : RiemannianBundle (fun q : Ambient Γ => TangentSpace P q) := ThinPartAmbientMetric.bundle Γ h ha
    ∀ (hV : @Measurable (Ambient Γ) (TangentBundle P (Ambient Γ)) inferInstance (borel _)
      (fun q => (⟨q,V q⟩ : TangentBundle P (Ambient Γ))))
      (hE : Integrable (fun q => @norm (TangentSpace P q) _ (V q)^2) (ThinPartAmbientVolume.metricVolume Γ h)),
    (∀ X : ThinPartAmbientWeakTests.TestField Γ h ha,
      (∫ q, value C ha u q*ThinPartAmbientDivergence.divergence Γ h X.field q ∂ThinPartAmbientVolume.metricVolume Γ h) =
        -(∫ q, @inner ℝ (TangentSpace P q) _ (V q) (X.field q) ∂ThinPartAmbientVolume.metricVolume Γ h)) →
      ∀ᵐ q ∂ThinPartAmbientVolume.metricVolume Γ h, gradient C ha u q = V q := by
  letI := chartedSpace Γ h
  letI := analytic_manifold Γ h ha
  letI : RiemannianBundle (fun q : Ambient Γ => TangentSpace P q) := ThinPartAmbientMetric.bundle Γ h ha
  intro hV hE hw
  let t : ThinPartAmbientWeakGraph.weakGraph C ha :=
    ⟨ThinPartAmbientWeakGraph.stateOfField C ha (value C ha u) V hV hE,
      ThinPartAmbientWeakGraph.stateOfField_mem C ha (value C ha u) V hV hE hw⟩
  have ht : ThinPartAmbientWeakGraph.valueMap C ha t = value C ha u := rfl
  have he := ThinPartAmbientLocalTests.value_injective C ha ((value_graph C ha u).trans ht.symm)
  change ∀ᵐ q ∂ThinPartAmbientVolume.metricVolume Γ h,
    ThinPartAmbientWeakGraph.gradientField C ha ((scalarH1Equiv C ha).symm u) q = V q
  rw [he]
  exact ThinPartAmbientWeakGraph.stateOfField_gradient C ha (value C ha u) V hV hE

variable (ell : ℝ) [NeZero ell]

/-- The literal geometric collar trial is admitted to the complete scalar domain. -/
def trial (hell : 0 < ell) (hΓ : periodGroup ell ≤ Γ) (W : ℝ) (hsep : Separated ell Γ W)
    (w : ℝ) (hw : 0 < w) (hwW : w < W) : ScalarH1 C ha :=
  scalarH1Equiv C ha (ThinPartAmbientWeakGraph.trialElement C ha ell hell hΓ W hsep w hw hwW)

theorem trial_norm_sq (hell : 0 < ell) (hΓ : periodGroup ell ≤ Γ) (W : ℝ) (hsep : Separated ell Γ W)
    (w : ℝ) (hw : 0 < w) (hwW : w < W) :
    letI := scalarNormedGroup C ha
    ‖trial C ha ell hell hΓ W hsep w hw hwW‖^2 =
      ell*w+ell*(∫ r in -w..w, deriv (ThinPartCollarIntegrals.psi w) r^2*Real.cosh r) := by
  letI := scalarNormedGroup C ha
  change ‖(scalarH1Equiv C ha).symm (scalarH1Equiv C ha
    (ThinPartAmbientWeakGraph.trialElement C ha ell hell hΓ W hsep w hw hwW))‖^2 = _
  rw [LinearEquiv.symm_apply_apply]
  exact ThinPartAmbientWeakGraph.trialElement_norm_sq C ha ell hell hΓ W hsep w hw hwW

theorem trial_norm_upper (hell : 0 < ell) (hΓ : periodGroup ell ≤ Γ) (W : ℝ) (hsep : Separated ell Γ W)
    (w : ℝ) (hw : 0 < w) (hwW : w < W) :
    letI := scalarNormedGroup C ha
    ‖trial C ha ell hell hΓ W hsep w hw hwW‖^2 ≤ ell*w*(3/2+Real.pi^2/(4*w^2)) := by
  letI := scalarNormedGroup C ha
  change ‖(scalarH1Equiv C ha).symm (scalarH1Equiv C ha
    (ThinPartAmbientWeakGraph.trialElement C ha ell hell hΓ W hsep w hw hwW))‖^2 ≤ _
  rw [LinearEquiv.symm_apply_apply]
  exact ThinPartAmbientWeakGraph.trialElement_norm_upper C ha ell hell hΓ W hsep w hw hwW

theorem trial_gradient (hell : 0 < ell) (hΓ : periodGroup ell ≤ Γ) (W : ℝ) (hsep : Separated ell Γ W)
    (w : ℝ) (hw : 0 < w) (hwW : w < W) :
    ∀ᵐ q ∂ThinPartAmbientVolume.metricVolume Γ h,
      gradient C ha (trial C ha ell hell hΓ W hsep w hw hwW) q =
        ThinPartCollarWeakExtension.gradientExtension ell Γ h hΓ W hsep w q := by
  unfold gradient trial
  rw [LinearEquiv.symm_apply_apply]
  exact ThinPartAmbientWeakGraph.trialGradient_ae C ha ell hell hΓ W hsep w hw

/-- A genuine cyclic model of the complete scalar H1 domain has nonzero scalar mass one. -/
theorem genuine_cyclic_scalar :
    let D := ThinPartAmbientL2.canonicalCover (periodGroup 1) (cyclic_localDisjoint 1)
    ∃ u : ScalarH1 D (cyclic_analytic 1), u ≠ 0 ∧ ‖value D (cyclic_analytic 1) u‖^2 = 1 := by
  let D := ThinPartAmbientL2.canonicalCover (periodGroup 1) (cyclic_localDisjoint 1)
  obtain ⟨s,hs,hm⟩ := ThinPartAmbientWeakGraph.genuine_cyclic_trial
  refine ⟨scalarH1Equiv D (cyclic_analytic 1) s, ?_, ?_⟩
  · intro hz
    exact hs ((scalarH1Equiv D (cyclic_analytic 1)).injective (hz.trans (map_zero _).symm))
  · have hv := value_graph D (cyclic_analytic 1) (scalarH1Equiv D (cyclic_analytic 1) s)
    rw [LinearEquiv.symm_apply_apply] at hv
    rw [← hv]
    exact hm

end Bolza.ThinPartAmbientScalarH1
