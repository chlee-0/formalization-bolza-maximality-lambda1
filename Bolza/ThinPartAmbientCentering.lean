/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThinPartAmbientStokes
public import Bolza.ThinPartAreaLower

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Bolza.ThinPartAmbientCentering
open Topology MeasureTheory Set Filter Bundle
open scoped UpperHalfPlane ENNReal ContDiff Manifold
open ThinPartFermi ThinPartEmbeddedCollar ThinPartAmbientCharts
local notation "P" => 𝓘(ℝ, Plane)
variable {Γ : Subgroup (ℍ ≃ᵢ ℍ)} {h : LocalDisjoint Γ}
variable (C : ThinPartAmbientL2.Cover Γ h) (ha : AnalyticAction Γ)

/-- Zero actual L2 gradient slots reconstruct the zero physical field a.e. -/
theorem zero_slots (s : ThinPartAmbientWeakGraph.State Γ h) (h1 : s 1 = 0) (h2 : s 2 = 0) :
    ∀ᵐ q ∂ThinPartAmbientVolume.metricVolume Γ h, ThinPartAmbientWeakGraph.gradientField C ha s q = 0 := by
  letI := chartedSpace Γ h
  letI := analytic_manifold Γ h ha
  letI : RiemannianBundle (fun q : Ambient Γ => TangentSpace P q) := ThinPartAmbientMetric.bundle Γ h ha
  filter_upwards [Lp.coeFn_zero ℝ 2 (ThinPartAmbientVolume.metricVolume Γ h)] with q hq
  have hn := C.realization_norm_sq ha (ThinPartAmbientWeakGraph.gradientSlots Γ h s) q
  change @norm (TangentSpace P q) _ (ThinPartAmbientWeakGraph.gradientField C ha s q)^2 = (s 1 q)^2+(s 2 q)^2 at hn
  rw [h1,h2,hq] at hn
  simp only [Pi.zero_apply,zero_pow (by decide : (2 : ℕ) ≠ 0),zero_add] at hn
  exact (@norm_eq_zero (TangentSpace P q) _ _).mp (sq_eq_zero_iff.mp hn)

variable [IsFiniteMeasure (ThinPartAmbientVolume.metricVolume Γ h)]

/-- The constant is the actual scalar L2 class for the constructed ambient volume. -/
def constantValue (c : ℝ) : ThinPartAmbientWeakGraph.Scalar Γ h := (memLp_const c).toLp (fun _ => c)

theorem constantValue_ae (c : ℝ) :
    ∀ᵐ q ∂ThinPartAmbientVolume.metricVolume Γ h, constantValue (h := h) c q = c :=
  (memLp_const c).coeFn_toLp

/-- Constant admission is derived from the actual compact-test total-divergence theorem. -/
def constantGraph (c : ℝ) : ThinPartAmbientWeakGraph.weakGraph C ha := by
  letI := chartedSpace Γ h
  letI := analytic_manifold Γ h ha
  letI : RiemannianBundle (fun q : Ambient Γ => TangentSpace P q) := ThinPartAmbientMetric.bundle Γ h ha
  let s := ThinPartAmbientWeakGraph.assemble Γ h (constantValue (h := h) c) 0 0
  have hz := zero_slots C ha s rfl rfl
  refine ⟨s,(ThinPartAmbientWeakGraph.weakGraph_iff_manifold C ha s).mpr ?_⟩
  intro X
  have hl : (∫ q, s 0 q*ThinPartAmbientDivergence.divergence Γ h X.field q
      ∂ThinPartAmbientVolume.metricVolume Γ h) = 0 := by
    calc
      _ = ∫ q, c*ThinPartAmbientDivergence.divergence Γ h X.field q
          ∂ThinPartAmbientVolume.metricVolume Γ h := by
        apply integral_congr_ae
        filter_upwards [constantValue_ae (h := h) c] with q hq
        exact congrArg (fun a : ℝ => a*ThinPartAmbientDivergence.divergence Γ h X.field q) hq
      _ = 0 := by rw [integral_const_mul,ThinPartAmbientStokes.divergence_integral Γ h ha X,mul_zero]
  have hr : (∫ q, @inner ℝ (TangentSpace P q) _ (ThinPartAmbientWeakGraph.gradientField C ha s q) (X.field q)
      ∂ThinPartAmbientVolume.metricVolume Γ h) = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [hz] with q hq
    simp only [hq,inner_zero_left,Pi.zero_apply]
  rw [hl,hr,neg_zero]

/-- The actual constant element of the complete scalar H1 domain. -/
def constant (c : ℝ) : ThinPartAmbientScalarH1.ScalarH1 C ha := ThinPartAmbientScalarH1.scalarH1Equiv C ha (constantGraph C ha c)

theorem constant_value (c : ℝ) : ThinPartAmbientScalarH1.value C ha (constant C ha c) = constantValue (h := h) c := rfl

theorem constant_graph (c : ℝ) : (ThinPartAmbientScalarH1.scalarH1Equiv C ha).symm (constant C ha c) = constantGraph C ha c :=
  LinearEquiv.symm_apply_apply _ _

theorem constant_gradient (c : ℝ) :
    ∀ᵐ q ∂ThinPartAmbientVolume.metricVolume Γ h, ThinPartAmbientScalarH1.gradient C ha (constant C ha c) q = 0 := by
  unfold ThinPartAmbientScalarH1.gradient
  rw [constant_graph]
  exact zero_slots C ha _ rfl rfl

/-- Actual finite total area, with no prescribed genus or normalization. -/
def area : ℝ := (ThinPartAmbientVolume.metricVolume Γ h).real univ

include ha in
theorem area_pos : 0 < area (h := h) := by
  have hp := ThinPartAmbientVolume.metricVolume_open_positive Γ h ha univ isOpen_univ Set.univ_nonempty
  exact ENNReal.toReal_pos (ne_of_gt hp) (measure_ne_top _ _)

theorem constantValue_norm_sq (c : ℝ) : ‖constantValue (h := h) c‖^2 = area (h := h)*c^2 := by
  rw [ThinPartAmbientL2.scalar_norm_sq Γ h]
  calc
    _ = ∫ q : Ambient Γ, c^2 ∂ThinPartAmbientVolume.metricVolume Γ h := by
      apply integral_congr_ae
      filter_upwards [constantValue_ae (h := h) c] with q hq
      rw [hq]
    _ = _ := by simp only [integral_const,smul_eq_mul,area,Measure.real]

/-- Scalar extraction is genuinely linear between the actual H1 and L2 carriers. -/
def valueLinear : ThinPartAmbientScalarH1.ScalarH1 C ha →ₗ[ℝ] ThinPartAmbientWeakGraph.Scalar Γ h :=
  (ThinPartAmbientWeakGraph.valueMap C ha).toLinearMap.comp (ThinPartAmbientScalarH1.scalarH1Equiv C ha).symm.toLinearMap

theorem valueLinear_apply (u : ThinPartAmbientScalarH1.ScalarH1 C ha) : valueLinear C ha u = ThinPartAmbientScalarH1.value C ha u :=
  ThinPartAmbientScalarH1.value_graph C ha u

theorem value_integrable (u : ThinPartAmbientScalarH1.ScalarH1 C ha) :
    Integrable (ThinPartAmbientScalarH1.value C ha u) (ThinPartAmbientVolume.metricVolume Γ h) :=
  MemLp.integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2) (Lp.memLp _)

def mean (u : ThinPartAmbientScalarH1.ScalarH1 C ha) : ℝ :=
  (∫ q, ThinPartAmbientScalarH1.value C ha u q ∂ThinPartAmbientVolume.metricVolume Γ h)/area (h := h)

/-- Centering takes place inside the complete actual scalar H1 domain. -/
def center (u : ThinPartAmbientScalarH1.ScalarH1 C ha) : ThinPartAmbientScalarH1.ScalarH1 C ha := u - mean C ha u • constant C ha 1

theorem center_value (u : ThinPartAmbientScalarH1.ScalarH1 C ha) :
    ThinPartAmbientScalarH1.value C ha (center C ha u) = ThinPartAmbientScalarH1.value C ha u - mean C ha u • constantValue (h := h) 1 := by
  rw [← valueLinear_apply C ha (center C ha u)]
  change valueLinear C ha (u - mean C ha u • constant C ha 1) = _
  rw [map_sub,map_smul,valueLinear_apply,valueLinear_apply,constant_value]

theorem center_value_ae (u : ThinPartAmbientScalarH1.ScalarH1 C ha) :
    ∀ᵐ q ∂ThinPartAmbientVolume.metricVolume Γ h,
      ThinPartAmbientScalarH1.value C ha (center C ha u) q = ThinPartAmbientScalarH1.value C ha u q - mean C ha u := by
  rw [center_value]
  filter_upwards [Lp.coeFn_sub (ThinPartAmbientScalarH1.value C ha u) (mean C ha u • constantValue (h := h) 1),
    Lp.coeFn_smul (mean C ha u) (constantValue (h := h) 1),constantValue_ae (h := h) 1] with q hq hs hc
  simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul] at hq hs
  rw [hq,hs,hc,mul_one]

theorem center_mean_zero (u : ThinPartAmbientScalarH1.ScalarH1 C ha) :
    (∫ q, ThinPartAmbientScalarH1.value C ha (center C ha u) q ∂ThinPartAmbientVolume.metricVolume Γ h) = 0 := by
  rw [integral_congr_ae (center_value_ae C ha u),
    integral_sub (value_integrable C ha u) (integrable_const _),integral_const]
  change (∫ q, ThinPartAmbientScalarH1.value C ha u q ∂ThinPartAmbientVolume.metricVolume Γ h) - area (h := h)*mean C ha u = 0
  unfold mean
  field_simp [ne_of_gt (area_pos ha)]
  <;> ring

/-- The selected complete-graph representative of the centered scalar. -/
theorem center_graph (u : ThinPartAmbientScalarH1.ScalarH1 C ha) :
    (ThinPartAmbientScalarH1.scalarH1Equiv C ha).symm (center C ha u) =
      (ThinPartAmbientScalarH1.scalarH1Equiv C ha).symm u - mean C ha u • constantGraph C ha 1 := by
  simp only [center,map_sub,map_smul,constant_graph]

/-- Constants have zero gradient slots, so centering preserves the actual gradient class. -/
theorem center_slots (u : ThinPartAmbientScalarH1.ScalarH1 C ha) :
    ThinPartAmbientWeakGraph.gradientSlots Γ h ((ThinPartAmbientScalarH1.scalarH1Equiv C ha).symm (center C ha u)) =
      ThinPartAmbientWeakGraph.gradientSlots Γ h ((ThinPartAmbientScalarH1.scalarH1Equiv C ha).symm u) := by
  rw [center_graph]
  apply (WithLp.equiv 2 _).injective
  funext i
  fin_cases i
  · change ((ThinPartAmbientScalarH1.scalarH1Equiv C ha).symm u : ThinPartAmbientWeakGraph.State Γ h) 1 -
      mean C ha u • (0 : ThinPartAmbientWeakGraph.Scalar Γ h) = _
    rw [smul_zero,sub_zero]
    rfl
  · change ((ThinPartAmbientScalarH1.scalarH1Equiv C ha).symm u : ThinPartAmbientWeakGraph.State Γ h) 2 -
      mean C ha u • (0 : ThinPartAmbientWeakGraph.Scalar Γ h) = _
    rw [smul_zero,sub_zero]
    rfl

/-- Exact equality of these selected reconstructed fields follows from equality of their L2 slots. -/
theorem center_gradient (u : ThinPartAmbientScalarH1.ScalarH1 C ha) : ThinPartAmbientScalarH1.gradient C ha (center C ha u) = ThinPartAmbientScalarH1.gradient C ha u := by
  unfold ThinPartAmbientScalarH1.gradient ThinPartAmbientWeakGraph.gradientField
  rw [center_slots]

open scoped Bundle in
theorem center_energy (u : ThinPartAmbientScalarH1.ScalarH1 C ha) :
    letI := chartedSpace Γ h
    letI := analytic_manifold Γ h ha
    letI : RiemannianBundle (fun q : Ambient Γ => TangentSpace P q) := ThinPartAmbientMetric.bundle Γ h ha
    (∫ q, @norm (TangentSpace P q) _ (ThinPartAmbientScalarH1.gradient C ha (center C ha u) q)^2 ∂ThinPartAmbientVolume.metricVolume Γ h) =
      ∫ q, @norm (TangentSpace P q) _ (ThinPartAmbientScalarH1.gradient C ha u q)^2 ∂ThinPartAmbientVolume.metricVolume Γ h := by
  letI := chartedSpace Γ h
  letI := analytic_manifold Γ h ha
  letI : RiemannianBundle (fun q : Ambient Γ => TangentSpace P q) := ThinPartAmbientMetric.bundle Γ h ha
  rw [center_gradient]

/-- Exact centered L2 mass uses the actual finite volume and first moment. -/
theorem center_mass (u : ThinPartAmbientScalarH1.ScalarH1 C ha) :
    ‖ThinPartAmbientScalarH1.value C ha (center C ha u)‖^2 = ‖ThinPartAmbientScalarH1.value C ha u‖^2 -
      (∫ q, ThinPartAmbientScalarH1.value C ha u q ∂ThinPartAmbientVolume.metricVolume Γ h)^2/area (h := h) := by
  have hI : inner ℝ (ThinPartAmbientScalarH1.value C ha u) (constantValue (h := h) 1) =
      ∫ q, ThinPartAmbientScalarH1.value C ha u q ∂ThinPartAmbientVolume.metricVolume Γ h := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [constantValue_ae (h := h) 1] with q hq
    rw [hq]
    simp
  have hI' : inner ℝ (constantValue (h := h) 1) (ThinPartAmbientScalarH1.value C ha u) =
      ∫ q, ThinPartAmbientScalarH1.value C ha u q ∂ThinPartAmbientVolume.metricVolume Γ h := by
    rw [real_inner_comm]
    exact hI
  calc
    _ = ‖ThinPartAmbientScalarH1.value C ha u‖^2 -
        2*mean C ha u*(∫ q, ThinPartAmbientScalarH1.value C ha u q ∂ThinPartAmbientVolume.metricVolume Γ h) +
        (mean C ha u)^2*area (h := h) := by
      rw [center_value,← real_inner_self_eq_norm_sq]
      simp only [inner_sub_left,inner_sub_right,real_inner_smul_left,real_inner_smul_right,
        hI,hI',real_inner_self_eq_norm_sq,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,constantValue_norm_sq]
      norm_num
      <;> ring
    _ = _ := by
      unfold mean
      field_simp [ne_of_gt (area_pos ha)]
      <;> ring

variable (ell : ℝ) [NeZero ell]

theorem trial_value (hell : 0 < ell) (hΓ : periodGroup ell ≤ Γ) (W : ℝ) (hsep : Separated ell Γ W)
    (w : ℝ) (hw : 0 < w) (hwW : w < W) :
    ThinPartAmbientScalarH1.value C ha (ThinPartAmbientScalarH1.trial C ha ell hell hΓ W hsep w hw hwW) =
      ThinPartAmbientWeakGraph.trialValue (h := h) ha ell hell hΓ W hsep w hw := rfl

/-- Actual first moment of the admitted scalar trial, including the period normalization. -/
theorem trial_moment (hell : 0 < ell) (hΓ : periodGroup ell ≤ Γ) (W : ℝ) (hsep : Separated ell Γ W)
    (w : ℝ) (hw : 0 < w) (hwW : w < W) :
    (∫ q, ThinPartAmbientScalarH1.value C ha
      (ThinPartAmbientScalarH1.trial C ha ell hell hΓ W hsep w hw hwW) q
        ∂ThinPartAmbientVolume.metricVolume Γ h) =
      ∫ r in -w..w, ell*ThinPartCollarIntegrals.psi w r*Real.cosh r := by
  letI := ThinPartAmbientLocalTests.ambient_t2 Γ h
  rw [trial_value]
  have he : (∫ q, ThinPartAmbientWeakGraph.trialValue (h := h) ha ell hell hΓ W hsep w hw q
      ∂ThinPartAmbientVolume.metricVolume Γ h) =
      ∫ q, zeroExtension ell Γ hΓ W hsep (ThinPartFermiQuotient.trial ell (NeZero.ne ell) w) q
        ∂ThinPartAmbientVolume.metricVolume Γ h := by
    apply integral_congr_ae
    exact (ThinPartCollarWeakExtension.trialExtension_memLp ell Γ hell h ha hΓ W hsep w hw).coeFn_toLp
  exact he.trans (ThinPartCollarVolume.trial_extension_moment ell Γ hell h ha hΓ W hsep w hw hwW)

/-- Exact centered mass in the actual complete H1 domain. -/
theorem center_trial_mass (hell : 0 < ell) (hΓ : periodGroup ell ≤ Γ) (W : ℝ) (hsep : Separated ell Γ W)
    (w : ℝ) (hw : 0 < w) (hwW : w < W) :
    ‖ThinPartAmbientScalarH1.value C ha
      (center C ha (ThinPartAmbientScalarH1.trial C ha ell hell hΓ W hsep w hw hwW))‖^2 =
      ell*w-(∫ r in -w..w, ell*ThinPartCollarIntegrals.psi w r*Real.cosh r)^2/area (h := h) := by
  rw [center_mass,trial_moment,trial_value]
  rw [ThinPartAmbientWeakGraph.trialValue_norm_sq (h := h) ha ell hell hΓ W hsep w hw hwW]

open scoped Bundle in
/-- Centering preserves the exact installed geometric collar energy. -/
theorem center_trial_energy (hell : 0 < ell) (hΓ : periodGroup ell ≤ Γ) (W : ℝ) (hsep : Separated ell Γ W)
    (w : ℝ) (hw : 0 < w) (hwW : w < W) :
    letI := chartedSpace Γ h
    letI := analytic_manifold Γ h ha
    letI : RiemannianBundle (fun q : Ambient Γ => TangentSpace P q) := ThinPartAmbientMetric.bundle Γ h ha
    (∫ q, @norm (TangentSpace P q) _ (ThinPartAmbientScalarH1.gradient C ha
      (center C ha (ThinPartAmbientScalarH1.trial C ha ell hell hΓ W hsep w hw hwW)) q)^2
        ∂ThinPartAmbientVolume.metricVolume Γ h) =
      ell*(∫ r in -w..w, deriv (ThinPartCollarIntegrals.psi w) r^2*Real.cosh r) := by
  letI := chartedSpace Γ h
  letI := analytic_manifold Γ h ha
  letI : RiemannianBundle (fun q : Ambient Γ => TangentSpace P q) := ThinPartAmbientMetric.bundle Γ h ha
  rw [center_energy]
  have he : (∫ q, @norm (TangentSpace P q) _ (ThinPartAmbientScalarH1.gradient C ha
      (ThinPartAmbientScalarH1.trial C ha ell hell hΓ W hsep w hw hwW) q)^2 ∂ThinPartAmbientVolume.metricVolume Γ h) =
      ∫ q, @norm (TangentSpace P q) _ (ThinPartCollarWeakExtension.gradientExtension ell Γ h hΓ W hsep w q)^2
        ∂ThinPartAmbientVolume.metricVolume Γ h := by
    apply integral_congr_ae
    filter_upwards [ThinPartAmbientScalarH1.trial_gradient C ha ell hell hΓ W hsep w hw hwW] with q hq
    rw [hq]
  exact he.trans (ThinPartCollarWeakExtension.gradientExtension_energy ell Γ hell h ha hΓ W hsep w hw hwW)

open scoped Bundle in
/-- A variational input on every actual mean-zero H1 scalar applies to the constructed centered trial.
This does not identify lambda with a physical surface eigenvalue. -/
theorem trial_variational (hell : 0 < ell) (hΓ : periodGroup ell ≤ Γ) (W : ℝ) (hsep : Separated ell Γ W)
    (w : ℝ) (hw : 0 < w) (hwW : w < W) (lambda : ℝ) :
    letI := chartedSpace Γ h
    letI := analytic_manifold Γ h ha
    letI : RiemannianBundle (fun q : Ambient Γ => TangentSpace P q) := ThinPartAmbientMetric.bundle Γ h ha
    (∀ u : ThinPartAmbientScalarH1.ScalarH1 C ha,
      (∫ q, ThinPartAmbientScalarH1.value C ha u q ∂ThinPartAmbientVolume.metricVolume Γ h) = 0 →
      lambda*‖ThinPartAmbientScalarH1.value C ha u‖^2 ≤
        ∫ q, @norm (TangentSpace P q) _ (ThinPartAmbientScalarH1.gradient C ha u q)^2
          ∂ThinPartAmbientVolume.metricVolume Γ h) →
    lambda*(ell*w-(∫ r in -w..w, ell*ThinPartCollarIntegrals.psi w r*Real.cosh r)^2/area (h := h)) ≤
      ell*(∫ r in -w..w, deriv (ThinPartCollarIntegrals.psi w) r^2*Real.cosh r) := by
  letI := chartedSpace Γ h
  letI := analytic_manifold Γ h ha
  letI : RiemannianBundle (fun q : Ambient Γ => TangentSpace P q) := ThinPartAmbientMetric.bundle Γ h ha
  intro hv
  have ht := hv (center C ha (ThinPartAmbientScalarH1.trial C ha ell hell hΓ W hsep w hw hwW)) (center_mean_zero C ha _)
  rwa [center_trial_mass,center_trial_energy] at ht

open scoped Bundle in
/-- Actual complete-H1 thin-part assembly, conditional on explicit area and all-mean-zero
variational inputs and the actual action/collar hypotheses. The boundary ell=31/20 is included. -/
theorem thin_endpoint_area_lower (hell : 0 < ell) (hmax : ell ≤ 31/20) (hΓ : periodGroup ell ≤ Γ)
    (W : ℝ) (hsep : Separated ell Γ W) (hW : ThinPartCollar.width < W)
    (harea : 4*Real.pi ≤ area (h := h)) (lambda : ℝ) (hlambda : 0 ≤ lambda) :
    letI := chartedSpace Γ h
    letI := analytic_manifold Γ h ha
    letI : RiemannianBundle (fun q : Ambient Γ => TangentSpace P q) := ThinPartAmbientMetric.bundle Γ h ha
    (∀ u : ThinPartAmbientScalarH1.ScalarH1 C ha,
      (∫ q, ThinPartAmbientScalarH1.value C ha u q ∂ThinPartAmbientVolume.metricVolume Γ h) = 0 →
      lambda*‖ThinPartAmbientScalarH1.value C ha u‖^2 ≤
        ∫ q, @norm (TangentSpace P q) _ (ThinPartAmbientScalarH1.gradient C ha u q)^2
          ∂ThinPartAmbientVolume.metricVolume Γ h) →
    0 < ‖ThinPartAmbientScalarH1.value C ha (center C ha
      (ThinPartAmbientScalarH1.trial C ha ell hell hΓ W hsep ThinPartCollar.width
        (by norm_num [ThinPartCollar.width]) hW))‖^2 ∧ lambda < 3823719/1000000 := by
  letI := chartedSpace Γ h
  letI := analytic_manifold Γ h ha
  letI : RiemannianBundle (fun q : Ambient Γ => TangentSpace P q) := ThinPartAmbientMetric.bundle Γ h ha
  intro hv
  have hw : 0 < ThinPartCollar.width := by norm_num [ThinPartCollar.width]
  have hvari := trial_variational C ha ell hell hΓ W hsep ThinPartCollar.width hw hW lambda hv
  have hbudget := ThinPartCollar.collar_budget_rayleigh_area_lower lambda ell (area (h := h))
    (ell*ThinPartCollar.width)
    (ell*(∫ r in -ThinPartCollar.width..ThinPartCollar.width,
      deriv (ThinPartCollarIntegrals.psi ThinPartCollar.width) r^2*Real.cosh r))
    (∫ r in -ThinPartCollar.width..ThinPartCollar.width,
      ell*ThinPartCollarIntegrals.psi ThinPartCollar.width r*Real.cosh r)
    hlambda hell hmax harea rfl (ThinPartCollarIntegrals.collar_moment_bound ell ThinPartCollar.width hw)
    (by
      have hb := mul_le_mul_of_nonneg_left (ThinPartCollarIntegrals.energy_upper ThinPartCollar.width hw) hell.le
      simpa only [ThinPartCollar.numerator,mul_assoc] using hb) hvari
  refine ⟨?_,hbudget.2⟩
  rw [center_trial_mass]
  exact hbudget.1

open scoped Bundle in
/-- The original exact-area endpoint is preserved as a specialization. -/
theorem thin_endpoint (hell : 0 < ell) (hmax : ell ≤ 31/20) (hΓ : periodGroup ell ≤ Γ)
    (W : ℝ) (hsep : Separated ell Γ W) (hW : ThinPartCollar.width < W)
    (harea : area (h := h) = 4*Real.pi) (lambda : ℝ) (hlambda : 0 ≤ lambda) :
    letI := chartedSpace Γ h
    letI := analytic_manifold Γ h ha
    letI : RiemannianBundle (fun q : Ambient Γ => TangentSpace P q) := ThinPartAmbientMetric.bundle Γ h ha
    (∀ u : ThinPartAmbientScalarH1.ScalarH1 C ha,
      (∫ q, ThinPartAmbientScalarH1.value C ha u q ∂ThinPartAmbientVolume.metricVolume Γ h) = 0 →
      lambda*‖ThinPartAmbientScalarH1.value C ha u‖^2 ≤
        ∫ q, @norm (TangentSpace P q) _ (ThinPartAmbientScalarH1.gradient C ha u q)^2
          ∂ThinPartAmbientVolume.metricVolume Γ h) →
    0 < ‖ThinPartAmbientScalarH1.value C ha (center C ha
      (ThinPartAmbientScalarH1.trial C ha ell hell hΓ W hsep ThinPartCollar.width
        (by norm_num [ThinPartCollar.width]) hW))‖^2 ∧ lambda < 3823719/1000000 := by
  exact thin_endpoint_area_lower C ha ell hell hmax hΓ W hsep hW (by rw [harea]) lambda hlambda

end Bolza.ThinPartAmbientCentering
