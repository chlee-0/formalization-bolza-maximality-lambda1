/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module
public import Bolza.NativeBeltramiBounds
public import Bolza.T3NativeFullEnergy
public import Bolza.TraceAssembledNative

/-! Directional energy maps from the physical selected Beltrami coefficients. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.NativeDirectionalEnergy

open GluedCurve MeasureTheory
open scoped ENNReal InnerProductSpace

/-- The dictionary's two conjugations give a complex-linear Beltrami family. -/
def muLinear (G : WPNativeBolzaEvaluation.Geometry) :
    (Fin 3 → ℂ) →ₗ[ℂ] WPHarmonicNorm.LocalFamily where
  toFun := T3QuadraticDictionary.mu G
  map_add' z w := by
    funext i k p
    change T3QuadraticDictionary.mu G (z + w) i k p =
      T3QuadraticDictionary.mu G z i k p + T3QuadraticDictionary.mu G w i k p
    simp only [T3QuadraticDictionary.mu_expansion, Pi.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' r z := by
    funext i k p
    change T3QuadraticDictionary.mu G (r • z) i k p = r * T3QuadraticDictionary.mu G z i k p
    simp only [T3QuadraticDictionary.mu_expansion, Pi.smul_apply, smul_eq_mul,
      Finset.mul_sum, mul_assoc]

/-- Select the coefficient in the same Borel frame as the member energy. -/
def selectedLinear (G : WPNativeBolzaEvaluation.Geometry) : (Fin 3 → ℂ) →ₗ[ℂ] (Space → ℂ) where
  toFun z := BeltramiEnergy.selected MeasurableFrame.canonicalCover (muLinear G z)
  map_add' z w := by rw [map_add, WPHarmonicNorm.selected_add]
  map_smul' r z := by rw [map_smul, WPHarmonicNorm.selected_smul]; rfl

section Forms

variable {X V : Type*} [MeasurableSpace X] [AddCommGroup V] [Module ℝ V]
variable (vol : Measure X)

/-- Essentially bounded coefficient functions before the a.e. quotient. -/
def bounded : Submodule ℝ (X → ℂ) where
  carrier := {a | MemLp a ∞ vol}
  zero_mem' := MemLp.zero
  add_mem' := fun ha hb => ha.add hb
  smul_mem' := fun r _ ha => ha.const_smul r

variable (d : V →ₗ[ℝ] (X → ℂ)) (hd : ∀ u, MemLp (d u) 2 vol)

include hd in
theorem variation_integrable (a : bounded vol) (u v : V) :
    Integrable (fun x => (a.val x * d u x * d v x).re) vol := by
  obtain ⟨k, hk⟩ := NativeBeltramiBounds.ae_bound_of_memLp_top a.property
  exact GradientForm.variation_integrable a.property.aestronglyMeasurable hk (hd u) (hd v)

/-- The actual first variation is linear in its bounded coefficient. -/
def firstForm : bounded vol →ₗ[ℝ] LinearMap.BilinForm ℝ V where
  toFun a := FormPullback.form vol d a.val (variation_integrable vol d hd a)
  map_add' a b := by
    ext u v
    change FormPullback.variation vol (a.val + b.val) (d u) (d v) =
      FormPullback.variation vol a.val (d u) (d v) + FormPullback.variation vol b.val (d u) (d v)
    unfold FormPullback.variation
    have he : (fun x => ((a.val + b.val) x * d u x * d v x).re) =
        (fun x => (a.val x * d u x * d v x).re + (b.val x * d u x * d v x).re) := by
      funext x
      simp only [Pi.add_apply, add_mul, Complex.add_re]
    rw [he, integral_add (variation_integrable vol d hd a u v)
      (variation_integrable vol d hd b u v)]
    ring
  map_smul' r a := by
    ext u v
    change FormPullback.variation vol (r • a.val) (d u) (d v) =
      r * FormPullback.variation vol a.val (d u) (d v)
    simpa only [one_smul, mul_one] using FormPullback.variation_smul vol r 1 1 a.val (d u) (d v)

/-- The coefficient of the mixed cubic, with the real pairing in the last
two slots. Its diagonal is the coefficient times its squared norm. -/
def cubicCoefficient (a b c : bounded vol) : bounded vol := by
  refine ⟨fun x => ⟪b.val x, c.val x⟫_ℝ • a.val x, ?_⟩
  change MemLp (fun x => ⟪b.val x, c.val x⟫_ℝ • a.val x) ∞ vol
  obtain ⟨ka, ha⟩ := NativeBeltramiBounds.ae_bound_of_memLp_top a.property
  obtain ⟨kb, hb⟩ := NativeBeltramiBounds.ae_bound_of_memLp_top b.property
  obtain ⟨kc, hc⟩ := NativeBeltramiBounds.ae_bound_of_memLp_top c.property
  have hcont : Continuous (fun z : (ℂ × ℂ) × ℂ => ⟪z.1.1, z.1.2⟫_ℝ • z.2) := by
    fun_prop
  have hmeas : AEStronglyMeasurable (fun x => ⟪b.val x, c.val x⟫_ℝ • a.val x) vol :=
    (hcont.measurable.comp_aemeasurable
      ((b.property.aestronglyMeasurable.aemeasurable.prodMk
        c.property.aestronglyMeasurable.aemeasurable).prodMk
        a.property.aestronglyMeasurable.aemeasurable)).aestronglyMeasurable
  refine memLp_top_of_bound hmeas (max kb 0 * max kc 0 * max ka 0) ?_
  filter_upwards [ha, hb, hc] with x hxa hxb hxc
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_mul
    ((abs_real_inner_le_norm _ _).trans
      (mul_le_mul (hxb.trans (le_max_left _ _)) (hxc.trans (le_max_left _ _))
        (norm_nonneg _) (le_max_right _ _)))
    (hxa.trans (le_max_left _ _)) (norm_nonneg _) (by positivity)

/-- The cubic energy trilinear in the direction arguments. -/
def cubicForm : bounded vol →ₗ[ℝ] bounded vol →ₗ[ℝ] bounded vol →ₗ[ℝ]
    LinearMap.BilinForm ℝ V where
  toFun a := LinearMap.mk₂ ℝ
    (fun b c => firstForm vol d hd (cubicCoefficient vol a b c))
    (by
      intro b b' c
      rw [← map_add]
      apply congrArg (firstForm vol d hd)
      apply Subtype.ext
      funext x
      change ⟪b.val x + b'.val x, c.val x⟫_ℝ • a.val x =
        ⟪b.val x, c.val x⟫_ℝ • a.val x + ⟪b'.val x, c.val x⟫_ℝ • a.val x
      rw [inner_add_left, add_smul])
    (by
      intro r b c
      rw [← map_smul]
      apply congrArg (firstForm vol d hd)
      apply Subtype.ext
      funext x
      change ⟪r • b.val x, c.val x⟫_ℝ • a.val x = r • (⟪b.val x, c.val x⟫_ℝ • a.val x)
      rw [real_inner_smul_left, mul_smul])
    (by
      intro b c c'
      rw [← map_add]
      apply congrArg (firstForm vol d hd)
      apply Subtype.ext
      funext x
      change ⟪b.val x, c.val x + c'.val x⟫_ℝ • a.val x =
        ⟪b.val x, c.val x⟫_ℝ • a.val x + ⟪b.val x, c'.val x⟫_ℝ • a.val x
      rw [inner_add_right, add_smul])
    (by
      intro r b c
      rw [← map_smul]
      apply congrArg (firstForm vol d hd)
      apply Subtype.ext
      funext x
      change ⟪b.val x, r • c.val x⟫_ℝ • a.val x = r • (⟪b.val x, c.val x⟫_ℝ • a.val x)
      rw [real_inner_smul_right, mul_smul])
  map_add' a a' := by
    apply LinearMap.ext
    intro b
    apply LinearMap.ext
    intro c
    change firstForm vol d hd (cubicCoefficient vol (a + a') b c) =
      firstForm vol d hd (cubicCoefficient vol a b c) + firstForm vol d hd (cubicCoefficient vol a' b c)
    rw [← map_add]
    apply congrArg (firstForm vol d hd)
    apply Subtype.ext
    funext x
    change ⟪b.val x, c.val x⟫_ℝ • (a.val x + a'.val x) =
      ⟪b.val x, c.val x⟫_ℝ • a.val x + ⟪b.val x, c.val x⟫_ℝ • a'.val x
    rw [smul_add]
  map_smul' r a := by
    apply LinearMap.ext
    intro b
    apply LinearMap.ext
    intro c
    change firstForm vol d hd (cubicCoefficient vol (r • a) b c) =
      r • firstForm vol d hd (cubicCoefficient vol a b c)
    rw [← map_smul]
    apply congrArg (firstForm vol d hd)
    apply Subtype.ext
    funext x
    change ⟪b.val x, c.val x⟫_ℝ • (r • a.val x) = r • (⟪b.val x, c.val x⟫_ℝ • a.val x)
    exact smul_comm _ _ _

theorem firstForm_eq (a : bounded vol) (k : ℝ)
    (hm : ∀ᵐ p ∂vol, ‖a.val p‖ ≤ k) :
    firstForm vol d hd a = GradientForm.l2Form vol d hd a.val k a.property.aestronglyMeasurable hm :=
  rfl

theorem cubicForm_diag (a : bounded vol) (k : ℝ) (hk : 0 ≤ k)
    (hm : ∀ᵐ p ∂vol, ‖a.val p‖ ≤ k) :
    cubicForm vol d hd a a a =
      HigherEnergy.cubic vol d hd a.val k hk a.property.aestronglyMeasurable hm := by
  ext u v
  rw [HigherEnergy.cubic_apply]
  change FormPullback.variation vol (cubicCoefficient vol a a a).val (d u) (d v) = _
  unfold FormPullback.variation
  congr 1
  apply integral_congr_ae
  filter_upwards [] with x
  change ((⟪a.val x, a.val x⟫_ℝ • a.val x) * d u x * d v x).re =
    ‖a.val x‖ ^ 2 * (a.val x * d u x * d v x).re
  rw [real_inner_self_eq_norm_sq]
  simp only [Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
  ring

end Forms

section Trace

open TraceAssembledNative
variable {V Ev Ef : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup Ev] [Module ℝ Ev] [AddCommGroup Ef] [Module ℝ Ef]
variable (G : WPNativeBolzaEvaluation.Geometry) (vol : Measure Space) [IsFiniteMeasure vol]
variable (d : V →ₗ[ℝ] (Space → ℂ)) (hd : ∀ u, MemLp (d u) 2 vol)

/-- The finite-volume bound comes from the accepted source coefficient basis. -/
def directionCoefficient : (Fin 3 → ℂ) →ₗ[ℝ] bounded vol where
  toFun z := ⟨selectedLinear G z, by
    change MemLp (QuadraticGram.selectedMap MeasurableFrame.canonicalCover G.rho
      (T3QuadraticDictionary.quadraticCoordinates z)) ∞ vol
    exact QuadraticGram.selected_memLp_all MeasurableFrame.canonicalCover G.rho
      G.compatible (T3NativeWPGram.rho_continuous G) G.positive vol _ ∞⟩
  map_add' z w := Subtype.ext (map_add (selectedLinear G) z w)
  map_smul' r z := Subtype.ext (map_smul ((selectedLinear G).restrictScalars ℝ) r z)

/-- First variation on all native directions, for either gradient domain. -/
def linearEnergy : (Fin 3 → ℂ) →ₗ[ℝ] LinearMap.BilinForm ℝ V :=
  (firstForm vol d hd).comp (directionCoefficient G vol)

/-- Physical trilinear energy with the same coefficient map in every slot. -/
def cubicEnergy : (Fin 3 → ℂ) →ₗ[ℝ] (Fin 3 → ℂ) →ₗ[ℝ] (Fin 3 → ℂ) →ₗ[ℝ]
    LinearMap.BilinForm ℝ V :=
  LinearMap.mk₂ ℝ
    (fun a b => (cubicForm vol d hd (directionCoefficient G vol a)
      (directionCoefficient G vol b)).comp (directionCoefficient G vol))
    (by intros; ext c u v; simp only [LinearMap.comp_apply, map_add, LinearMap.add_apply])
    (by intros; ext c u v; simp only [LinearMap.comp_apply, map_smul, LinearMap.smul_apply])
    (by intros; ext c u v; simp only [LinearMap.comp_apply, map_add, LinearMap.add_apply])
    (by intros; ext c u v; simp only [LinearMap.comp_apply, map_smul, LinearMap.smul_apply])

theorem linearEnergy_eq (z : Fin 3 → ℂ) (k : ℝ)
    (hmu : AEStronglyMeasurable (selectedLinear G z) vol)
    (hm : ∀ᵐ p ∂vol, ‖selectedLinear G z p‖ ≤ k) :
    linearEnergy G vol d hd z = GradientForm.l2Form vol d hd (selectedLinear G z) k hmu hm :=
  firstForm_eq vol d hd (directionCoefficient G vol z) k hm

theorem cubicEnergy_diag (z : Fin 3 → ℂ) (k : ℝ) (hk : 0 ≤ k)
    (hmu : AEStronglyMeasurable (selectedLinear G z) vol)
    (hm : ∀ᵐ p ∂vol, ‖selectedLinear G z p‖ ≤ k) :
    cubicEnergy G vol d hd z z z =
      HigherEnergy.cubic vol d hd (selectedLinear G z) k hk hmu hm :=
  cubicForm_diag vol d hd (directionCoefficient G vol z) k hk hm

/-- Choose the global directional maps once. The cubic and quadratic trace
consumers then use these same maps at every raw direction. -/
def install (R : RawData V Ev Ef (Fin 3 → ℂ) Space) : RawData V Ev Ef (Fin 3 → ℂ) Space :=
  { R with Q₁V := linearEnergy G vol d hd, Q₃ := cubicEnergy G vol d hd }

set_option maxHeartbeats 500000 in
/-- Supply both form identifications using the same raw direction and the
physical member coefficient. The coordinate equality is the single bridge
to the member's normalized direction. -/
theorem member_evaluations (R : RawData V Ev Ef (Fin 3 → ℂ) Space) (x y : Fin 3 → ℝ)
    (hdir : (R.t / R.κ) • R.ν (R.xh, R.yh) = T3NativeWPUnits.normalizedDirection G x y)
    (k : ℝ) (hk : 0 ≤ k)
    (hmu : AEStronglyMeasurable (T3NativeFullEnergy.nativeMu G x y) vol)
    (hm : ∀ᵐ p ∂vol, ‖T3NativeFullEnergy.nativeMu G x y p‖ ≤ k) :
    (install G vol d hd R).Qa =
      GradientForm.l2Form vol d hd (T3NativeFullEnergy.nativeMu G x y) k hmu hm ∧
    (install G vol d hd R).Qc =
      HigherEnergy.cubic vol d hd (T3NativeFullEnergy.nativeMu G x y) k hk hmu hm := by
  have hq : R.ν R.qRaw = T3NativeWPUnits.normalizedDirection G x y := by
    rw [RawData.qRaw, map_smul]
    exact hdir
  constructor
  · change linearEnergy G vol d hd (R.ν R.qRaw) = _
    rw [hq]
    exact linearEnergy_eq G vol d hd (T3NativeWPUnits.normalizedDirection G x y) k hmu hm
  · change cubicEnergy G vol d hd (R.ν R.qRaw) (R.ν R.qRaw) (R.ν R.qRaw) = _
    rw [hq]
    exact cubicEnergy_diag G vol d hd (T3NativeWPUnits.normalizedDirection G x y) k hk hmu hm

end Trace

end Bolza.NativeDirectionalEnergy

run_cmd do
  for n in [``Bolza.NativeDirectionalEnergy.muLinear,
      ``Bolza.NativeDirectionalEnergy.selectedLinear,
      ``Bolza.NativeDirectionalEnergy.bounded,
      ``Bolza.NativeDirectionalEnergy.variation_integrable,
      ``Bolza.NativeDirectionalEnergy.firstForm,
      ``Bolza.NativeDirectionalEnergy.cubicCoefficient,
      ``Bolza.NativeDirectionalEnergy.cubicForm,
      ``Bolza.NativeDirectionalEnergy.firstForm_eq,
      ``Bolza.NativeDirectionalEnergy.cubicForm_diag,
      ``Bolza.NativeDirectionalEnergy.directionCoefficient,
      ``Bolza.NativeDirectionalEnergy.linearEnergy,
      ``Bolza.NativeDirectionalEnergy.cubicEnergy,
      ``Bolza.NativeDirectionalEnergy.linearEnergy_eq,
      ``Bolza.NativeDirectionalEnergy.cubicEnergy_diag,
      ``Bolza.NativeDirectionalEnergy.install,
      ``Bolza.NativeDirectionalEnergy.member_evaluations] do
    let info ← Lean.getConstInfo n
    if info.type.hasSorry then Lean.throwError m!"{n}: recovery in type"
    if let some value := info.value? then
      if value.hasSorry then Lean.throwError m!"{n}: recovery in value"

#print axioms Bolza.NativeDirectionalEnergy.muLinear
#print axioms Bolza.NativeDirectionalEnergy.selectedLinear
#print axioms Bolza.NativeDirectionalEnergy.bounded
#print axioms Bolza.NativeDirectionalEnergy.variation_integrable
#print axioms Bolza.NativeDirectionalEnergy.firstForm
#print axioms Bolza.NativeDirectionalEnergy.cubicCoefficient
#print axioms Bolza.NativeDirectionalEnergy.cubicForm
#print axioms Bolza.NativeDirectionalEnergy.firstForm_eq
#print axioms Bolza.NativeDirectionalEnergy.cubicForm_diag
#print axioms Bolza.NativeDirectionalEnergy.directionCoefficient
#print axioms Bolza.NativeDirectionalEnergy.linearEnergy
#print axioms Bolza.NativeDirectionalEnergy.cubicEnergy
#print axioms Bolza.NativeDirectionalEnergy.linearEnergy_eq
#print axioms Bolza.NativeDirectionalEnergy.cubicEnergy_diag
#print axioms Bolza.NativeDirectionalEnergy.install
#print axioms Bolza.NativeDirectionalEnergy.member_evaluations
