/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module
public import Bolza.NativeDirectionScale
public import Bolza.T3NativeAnalyticInputsBoundEq

/-! Family realization of the unit coefficient directions.

The native Beltrami family member of parameters `x y` is
`T3NativeFullEnergy.nativeMu G x y`, the selected coefficient of the harmonic field of
`normalizedDirection G x y = (√w)⁻¹ • direction x y`, `w = weight G`. Its family bound is
`T3NativeAnalyticInputsBoundEq.bound x y = c_sys * √(∑ (x² + y²))`.

* `nativeMu_sphere`: `nativeMu G x y = (√w)⁻¹ • sphereDir NU (I • NU) (DT x) (DT y)`.
  The two conjugations (`quadraticCoordinates` and `selected_expansion`) cancel, so no sign
  changes on the `I • NU` coefficients. `DT` is the fixed sign change `![1,1,-1]`.
* `family_of_direction`: for every coefficient direction `x' ys'` and `t ≥ 0`, the family
  member of parameters `x = (t√w) • DT x'`, `y = (t√w) • DT ys'` has coefficient
  `t • sphereDir NU (I • NU) x' ys'`, harmonic WP norm square `(t√w)² (∑x'² + ∑ys'²)` and
  family bound `(t√w) * bound x' ys'`.
* `direction_of_family`: conversely, every family member with `s = √(∑ (x² + y²)) > 0` is
  `t • sphereDir NU (I • NU) x' ys'` for ONE unit direction `x' ys'` and `t = s / √w > 0`.
* `unit_bound` / `unit_pointwise`: on unit directions `bound x' ys' = c_sys`, so the family
  bound is `k = (√w * c_sys) * t` exactly, and under `S_B` every unit direction satisfies
  `‖sphereDir NU (I • NU) x' ys' p‖ ≤ √w * c_sys` at EVERY point `p`.

So the direction `nu` and the parameter `t` of `native_splitting_margin` are realized by the
actual native family coefficient, with k linear in t. Not proved: that this family is the
deformation of the actual surface (marking, deck group, hyperbolic metric of the member),
chart coverage of a neighborhood, the slot data, β ≠ 0, the energy bound, the radius 0.2483
or local maximality. `S_B` stays a named hypothesis. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Bolza.NativeFamilyDirection
open Complex Set Topology MeasureTheory
open GluedCurve
open scoped ComplexConjugate

/-- `sphereDir` is homogeneous in its real coefficients. -/
theorem sphereDir_smul {X : Type*} [MeasurableSpace X] (nu1 nu2 : Fin 3 → X → ℂ) (a : ℝ) (x ys : Fin 3 → ℝ) :
    NativeDirectionSphere.sphereDir nu1 nu2 (a • x) (a • ys) =
      a • NativeDirectionSphere.sphereDir nu1 nu2 x ys := by
  unfold NativeDirectionSphere.sphereDir
  simp only [Pi.smul_apply, smul_eq_mul, smul_add, Finset.smul_sum, mul_smul]

theorem dt_sq (n : Fin 3) : T3Corrector.dt n ^ 2 = 1 := by
  fin_cases n <;> norm_num [T3Corrector.dt]

theorem DT_sq (x : Fin 3 → ℝ) (n : Fin 3) : T3Corrector.DT x n ^ 2 = x n ^ 2 := by
  have h : T3Corrector.DT x n = T3Corrector.dt n * x n := rfl
  rw [h, mul_pow, dt_sq, one_mul]

/-- The family's square sum after a scaled sign change. -/
theorem sum_sq_scaled (a : ℝ) (x ys : Fin 3 → ℝ) :
    ∑ n : Fin 3, (((a • T3Corrector.DT x) n) ^ 2 + ((a • T3Corrector.DT ys) n) ^ 2) =
      a ^ 2 * ∑ n : Fin 3, (x n ^ 2 + ys n ^ 2) := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, DT_sq]
  ring

theorem split_sum (x ys : Fin 3 → ℝ) :
    ∑ n : Fin 3, (x n ^ 2 + ys n ^ 2) = ∑ m, x m ^ 2 + ∑ m, ys m ^ 2 :=
  Finset.sum_add_distrib

/-- The family bound is homogeneous of degree one under the scaled sign change. -/
theorem bound_scaled (a : ℝ) (ha : 0 ≤ a) (x ys : Fin 3 → ℝ) :
    T3NativeAnalyticInputsBoundEq.bound (a • T3Corrector.DT x) (a • T3Corrector.DT ys) =
      a * T3NativeAnalyticInputsBoundEq.bound x ys := by
  unfold T3NativeAnalyticInputsBoundEq.bound
  rw [sum_sq_scaled, Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq ha]
  ring

/-- On unit coefficient directions the family bound is the evaluation constant. -/
theorem unit_bound (x ys : Fin 3 → ℝ) (h : ∑ m, x m ^ 2 + ∑ m, ys m ^ 2 = 1) :
    T3NativeAnalyticInputsBoundEq.bound x ys =
      LocalMaximalityWPNorm.evaluationConstant WPNativeBolzaEvaluation.systole := by
  unfold T3NativeAnalyticInputsBoundEq.bound
  rw [split_sum, h, Real.sqrt_one, mul_one]

variable (G : WPNativeBolzaEvaluation.Geometry)
local notation "NU" => GeneratorTransport.sourceSelected MeasurableFrame.canonicalCover G.rho
local notation "w" => T3NativeWPUnits.weight G

/-- The native family coefficient is a scaled coefficient direction in `NU` / `I • NU`. -/
theorem nativeMu_sphere (x y : Fin 3 → ℝ) :
    T3NativeFullEnergy.nativeMu G x y =
      (Real.sqrt w)⁻¹ • NativeDirectionSphere.sphereDir NU (fun m => I • NU m)
        (T3Corrector.DT x) (T3Corrector.DT y) := by
  have h0 : T3NativeFullEnergy.nativeMu G x y =
      QuadraticGram.selectedMap MeasurableFrame.canonicalCover G.rho
        (T3QuadraticDictionary.quadraticCoordinates
          (T3NativeWPUnits.normalizedDirection G x y)) := rfl
  rw [h0, NativeDirectionScale.selected_expansion]
  funext p
  simp only [Finset.sum_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul, Complex.real_smul,
    NativeDirectionSphere.sphereDir, T3QuadraticDictionary.quadraticCoordinates,
    Complex.conj_conj, T3NativeWPUnits.normalizedDirection, T3QuadraticDictionary.direction_eq,
    Complex.ofReal_inv]
  rw [mul_add, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun n _ => ?_
  ring

/-- Realization: every coefficient direction times `t ≥ 0` is a native family member,
with WP norm square `(t√w)²(∑x'² + ∑ys'²)` and family bound `(t√w) * bound x' ys'`. -/
theorem family_of_direction (x' ys' : Fin 3 → ℝ) (t : ℝ) (ht : 0 ≤ t) :
    T3NativeFullEnergy.nativeMu G ((t * Real.sqrt w) • T3Corrector.DT x')
        ((t * Real.sqrt w) • T3Corrector.DT ys') =
        t • NativeDirectionSphere.sphereDir NU (fun m => I • NU m) x' ys' ∧
      WPNativeBeltramiField.wpNormSq
          (T3QuadraticDictionary.field G (T3NativeWPUnits.normalizedDirection G
            ((t * Real.sqrt w) • T3Corrector.DT x') ((t * Real.sqrt w) • T3Corrector.DT ys'))).val
          G.metric (LocalMaximalityCurveModelVolume.realAtlasVolume G.metric) =
        (t * Real.sqrt w) ^ 2 * (∑ m, x' m ^ 2 + ∑ m, ys' m ^ 2) ∧
      T3NativeAnalyticInputsBoundEq.bound ((t * Real.sqrt w) • T3Corrector.DT x')
          ((t * Real.sqrt w) • T3Corrector.DT ys') =
        (t * Real.sqrt w) * T3NativeAnalyticInputsBoundEq.bound x' ys' := by
  have hs : 0 < Real.sqrt w := T3NativeWPUnits.scale_pos G
  have ha : 0 ≤ t * Real.sqrt w := mul_nonneg ht hs.le
  refine ⟨?_, ?_, bound_scaled _ ha x' ys'⟩
  · rw [nativeMu_sphere, map_smul, map_smul, T3Corrector.DT_involution,
      T3Corrector.DT_involution, sphereDir_smul, smul_smul]
    have e : (Real.sqrt w)⁻¹ * (t * Real.sqrt w) = t := by
      rw [mul_comm t, ← mul_assoc, inv_mul_cancel₀ hs.ne', one_mul]
    rw [e]
  · rw [T3NativeWPUnits.normalized_wpNormSq, sum_sq_scaled, split_sum]

/-- Coverage of the coefficient family: every nonzero family member is ONE unit
coefficient direction times `t = s / √w > 0`, `s = √(∑ (x² + y²))`. -/
theorem direction_of_family (x y : Fin 3 → ℝ)
    (hpos : 0 < Real.sqrt (∑ n : Fin 3, (x n ^ 2 + y n ^ 2))) :
    ∑ m, ((Real.sqrt (∑ n : Fin 3, (x n ^ 2 + y n ^ 2)))⁻¹ • T3Corrector.DT x) m ^ 2 +
        ∑ m, ((Real.sqrt (∑ n : Fin 3, (x n ^ 2 + y n ^ 2)))⁻¹ • T3Corrector.DT y) m ^ 2 = 1 ∧
      0 < Real.sqrt (∑ n : Fin 3, (x n ^ 2 + y n ^ 2)) / Real.sqrt w ∧
      T3NativeFullEnergy.nativeMu G x y =
        (Real.sqrt (∑ n : Fin 3, (x n ^ 2 + y n ^ 2)) / Real.sqrt w) •
          NativeDirectionSphere.sphereDir NU (fun m => I • NU m)
            ((Real.sqrt (∑ n : Fin 3, (x n ^ 2 + y n ^ 2)))⁻¹ • T3Corrector.DT x)
            ((Real.sqrt (∑ n : Fin 3, (x n ^ 2 + y n ^ 2)))⁻¹ • T3Corrector.DT y) ∧
      T3NativeAnalyticInputsBoundEq.bound x y =
        Real.sqrt (∑ n : Fin 3, (x n ^ 2 + y n ^ 2)) *
          T3NativeAnalyticInputsBoundEq.bound
            ((Real.sqrt (∑ n : Fin 3, (x n ^ 2 + y n ^ 2)))⁻¹ • T3Corrector.DT x)
            ((Real.sqrt (∑ n : Fin 3, (x n ^ 2 + y n ^ 2)))⁻¹ • T3Corrector.DT y) := by
  set s := Real.sqrt (∑ n : Fin 3, (x n ^ 2 + y n ^ 2)) with hsdef
  have hs : 0 < Real.sqrt w := T3NativeWPUnits.scale_pos G
  have hS0 : 0 ≤ ∑ n : Fin 3, (x n ^ 2 + y n ^ 2) :=
    Finset.sum_nonneg fun n _ => by positivity
  have hss : s ^ 2 = ∑ n : Fin 3, (x n ^ 2 + y n ^ 2) := Real.sq_sqrt hS0
  have hx' : T3Corrector.DT x = s • (s⁻¹ • T3Corrector.DT x) := by
    rw [smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]
  have hy' : T3Corrector.DT y = s • (s⁻¹ • T3Corrector.DT y) := by
    rw [smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]
  refine ⟨?_, div_pos hpos hs, ?_, ?_⟩
  · rw [← split_sum]
    have h := sum_sq_scaled s⁻¹ x y
    rw [h, ← hss, inv_pow, inv_mul_cancel₀ (pow_pos hpos 2).ne']
  · rw [nativeMu_sphere]
    conv_lhs => rw [hx', hy', sphereDir_smul, smul_smul]
    have e : (Real.sqrt w)⁻¹ * s = s / Real.sqrt w := by
      rw [div_eq_mul_inv, mul_comm]
    rw [e]
  · rw [← bound_scaled s hpos.le]
    have e1 : x = s • T3Corrector.DT (s⁻¹ • T3Corrector.DT x) := by
      rw [← map_smul, ← hx', T3Corrector.DT_involution]
    have e2 : y = s • T3Corrector.DT (s⁻¹ • T3Corrector.DT y) := by
      rw [← map_smul, ← hy', T3Corrector.DT_involution]
    rw [← e1, ← e2]

/-- Under `S_B`, every unit coefficient direction is bounded at EVERY point by the explicit
constant `√w * c_sys`, through its family realization at `t = 1`. -/
theorem unit_pointwise (hS : WPNativeBolzaEvaluation.S_B) (x' ys' : Fin 3 → ℝ)
    (h : ∑ m, x' m ^ 2 + ∑ m, ys' m ^ 2 = 1) (p : Space) :
    ‖NativeDirectionSphere.sphereDir NU (fun m => I • NU m) x' ys' p‖ ≤
      Real.sqrt w *
        LocalMaximalityWPNorm.evaluationConstant WPNativeBolzaEvaluation.systole := by
  obtain ⟨hmu, -, hb⟩ := family_of_direction G x' ys' 1 zero_le_one
  have hp := T3NativeAnalyticInputsBoundEq.pointwise_bound hS G
    ((1 * Real.sqrt w) • T3Corrector.DT x') ((1 * Real.sqrt w) • T3Corrector.DT ys') p
  rw [hmu, hb, one_smul, unit_bound x' ys' h, one_mul] at hp
  exact hp

/-- The family bound of a unit direction at size `t` is exactly `(√w * c_sys) * t`. -/
theorem unit_rate (x' ys' : Fin 3 → ℝ) (h : ∑ m, x' m ^ 2 + ∑ m, ys' m ^ 2 = 1)
    (t : ℝ) (ht : 0 ≤ t) :
    T3NativeAnalyticInputsBoundEq.bound ((t * Real.sqrt w) • T3Corrector.DT x')
        ((t * Real.sqrt w) • T3Corrector.DT ys') =
      (Real.sqrt w *
        LocalMaximalityWPNorm.evaluationConstant WPNativeBolzaEvaluation.systole) * t := by
  rw [(family_of_direction G x' ys' t ht).2.2, unit_bound x' ys' h]
  ring

/-- Nonvacuous instance: the first real basis direction is a unit coefficient direction. -/
theorem example_unit :
    ∑ m, (Pi.single 0 1 : Fin 3 → ℝ) m ^ 2 + ∑ m, (0 : Fin 3 → ℝ) m ^ 2 = 1 := by
  simp [Fin.sum_univ_three]

end Bolza.NativeFamilyDirection

run_cmd do
  for n in [``Bolza.NativeFamilyDirection.sphereDir_smul,
      ``Bolza.NativeFamilyDirection.dt_sq,
      ``Bolza.NativeFamilyDirection.DT_sq,
      ``Bolza.NativeFamilyDirection.sum_sq_scaled,
      ``Bolza.NativeFamilyDirection.split_sum,
      ``Bolza.NativeFamilyDirection.bound_scaled,
      ``Bolza.NativeFamilyDirection.unit_bound,
      ``Bolza.NativeFamilyDirection.nativeMu_sphere,
      ``Bolza.NativeFamilyDirection.family_of_direction,
      ``Bolza.NativeFamilyDirection.direction_of_family,
      ``Bolza.NativeFamilyDirection.unit_pointwise,
      ``Bolza.NativeFamilyDirection.unit_rate,
      ``Bolza.NativeFamilyDirection.example_unit] do
    let info ← Lean.getConstInfo n
    if info.type.hasSorry then Lean.throwError m!"{n}: recovery in TYPE"
    if let some value := info.value? then
      if value.hasSorry then Lean.throwError m!"{n}: recovery in VALUE"

#print axioms Bolza.NativeFamilyDirection.sphereDir_smul
#print axioms Bolza.NativeFamilyDirection.dt_sq
#print axioms Bolza.NativeFamilyDirection.DT_sq
#print axioms Bolza.NativeFamilyDirection.sum_sq_scaled
#print axioms Bolza.NativeFamilyDirection.split_sum
#print axioms Bolza.NativeFamilyDirection.bound_scaled
#print axioms Bolza.NativeFamilyDirection.unit_bound
#print axioms Bolza.NativeFamilyDirection.nativeMu_sphere
#print axioms Bolza.NativeFamilyDirection.family_of_direction
#print axioms Bolza.NativeFamilyDirection.direction_of_family
#print axioms Bolza.NativeFamilyDirection.unit_pointwise
#print axioms Bolza.NativeFamilyDirection.unit_rate
#print axioms Bolza.NativeFamilyDirection.example_unit
