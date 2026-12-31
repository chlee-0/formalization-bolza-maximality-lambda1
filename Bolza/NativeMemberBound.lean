/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module
public import Bolza.NativeFamilyDirection

/-! Pointwise control of the Beltrami coefficient along a unit direction.

At harmonic-chart WP norm s ≥ 0, use coefficients s • DT xh and s • DT yh with
∑ xh² + ∑ yh² = 1. Under the displacement hypothesis `WPNativeBolzaEvaluation.S_B`,
`member_pointwise` bounds the coefficient norm by c_sys · s. Here c_sys is the
evaluation constant at `WPNativeBolzaEvaluation.systole`.

For any S ≥ c_sys with S · s < 1, `member_bound` gives the bound S · s.
The case s = 0 is explicit. This estimate alone gives no chart coverage or radius of
local maximality. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Bolza.NativeMemberBound
open Complex Set Topology MeasureTheory
open GluedCurve

variable (G : WPNativeBolzaEvaluation.Geometry)
local notation "w" => T3NativeWPUnits.weight G
local notation "csys" => LocalMaximalityWPNorm.evaluationConstant WPNativeBolzaEvaluation.systole

/-- Pointwise bound of the member coefficient at WP size `s` on a unit raw direction. -/
theorem member_pointwise (hS : WPNativeBolzaEvaluation.S_B) (xh yh : Fin 3 → ℝ)
    (h : ∑ m, xh m ^ 2 + ∑ m, yh m ^ 2 = 1) (s : ℝ) (hs : 0 ≤ s) (p : Space) :
    ‖T3NativeFullEnergy.nativeMu G (s • T3Corrector.DT xh) (s • T3Corrector.DT yh) p‖ ≤
      csys * s := by
  have hw : 0 < Real.sqrt w := T3NativeWPUnits.scale_pos G
  have ht0 : 0 ≤ s / Real.sqrt w := div_nonneg hs hw.le
  have hst : s = s / Real.sqrt w * Real.sqrt w := by field_simp
  have hmu := (NativeFamilyDirection.family_of_direction G xh yh (s / Real.sqrt w) ht0).1
  have hp := NativeFamilyDirection.unit_pointwise G hS xh yh h p
  have hx : s • T3Corrector.DT xh = (s / Real.sqrt w * Real.sqrt w) • T3Corrector.DT xh := by
    rw [← hst]
  have hy : s • T3Corrector.DT yh = (s / Real.sqrt w * Real.sqrt w) • T3Corrector.DT yh := by
    rw [← hst]
  rw [hx, hy, hmu, Pi.smul_apply, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht0]
  calc s / Real.sqrt w *
        ‖NativeDirectionSphere.sphereDir (GeneratorTransport.sourceSelected
          MeasurableFrame.canonicalCover G.rho)
          (fun m => I • GeneratorTransport.sourceSelected MeasurableFrame.canonicalCover G.rho m)
          xh yh p‖
      ≤ s / Real.sqrt w * (Real.sqrt w * csys) := mul_le_mul_of_nonneg_left hp ht0
    _ = csys * s := by field_simp

/-- Increase the coefficient bound to `S * s` while keeping it strictly below one. -/
theorem member_bound (hS : WPNativeBolzaEvaluation.S_B) (xh yh : Fin 3 → ℝ)
    (h : ∑ m, xh m ^ 2 + ∑ m, yh m ^ 2 = 1) (S s : ℝ) (hcS : csys ≤ S) (hs : 0 ≤ s)
    (h1 : S * s < 1) :
    (∀ p, ‖T3NativeFullEnergy.nativeMu G (s • T3Corrector.DT xh) (s • T3Corrector.DT yh) p‖ ≤
      S * s) ∧ S * s < 1 :=
  ⟨fun p => (member_pointwise G hS xh yh h s hs p).trans (mul_le_mul_of_nonneg_right hcS hs), h1⟩

/-- At the base point `s = 0`, any `S ≥ c_sys` works. -/
theorem example_member_bound (hS : WPNativeBolzaEvaluation.S_B) (S : ℝ) (hcS : csys ≤ S) :
    (∀ p, ‖T3NativeFullEnergy.nativeMu G ((0 : ℝ) • T3Corrector.DT (fun i => if i = 0 then 1 else 0))
        ((0 : ℝ) • T3Corrector.DT (fun _ => 0)) p‖ ≤ S * 0) ∧ S * 0 < 1 :=
  member_bound G hS _ _ (by simp [Fin.sum_univ_three]) S 0 hcS le_rfl (by simp)

end Bolza.NativeMemberBound

run_cmd do
  for n in [``Bolza.NativeMemberBound.member_pointwise, ``Bolza.NativeMemberBound.member_bound,
      ``Bolza.NativeMemberBound.example_member_bound] do
    let info ← Lean.getConstInfo n
    if info.type.hasSorry then Lean.throwError m!"{n}: recovery in TYPE"
    if let some value := info.value? then
      if value.hasSorry then Lean.throwError m!"{n}: recovery in VALUE"

#print axioms Bolza.NativeMemberBound.member_pointwise
#print axioms Bolza.NativeMemberBound.member_bound
#print axioms Bolza.NativeMemberBound.example_member_bound
