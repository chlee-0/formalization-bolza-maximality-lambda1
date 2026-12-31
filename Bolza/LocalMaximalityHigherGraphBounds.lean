/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module
public import Bolza.HigherEnergy
@[expose] public section
noncomputable section
set_option autoImplicit false
namespace Bolza.LocalMaximalityHigherGraphBounds
open MeasureTheory
variable {X V : Type*} [MeasurableSpace X] [NormedAddCommGroup V] [NormedSpace ℝ V]
/-- Energy domination gives all four higher-form bounds on the chosen graph norm.
No equality of the graph norm and Dirichlet energy is assumed. -/
theorem bounds (vol : Measure X) (D : V →ₗ[ℝ] (X → ℂ))
    (hD : ∀ u,MemLp (D u) 2 vol) (mu : X → ℂ) (k : ℝ) (hk : 0≤k) (hk1 : k<1)
    (hmu : AEStronglyMeasurable mu vol) (hm : ∀ᵐ p ∂vol,‖mu p‖≤k)
    (hE : ∀ u,GradientForm.energy vol (D u)≤‖u‖^2) (u v : V) :
    |GradientForm.l2Form vol D hD mu k hmu hm u v|≤(2*k)*‖u‖*‖v‖ ∧
    |HigherEnergy.quadratic vol D hD mu k hk hmu hm u v|≤(2*k^2)*‖u‖*‖v‖ ∧
    |HigherEnergy.cubic vol D hD mu k hk hmu hm u v|≤(2*k^3)*‖u‖*‖v‖ ∧
    |HigherEnergy.quartic vol D hD mu k hk hk1 hmu hm u v|≤(2*k^4/(1-k))*‖u‖*‖v‖ := by
  have hs (w : V) : Real.sqrt (GradientForm.energy vol (D w))≤‖w‖ := by
    simpa only [Real.sqrt_sq_eq_abs,abs_norm] using Real.sqrt_le_sqrt (hE w)
  have ht (c : ℝ) (hc : 0≤c) :
      c*Real.sqrt (GradientForm.energy vol (D u))*Real.sqrt (GradientForm.energy vol (D v))≤c*‖u‖*‖v‖ :=
    mul_le_mul (mul_le_mul_of_nonneg_left (hs u) hc) (hs v) (Real.sqrt_nonneg _)
      (mul_nonneg hc (norm_nonneg _))
  refine ⟨GradientForm.norm_domination vol D hD mu k hk hmu hm hE u v,?_,?_,?_⟩
  · exact (HigherEnergy.quadratic_domination vol D hD mu k hk hmu hm u v).trans
      (ht _ (by positivity))
  · exact (HigherEnergy.cubic_domination vol D hD mu k hk hmu hm u v).trans
      (ht _ (by positivity))
  · exact (HigherEnergy.quartic_domination vol D hD mu k hk hk1 hmu hm u v).trans
      (ht _ (div_nonneg (by positivity) (sub_nonneg.mpr hk1.le)))
end Bolza.LocalMaximalityHigherGraphBounds
run_cmd do
  let i ← Lean.getConstInfo ``Bolza.LocalMaximalityHigherGraphBounds.bounds
  if i.type.hasSorry then Lean.throwError "bounds: recovery in type"
  if let some e := i.value? then
    if e.hasSorry then Lean.throwError "bounds: recovery in body"
