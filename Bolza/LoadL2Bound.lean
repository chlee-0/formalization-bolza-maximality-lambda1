/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module
public import Bolza.QuarticBudgetMonotone
public import Mathlib.MeasureTheory.Function.L2Space

/-! An L² estimate from total mass and a pointwise bound.

For a nonnegative integrable function with mass c and almost everywhere upper bound K,
integrating m² ≤ K m gives ‖m‖₂ ≤ √(K c). The caller supplies the mass and the upper bound.
With c = t² and K = (S t)², `load_bound` gives the estimate required by
`NativeReferenceLoads.consumer_fields` when 0 ≤ S ≤ I.S and 0 ≤ t. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
namespace Bolza.LoadL2Bound
open MeasureTheory

variable {X : Type*} [MeasurableSpace X] (μ : Measure X)

theorem l2_norm_sq (m : X → ℝ) (hm : MemLp m 2 μ) :
    ‖hm.toLp m‖ ^ 2 = ∫ x, m x ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hm.coeFn_toLp] with x hx
  rw [hx, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]

theorem l2_of_mass_sup (m : X → ℝ) (hm : MemLp m 2 μ) (hi : Integrable m μ) (K c : ℝ)
    (h0 : ∀ᵐ x ∂μ, 0 ≤ m x) (hK : ∀ᵐ x ∂μ, m x ≤ K) (hc : ∫ x, m x ∂μ = c) :
    ‖hm.toLp m‖ ≤ Real.sqrt (K * c) := by
  have hsq : ∫ x, m x ^ 2 ∂μ ≤ K * c := by
    rw [← hc, ← integral_const_mul]
    apply integral_mono_ae (hm.integrable_sq) (hi.const_mul K)
    filter_upwards [h0, hK] with x hx0 hxK
    calc m x ^ 2 = m x * m x := sq _
      _ ≤ K * m x := mul_le_mul_of_nonneg_right hxK hx0
  rw [← Real.sqrt_sq (norm_nonneg (hm.toLp m)), l2_norm_sq μ m hm]
  exact Real.sqrt_le_sqrt hsq

theorem load_bound (I : QuarticBudgetMonotone.Inputs) (m : X → ℝ) (hm : MemLp m 2 μ)
    (hi : Integrable m μ) (S t : ℝ) (hS : 0 ≤ S) (ht : 0 ≤ t) (hSI : S ≤ I.S)
    (h0 : ∀ᵐ x ∂μ, 0 ≤ m x) (hK : ∀ᵐ x ∂μ, m x ≤ (S * t) ^ 2) (hc : ∫ x, m x ∂μ = t ^ 2) :
    ‖hm.toLp m‖ ≤ Real.sqrt 8 * I.gpsi * t ^ 2 := by
  have h := l2_of_mass_sup μ m hm hi _ _ h0 hK hc
  have he : Real.sqrt ((S * t) ^ 2 * t ^ 2) = S * t ^ 2 := by
    rw [show (S * t) ^ 2 * t ^ 2 = (S * t ^ 2) ^ 2 by ring]
    exact Real.sqrt_sq (by positivity)
  have hb : Real.sqrt 8 * I.gpsi * t ^ 2 = I.S * t ^ 2 := by
    have hs : Real.sqrt (8 : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.2 (by norm_num))
    unfold QuarticBudgetMonotone.Inputs.gpsi
    field_simp [hs]
  rw [he] at h
  rw [hb]
  exact h.trans (mul_le_mul_of_nonneg_right hSI (sq_nonneg t))

/-- Instance: the zero load on the Dirac measure at `t = 0` (the base point). -/
theorem example_load (I : QuarticBudgetMonotone.Inputs) (hI : 0 ≤ I.S) :
    ‖(MemLp.zero : MemLp (fun _ : ℝ => (0 : ℝ)) 2 (Measure.dirac 0)).toLp _‖ ≤
      Real.sqrt 8 * I.gpsi * 0 ^ 2 :=
  load_bound (Measure.dirac 0) I _ _ (integrable_zero _ _ _) 0 0 le_rfl le_rfl hI
    (ae_of_all _ fun _ => le_rfl) (ae_of_all _ fun _ => by simp) (by simp)

end Bolza.LoadL2Bound

run_cmd do
  for n in [``Bolza.LoadL2Bound.l2_norm_sq, ``Bolza.LoadL2Bound.l2_of_mass_sup,
      ``Bolza.LoadL2Bound.load_bound, ``Bolza.LoadL2Bound.example_load] do
    let info ← Lean.getConstInfo n
    if info.type.hasSorry then Lean.throwError m!"{n}: recovery in TYPE"
    if let some value := info.value? then
      if value.hasSorry then Lean.throwError m!"{n}: recovery in VALUE"

#print axioms Bolza.LoadL2Bound.l2_norm_sq
#print axioms Bolza.LoadL2Bound.l2_of_mass_sup
#print axioms Bolza.LoadL2Bound.load_bound
#print axioms Bolza.LoadL2Bound.example_load
