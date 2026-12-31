/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module
public import Bolza.KernelForm
public import Bolza.ReferenceEnergyDual
@[expose] public section
noncomputable section
set_option autoImplicit false
namespace Bolza.LocalMaximalityShiftedGraph
open MeasureTheory
open scoped ENNReal InnerProductSpace
/-- Construct shifted coercive forms for the original mass-plus-energy graph norm. -/
theorem admission {X V : Type*} [MeasurableSpace X] [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [CompleteSpace V]
    (vol : Measure X) (d : V →ₗ[ℝ] (X → ℂ)) (hd : ∀ u,MemLp (d u) 2 vol)
    (e : V →ₗ[ℝ] (X → ℝ)) (he : ∀ u,MemLp (e u) 2 vol)
    (hn : ∀ u,GradientForm.energy vol (d u)+MassWeak.mass vol e he u u=‖u‖^2)
    (mu : X → ℂ) (k : ℝ) (hk : 0≤k) (hk1 : k<1)
    (hmu : AEStronglyMeasurable mu vol) (hm : ∀ᵐ x ∂vol,‖mu x‖≤k)
    (cs : ℝ) (hcs : 0<cs) :
    ∃ Q : CoerciveForm V,
      Q.c=min ((1-k)/(1+k)) (cs*(1-k^2)) ∧
      (∀ u v,Integrable (fun x => (cs*KernelForm.weight mu x)*e u x*e v x) vol ∧
        Q.form u v=NonlinearForm.integralForm vol (NonlinearForm.deformedGradient d mu)
          (NonlinearForm.deformed_memLp d hd mu k hk hk1 hmu hm) u v+
          ∫ x,(cs*KernelForm.weight mu x)*e u x*e v x ∂vol) ∧
      (∀ u,KernelForm.coercivity k cs*(GradientForm.energy vol (d u)+2*MassWeak.mass vol e he u u)
        ≤Q.form u u) ∧
      (∀ u v,Q.form u v=Q.form v u) := by
  let alpha : ℝ := (1-k)/(1+k)
  let beta : ℝ := (1+k)/(1-k)
  have ha : 0<alpha := div_pos (by linarith) (by linarith)
  have hb : 0≤beta := div_nonneg (by linarith) (by linarith)
  have hdelt : 0<cs*(1-k^2) := by
    apply mul_pos hcs
    nlinarith [mul_pos (sub_pos.mpr hk1) (by linarith : 0<1+k)]
  have hE (u : V) : GradientForm.energy vol (d u)≤‖u‖^2 := by
    nlinarith [hn u,MassWeak.mass_nonneg vol e he u]
  have hM (u : V) : Real.sqrt (MassWeak.mass vol e he u u)≤‖u‖ := by
    have h := hn u
    have hm0 := MassWeak.mass_nonneg vol e he u
    have he0 := GradientForm.energy_nonneg vol (d u)
    have H := Real.sqrt_le_sqrt (show MassWeak.mass vol e he u u≤‖u‖^2 by linarith)
    simpa only [Real.sqrt_sq_eq_abs,abs_norm] using H
  let dd := NonlinearForm.deformedGradient d mu
  let hdd := NonlinearForm.deformed_memLp d hd mu k hk hk1 hmu hm
  have hEB (u : V) : GradientForm.energy vol (dd u)≤beta*‖u‖^2 := by
    rw [NonlinearForm.deformed_energy d mu k hk1 hm]
    exact (NonlinearEnergy.energy_bounds hk hk1 hmu hm (hd u)).2.trans
      (mul_le_mul_of_nonneg_left (hE u) hb)
  let EF : V →L[ℝ] V →L[ℝ] ℝ := (NonlinearForm.integralForm vol dd hdd).mkContinuous₂ beta
    (fun u v => by simpa only [Real.norm_eq_abs] using
      NonlinearForm.integralForm_bound vol dd hdd beta hb hEB u v)
  let mc := fun x => cs*KernelForm.weight mu x
  let hmc := KernelForm.weight_measurable vol mu hmu cs
  let hmcb := KernelForm.weight_bound vol mu k hk hk1 hm cs hcs
  let MF : V →L[ℝ] V →L[ℝ] ℝ := (MassCoefficient.form vol e he mc cs hmc hmcb).mkContinuous₂ cs (by
    intro u v
    change |MassCoefficient.form vol e he mc cs hmc hmcb u v|≤cs*‖u‖*‖v‖
    exact (MassCoefficient.form_domination vol e he mc cs hmc hmcb hcs.le u v).trans
      (mul_le_mul (mul_le_mul_of_nonneg_left (hM u) hcs.le) (hM v)
        (Real.sqrt_nonneg _) (mul_nonneg hcs.le (norm_nonneg _))))
  have hforms (u v : V) : (EF+MF) u v=NonlinearForm.integralForm vol dd hdd u v+
      ∫ x,mc x*e u x*e v x ∂vol := by
    change NonlinearForm.integralForm vol dd hdd u v+MassCoefficient.form vol e he mc cs hmc hmcb u v=_
    rw [MassCoefficient.form_apply]
  have hlow (u : V) : alpha*GradientForm.energy vol (d u)+cs*(1-k^2)*MassWeak.mass vol e he u u
      ≤(EF+MF) u u := by
    rw [hforms,NonlinearForm.integralForm_diag,NonlinearForm.deformed_energy d mu k hk1 hm]
    exact add_le_add (NonlinearEnergy.energy_bounds hk hk1 hmu hm (hd u)).1
      (KernelForm.weighted_mass_lower vol e he mu k hk hk1 hmu hm cs hcs u)
  let Q : CoerciveForm V :=
    { form := EF+MF
      c := min alpha (cs*(1-k^2))
      c_pos := lt_min ha hdelt
      coercive := by
        intro u
        have h1 := mul_le_mul_of_nonneg_right (min_le_left alpha (cs*(1-k^2)))
          (GradientForm.energy_nonneg vol (d u))
        have h2 := mul_le_mul_of_nonneg_right (min_le_right alpha (cs*(1-k^2)))
          (MassWeak.mass_nonneg vol e he u)
        have hh := hlow u
        have hn' := hn u
        change min alpha (cs*(1-k^2))*‖u‖*‖u‖≤(EF+MF) u u
        calc
          _ = min alpha (cs*(1-k^2))*(GradientForm.energy vol (d u)+MassWeak.mass vol e he u u) := by rw [hn u]; ring
          _ ≤ (EF+MF) u u := by nlinarith }
  refine ⟨Q,rfl,?_,?_,?_⟩
  · intro u v
    exact ⟨MassCoefficient.integrable_product vol e he mc cs hmc hmcb u v,hforms u v⟩
  · intro u
    have h1 := mul_le_mul_of_nonneg_right
      (min_le_left alpha (cs*(1-k^2)/2)) (GradientForm.energy_nonneg vol (d u))
    have h2 := mul_le_mul_of_nonneg_right
      (min_le_right alpha (cs*(1-k^2)/2)) (MassWeak.mass_nonneg vol e he u)
    have hh := hlow u
    change min alpha (cs*(1-k^2)/2)*(GradientForm.energy vol (d u)+2*MassWeak.mass vol e he u u)≤(EF+MF) u u
    nlinarith
  · intro u v
    change NonlinearForm.integralForm vol dd hdd u v+MassCoefficient.form vol e he mc cs hmc hmcb u v=_
    change _=NonlinearForm.integralForm vol dd hdd v u+MassCoefficient.form vol e he mc cs hmc hmcb v u
    rw [NonlinearForm.integralForm_symm vol dd hdd u v,MassCoefficient.form_symm vol e he mc cs hmc hmcb u v]
end Bolza.LocalMaximalityShiftedGraph
run_cmd do
  let i ← Lean.getConstInfo ``Bolza.LocalMaximalityShiftedGraph.admission
  if i.type.hasSorry then Lean.throwError "admission: recovery in type"
  if let some e := i.value? then
    if e.hasSorry then Lean.throwError "admission: recovery in body"
