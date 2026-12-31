/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module
public import Bolza.ReferenceResolvent
@[expose] public section
noncomputable section
set_option autoImplicit false
namespace Bolza.ReferenceEnergyDual
open scoped InnerProductSpace
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
variable (F0 F : CoerciveForm V)

/-- Positivity of reference energy uses its actual coercivity. -/
theorem energy_nonneg (v : V) : 0 ≤ F0.form v v :=
  le_trans (mul_nonneg (mul_nonneg F0.c_pos.le (norm_nonneg v)) (norm_nonneg v)) (F0.coercive v)

/-- The reference form load is represented by L0 chi, not by chi. -/
theorem reference_load (chi : V) : F.solve (F0.form chi) = F.inverse (F0.operator chi) := rfl

/-- Scalar cancellation, with the zero-energy case included. -/
theorem sqrt_bound {a E L : ℝ} (ha : 0<a) (hE : 0≤E) (hL : 0≤L)
    (h : a*E ≤ L*Real.sqrt E) : Real.sqrt E ≤ L/a := by
  have hs := Real.sq_sqrt hE
  have hn := Real.sqrt_nonneg E
  by_cases hz : Real.sqrt E=0
  · rw [hz] at h ⊢
    exact div_nonneg hL ha.le
  · have hp : 0<Real.sqrt E := lt_of_le_of_ne hn (Ne.symm hz)
    apply (le_div_iff₀ ha).mpr
    nlinarith

/-- A nonnegative energy-dual budget controls the existing weak solution. -/
theorem solve_energy (a : ℝ) (ha : 0<a)
    (hrel : ∀ v,a*F0.form v v ≤ F.form v v)
    (ell : V →L[ℝ] ℝ) (L : ℝ) (hL : 0≤L)
    (hbudget : ∀ v,|ell v| ≤ L*Real.sqrt (F0.form v v)) :
    Real.sqrt (F0.form (F.solve ell) (F.solve ell)) ≤ L/a := by
  apply sqrt_bound ha (energy_nonneg F0 _) hL
  calc
    _ ≤ F.form (F.solve ell) (F.solve ell) := hrel _
    _ = ell (F.solve ell) := F.solve_weak ell _
    _ ≤ |ell (F.solve ell)| := le_abs_self _
    _ ≤ _ := hbudget _

/-- Functional residuals require no strong operator-domain assertion. -/
theorem residual_energy (a : ℝ) (ha : 0<a)
    (hrel : ∀ v,a*F0.form v v ≤ F.form v v)
    (ell : V →L[ℝ] ℝ) (trial : V) (L : ℝ) (hL : 0≤L)
    (hbudget : ∀ v,|(ell-F.form trial) v| ≤ L*Real.sqrt (F0.form v v)) :
    Real.sqrt (F0.form (F.solve ell-trial) (F.solve ell-trial)) ≤ L/a := by
  rw [← F.solve_residual ell trial]
  exact solve_energy F0 F a ha hrel _ L hL hbudget

/-- The physical reference loads cancel S only after applying L0. -/
theorem reference_pairing
    (hs0 : ∀ v w,F0.form v w=F0.form w v)
    (hs : ∀ v w,F.form v w=F.form w v) (chi psi : V) :
    inner ℝ (F0.operator chi) (F.inverse (F0.operator psi)) =
      F0.form chi psi-(F.form-F0.form) psi chi+
      inner ℝ ((F.operator-F0.operator) chi) (F.inverse ((F.operator-F0.operator) psi)) := by
  simpa only [F0.inverse_operator,F0.operator_inner] using
    ReferenceResolvent.resolvent_pairing F0 F hs0 hs (F0.operator chi) (F0.operator psi)

/-- Pairing error in reference-energy dual budgets, not graph-dual norms. -/
theorem pairing_error_energy (a : ℝ) (ha : 0<a)
    (hrel : ∀ v,a*F0.form v v ≤ F.form v v)
    (chi psi : V) (Lchi Lpsi : ℝ) (hc : 0≤Lchi) (hp : 0≤Lpsi)
    (hchi : ∀ v,|(F.form-F0.form) chi v| ≤ Lchi*Real.sqrt (F0.form v v))
    (hpsi : ∀ v,|(F.form-F0.form) psi v| ≤ Lpsi*Real.sqrt (F0.form v v)) :
    |inner ℝ ((F.operator-F0.operator) chi) (F.inverse ((F.operator-F0.operator) psi))|
      ≤ Lchi*Lpsi/a := by
  have he : F.solve ((F.form-F0.form) psi) = F.inverse ((F.operator-F0.operator) psi) := by
    unfold CoerciveForm.solve
    change F.inverse ((InnerProductSpace.toDual ℝ V).symm (F.form psi-F0.form psi)) = _
    rw [map_sub]
    rfl
  have hb := solve_energy F0 F a ha hrel ((F.form-F0.form) psi) Lpsi hp hpsi
  rw [he] at hb
  rw [ReferenceResolvent.difference_inner]
  calc
    _ ≤ Lchi*Real.sqrt (F0.form _ _) := hchi _
    _ ≤ Lchi*(Lpsi/a) := mul_le_mul_of_nonneg_left hb hc
    _ = _ := by ring
end Bolza.ReferenceEnergyDual
run_cmd do
  for n in [``Bolza.ReferenceEnergyDual.energy_nonneg,
      ``Bolza.ReferenceEnergyDual.reference_load,
      ``Bolza.ReferenceEnergyDual.sqrt_bound,
      ``Bolza.ReferenceEnergyDual.solve_energy,
      ``Bolza.ReferenceEnergyDual.residual_energy,
      ``Bolza.ReferenceEnergyDual.reference_pairing,
      ``Bolza.ReferenceEnergyDual.pairing_error_energy] do
    let i ← Lean.getConstInfo n
    if i.type.hasSorry then Lean.throwError m!"{n}: recovery in type"
    match i with
    | .thmInfo t => if t.value.hasSorry then Lean.throwError m!"{n}: recovery in proof"
    | _ => Lean.throwError "expected theorem"
