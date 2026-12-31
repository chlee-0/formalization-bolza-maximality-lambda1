/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module
public import Bolza.LocalMaximalitySourceShifted
public import Bolza.TraceAssembledNative

/-! The reference inverse on the full native H¹ domain, with native L² loads. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768
set_option backward.isDefEq.respectTransparency false

namespace Bolza.NativeReferenceLoads

open MeasureTheory Bundle
open scoped UpperHalfPlane ContDiff Manifold ENNReal InnerProductSpace BigOperators
open ThinPartFermi ThinPartEmbeddedCollar ThinPartAmbientCharts

local notation "P" => 𝓘(ℝ, Plane)
variable {X : Type*} [PseudoEMetricSpace X] [ChartedSpace Plane X] [IsManifold P ω X]
    [MeasurableSpace X] [BorelSpace X] [CompactSpace X]
    [RiemannianBundle (fun p : X => TangentSpace P p)]
    [IsContMDiffRiemannianBundle P 1 Plane (fun p : X => TangentSpace P p)]
variable (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ) (pr : ℍ → X) (e : Ambient Γ ≃ₜ X)
    (ep : ∀ z, e (ambientProjection Γ z) = pr z)
    (sm : IsLocalDiffeomorph 𝓘(ℝ,ℂ) P ω pr)
    (hg : ∀ (z : ℍ) (v u : TangentSpace 𝓘(ℝ,ℂ) z),
      @inner ℝ (TangentSpace P (pr z)) _ (mfderiv 𝓘(ℝ,ℂ) P pr z v)
        (mfderiv 𝓘(ℝ,ℂ) P pr z u) =
        upperMetric z (ThinPartFermiCovering.realTangent z v) (ThinPartFermiCovering.realTangent z u))
    (A : ThinPartAmbientL2.Cover Γ h)

open LocalMaximalitySourceRayleigh
local notation "μ" => ThinPartSourceVolume.metricVolume Γ h e
local notation "H" => ThinPartSourceH1.ScalarH1 Γ h pr e ep sm hg A
local notation "D0" => energyForm Γ h pr e ep sm hg A
local notation "M0" => massForm Γ h pr e ep sm hg A
local notation "val" => valueLinear Γ h pr e ep sm hg A

local instance : NormedAddCommGroup H := ThinPartSourceH1.scalarNormedGroup Γ h pr e ep sm hg A
local instance : NormedSpace ℝ H := ThinPartSourceH1.scalarNormedSpace Γ h pr e ep sm hg A
local instance : InnerProductSpace ℝ H := ThinPartSourceH1.scalarInnerProduct Γ h pr e ep sm hg A
local instance : CompleteSpace H := ThinPartSourceH1.scalar_complete Γ h pr e ep sm hg A

local notation "a₀" => LocalMaximalitySourceShifted.reference Γ h pr e ep sm hg A
local notation "load" => LocalMaximalitySourceShifted.load Γ h pr e ep sm hg A
local notation "J" => LocalMaximalitySourceShifted.valueInclusion Γ h pr e ep sm hg A

/-- The adjoint represents the native L² load in the installed graph norm.
The existing coercive inverse then solves the shifted weak equation. -/
def resolvent : Lp ℝ 2 μ →ₗ[ℝ] H :=
  ((a₀).inverse.comp (J).adjoint).toLinearMap

local notation "R" => resolvent Γ h pr e ep sm hg A

theorem resolvent_eq_solve (f : Lp ℝ 2 μ) : R f = (a₀).solve (load f) := by
  unfold CoerciveForm.solve
  change (a₀).inverse ((J).adjoint f) = _
  congr 1
  apply ext_inner_right ℝ
  intro v
  rw [(J).adjoint_inner_left, InnerProductSpace.toDual_symm_apply] <;> rfl

theorem resolvent_weak (f : Lp ℝ 2 μ) (v : H) :
    D0 (R f) v + 2 * M0 (R f) v = ⟪f, val v⟫_ℝ := by
  rw [resolvent_eq_solve]
  have hw := (a₀).solve_weak (load f) v
  rw [LocalMaximalitySourceShifted.reference_apply] at hw
  exact hw

/-- The native load pairing is integration, as in `MassWeak.loadLinear_apply`. -/
theorem resolvent_weak_integral (f : X → ℝ) (hf : MemLp f 2 μ) (v : H) :
    D0 (R (hf.toLp f)) v + 2 * M0 (R (hf.toLp f)) v = ∫ x, f x * val v x ∂μ := by
  rw [resolvent_weak, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp] with x hx
  rw [hx]
  simp [mul_comm]

/-- Test with the solution and complete the square in the solution's L² norm. -/
theorem resolvent_energy_bound (f : Lp ℝ 2 μ) :
    Real.sqrt (D0 (R f) (R f)) ≤ ‖f‖ / Real.sqrt 8 := by
  have htest := resolvent_weak Γ h pr e ep sm hg A f (R f)
  change D0 (R f) (R f) + 2 * ⟪val (R f), val (R f)⟫_ℝ = _ at htest
  rw [real_inner_self_eq_norm_sq] at htest
  have hcs := real_inner_le_norm f (val (R f))
  have hD : D0 (R f) (R f) ≤ ‖f‖ ^ 2 / 8 := by
    nlinarith [sq_nonneg (‖val (R f)‖ - ‖f‖ / 4)]
  calc
    _ ≤ Real.sqrt (‖f‖ ^ 2 / 8) := Real.sqrt_le_sqrt hD
    _ = _ := by rw [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)]

/-- Use the same native space for the trial and inverse columns. The two loads
are the member's physical mass defect and the unweighted trial-square sum. -/
theorem consumer_fields {Dir : Type*} [AddCommGroup Dir] [Module ℝ Dir]
    (D : TraceAssembledNative.RawData H H (Lp ℝ 2 μ) Dir X)
    (hm : MemLp D.m 2 μ)
    (htrial : MemLp (fun x => ∑ i, (val (D.trial i) x) ^ 2) 2 μ)
    (hB : D.B = D0) (hR : D.R = R) (hL2 : D.L2 = fun f => ‖f‖)
    (hmE : D.mE = hm.toLp D.m)
    (hWhatE : D.WhatE = htrial.toLp (fun x => ∑ i, (val (D.trial i) x) ^ 2))
    (hpsiChoice : D.psi = R (hm.toLp D.m))
    (hchiChoice : D.chiW = R (htrial.toLp (fun x => ∑ i, (val (D.trial i) x) ^ 2)))
    (hload : ‖hm.toLp D.m‖ ≤ Real.sqrt 8 * D.I.gpsi * D.t ^ 2) :
    (∀ f, Real.sqrt (D.B (D.R f) (D.R f)) ≤ D.L2 f / Real.sqrt 8) ∧
      D.psi = D.R D.mE ∧ D.chiW = D.R D.WhatE ∧
      Real.sqrt (D.B D.psi D.psi) ≤ D.I.gpsi * D.t ^ 2 := by
  rw [hB, hR, hL2, hmE, hWhatE]
  refine ⟨resolvent_energy_bound Γ h pr e ep sm hg A, hpsiChoice, hchiChoice, ?_⟩
  rw [hpsiChoice]
  apply (resolvent_energy_bound Γ h pr e ep sm hg A _).trans
  apply (div_le_iff₀ (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 8))).2
  calc
    _ ≤ Real.sqrt 8 * D.I.gpsi * D.t ^ 2 := hload
    _ = _ := by ring

/-- The load bound used by the consumer is exactly the manuscript's bound. -/
theorem load_budget_eq (I : QuarticBudgetMonotone.Inputs) (t : ℝ) :
    Real.sqrt 8 * I.gpsi * t ^ 2 = I.S * t ^ 2 := by
  have hs : Real.sqrt (8 : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.2 (by norm_num))
  unfold QuarticBudgetMonotone.Inputs.gpsi
  field_simp [hs]
  <;> ring

end Bolza.NativeReferenceLoads

#print axioms Bolza.NativeReferenceLoads.resolvent
#print axioms Bolza.NativeReferenceLoads.resolvent_eq_solve
#print axioms Bolza.NativeReferenceLoads.resolvent_weak
#print axioms Bolza.NativeReferenceLoads.resolvent_weak_integral
#print axioms Bolza.NativeReferenceLoads.resolvent_energy_bound
#print axioms Bolza.NativeReferenceLoads.consumer_fields
#print axioms Bolza.NativeReferenceLoads.load_budget_eq
