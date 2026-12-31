/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module
public import Bolza.LocalMaximalityChartDifferentiable
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Bolza.LocalMaximalityInverseGerm
open Topology Bundle
open scoped Manifold ContDiff
local notation "P" => 𝓘(ℝ,ThinPartFermi.Plane)
local notation "IR" => 𝓘(ℝ,ℝ)
/-- The actual equivalence inverse follows from Id+B and the square law. -/
theorem inverse_apply {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (A : V ≃L[ℝ] V) (B : V →L[ℝ] V) (t : ℝ)
    (hA : ∀ v,A v=v+B v) (hB : ∀ v,B (B v)=t • v) (hd : 1-t≠0) (v : V) :
    A.symm v=(1-t)⁻¹ • (v-B v) := by
  apply A.injective
  rw [A.apply_symm_apply]
  symm
  calc
    A ((1-t)⁻¹ • (v-B v))=(1-t)⁻¹ • ((1-t) • v) := by
      rw [map_smul,hA]
      simp only [map_sub,hB]
      congr 1
      module
    _ = v := by rw [smul_smul,inv_mul_cancel₀ hd,one_smul]

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ThinPartFermi.Plane M]
    [IsManifold P ω M]
/-- A proved inverse formula and pointwise scalar/field admission give inverse germ admission. -/
theorem inverse_differentiable
    (B : (q : M) → TangentSpace P q →L[ℝ] TangentSpace P q)
    (A : (q : M) → TangentSpace P q ≃L[ℝ] TangentSpace P q) (d : M → ℝ)
    (hform : ∀ q v,(A q).symm v=d q • (v-B q v))
    (p : M) (Y : (q : M) → TangentSpace P q)
    (hd : MDifferentiableAt P IR d p)
    (hY : MDifferentiableAt P (P).tangent (fun q => (⟨q,Y q⟩ : TangentBundle P M)) p)
    (hBY : MDifferentiableAt P (P).tangent (fun q => (⟨q,B q (Y q)⟩ : TangentBundle P M)) p) :
    MDifferentiableAt P (P).tangent
      (fun q => (⟨q,(A q).symm (Y q)⟩ : TangentBundle P M)) p := by
  have h := hd.smul_section (mdifferentiableAt_sub_section hY hBY)
  apply h.congr_of_eventuallyEq
  filter_upwards [] with q
  apply congrArg (fun v : TangentSpace P q => (⟨q,v⟩ : TangentBundle P M))
  exact hform q (Y q)
end Bolza.LocalMaximalityInverseGerm
run_cmd do
  for n in [``Bolza.LocalMaximalityInverseGerm.inverse_apply,
      ``Bolza.LocalMaximalityInverseGerm.inverse_differentiable] do
    let i ← Lean.getConstInfo n
    if i.type.hasSorry then Lean.throwError m!"{n}: recovery in type"
    if let some e := i.value? then
      if e.hasSorry then Lean.throwError m!"{n}: recovery in body"
