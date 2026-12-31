/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module
public import Bolza.LocalMaximalityL2Representative
@[expose] public section
noncomputable section
set_option autoImplicit false
namespace Bolza.LocalMaximalityRealL2Section
open MeasureTheory
open scoped ENNReal
/-- Real scalar representatives of one actual quotient-linear value map. -/
theorem admission {X V : Type*} [MeasurableSpace X] [AddCommGroup V] [Module ℝ V]
    (m : Measure X) (d : V →ₗ[ℝ] Lp ℝ 2 m) :
    ∃ e : V →ₗ[ℝ] (X → ℝ), (∀ u,MemLp (e u) 2 m) ∧ (∀ u,e u =ᵐ[m] d u) := by
  let S : Submodule ℝ (X → ℝ) :=
    { carrier := {f | MemLp f 2 m}
      zero_mem' := MemLp.zero
      add_mem' := fun hf hg => hf.add hg
      smul_mem' := fun c f hf => hf.const_smul c }
  let q : S →ₗ[ℝ] Lp ℝ 2 m :=
    { toFun := fun f => f.property.toLp f.val
      map_add' := fun f g => MemLp.toLp_add f.property g.property
      map_smul' := fun c f => MemLp.toLp_const_smul c f.property }
  have hq : Function.Surjective q := by
    intro f
    exact ⟨⟨f,Lp.memLp f⟩,Lp.toLp_coeFn f (Lp.memLp f)⟩
  obtain ⟨s,hs⟩ := q.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hq)
  refine ⟨S.subtype.comp (s.comp d),fun u => (s (d u)).property,?_⟩
  intro u
  have H := (s (d u)).property.coeFn_toLp
  have he : q (s (d u))=d u := DFunLike.congr_fun hs (d u)
  change (fun x => (s (d u)).val x) =ᵐ[m] d u
  change ((s (d u)).property.toLp (s (d u)).val : X → ℝ) =ᵐ[m] _ at H
  rw [show (s (d u)).property.toLp (s (d u)).val=d u from he] at H
  exact H.symm
end Bolza.LocalMaximalityRealL2Section
run_cmd do
  let i ← Lean.getConstInfo ``Bolza.LocalMaximalityRealL2Section.admission
  if i.type.hasSorry then Lean.throwError "admission: recovery in type"
  if let some e := i.value? then
    if e.hasSorry then Lean.throwError "admission: recovery in body"
