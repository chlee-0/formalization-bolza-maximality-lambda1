/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.Algebra.Module.Projective
public import Mathlib.LinearAlgebra.Basis.VectorSpace
@[expose] public section
noncomputable section
set_option autoImplicit false
namespace Bolza.LocalMaximalityL2Representative
open MeasureTheory
open scoped ENNReal
variable {X : Type*} [MeasurableSpace X] (m : Measure X)
/-- Square-integrable functions, before the AE quotient. -/
def functions : Submodule ℝ (X → ℂ) where
  carrier := {f | MemLp f 2 m}
  zero_mem' := by simpa using (MemLp.zero : MemLp (fun _ : X => (0 : ℂ)) 2 m)
  add_mem' := fun hf hg => hf.add hg
  smul_mem' := fun c f hf => hf.const_smul c
/-- The actual real-linear quotient map. -/
def quotient : functions m →ₗ[ℝ] Lp ℂ 2 m where
  toFun f := f.property.toLp f.val
  map_add' f g := MemLp.toLp_add f.property g.property
  map_smul' c f := MemLp.toLp_const_smul c f.property

theorem quotient_surjective : Function.Surjective (quotient m) := by
  intro f
  refine ⟨⟨f,Lp.memLp f⟩,?_⟩
  exact Lp.toLp_coeFn f (Lp.memLp f)

/-- An algebraic real-linear section. No pointwise continuity or bound is asserted. -/
def sectionMap : Lp ℂ 2 m →ₗ[ℝ] functions m :=
  Classical.choose ((quotient m).exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr (quotient_surjective m)))

theorem quotient_section (f : Lp ℂ 2 m) : quotient m (sectionMap m f)=f := by
  have H := Classical.choose_spec ((quotient m).exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr (quotient_surjective m)))
  exact DFunLike.congr_fun H f

variable {V : Type*} [AddCommGroup V] [Module ℝ V]
/-- Representatives of one actual quotient-valued coefficient map. -/
def representatives (d : V →ₗ[ℝ] Lp ℂ 2 m) : V →ₗ[ℝ] (X → ℂ) :=
  (functions m).subtype.comp ((sectionMap m).comp d)

theorem representatives_memLp (d : V →ₗ[ℝ] Lp ℂ 2 m) (u : V) :
    MemLp (representatives m d u) 2 m := (sectionMap m (d u)).property

theorem representatives_toLp (d : V →ₗ[ℝ] Lp ℂ 2 m) (u : V) :
    (representatives_memLp m d u).toLp (representatives m d u)=d u :=
  quotient_section m (d u)

theorem representatives_ae (d : V →ₗ[ℝ] Lp ℂ 2 m) (u : V) :
    representatives m d u =ᵐ[m] d u := by
  have H := (representatives_memLp m d u).coeFn_toLp
  rw [representatives_toLp] at H
  exact H.symm

/-- A literal nonzero finite-measure instance of the same construction. -/
theorem unit_nonzero : ∃ d : ℝ →ₗ[ℝ] (Unit → ℂ),
    (∀ u, MemLp (d u) 2 (Measure.dirac ())) ∧ d 1 =ᵐ[Measure.dirac ()] (fun _ => 1) := by
  let v : Lp ℂ 2 (Measure.dirac ()) := (memLp_const (1 : ℂ)).toLp (fun _ => 1)
  let D : ℝ →ₗ[ℝ] Lp ℂ 2 (Measure.dirac ()) := LinearMap.toSpanSingleton ℝ _ v
  refine ⟨representatives _ D,representatives_memLp _ D,?_⟩
  have H := representatives_ae (Measure.dirac ()) D 1
  have hv : D 1 = v := by simp [D]
  rw [hv] at H
  exact H.trans (memLp_const (1 : ℂ)).coeFn_toLp
end Bolza.LocalMaximalityL2Representative

run_cmd do
  for n in [``Bolza.LocalMaximalityL2Representative.functions, ``Bolza.LocalMaximalityL2Representative.quotient,
      ``Bolza.LocalMaximalityL2Representative.sectionMap, ``Bolza.LocalMaximalityL2Representative.quotient_surjective,
      ``Bolza.LocalMaximalityL2Representative.quotient_section, ``Bolza.LocalMaximalityL2Representative.representatives,
      ``Bolza.LocalMaximalityL2Representative.representatives_memLp, ``Bolza.LocalMaximalityL2Representative.representatives_toLp,
      ``Bolza.LocalMaximalityL2Representative.representatives_ae, ``Bolza.LocalMaximalityL2Representative.unit_nonzero] do
    let i ← Lean.getConstInfo n
    if i.type.hasSorry then Lean.throwError m!"{n}: recovery in type"
    if let some e := i.value? then
      if e.hasSorry then Lean.throwError m!"{n}: recovery in body"
