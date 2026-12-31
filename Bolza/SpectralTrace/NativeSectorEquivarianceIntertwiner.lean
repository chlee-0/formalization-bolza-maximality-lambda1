/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Mathlib.Algebra.Group.Subgroup.Lattice
public import Mathlib.LinearAlgebra.StdBasis
public import Mathlib.RepresentationTheory.Intertwining

/-! Extend the generator laws in the representation, then take the images of the resulting
intertwiners. The supremum used here coincides by definition with
`Representation.isotypicComponent` in TauCeti f98bd9c3,
`TauCeti/RepresentationTheory/Isotypic.lean`, lines 59–85. This Mathlib-only module
keeps the same definition available to the core check. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.SpectralTrace.NativeSectorEquivarianceIntertwiner

variable {k D V W : Type*} [CommSemiring k] [Group D]
  [AddCommMonoid V] [Module k V] [AddCommMonoid W] [Module k W]

theorem intertwines_inv
    (rho : Representation k D V) (U : Representation k D W)
    (F : V →ₗ[k] W) (g : D)
    (h : ∀ v, F (rho g v) = U g (F v)) :
    ∀ v, F (rho g⁻¹ v) = U g⁻¹ (F v) := by
  intro v
  have hh := congrArg (U g⁻¹) (h (rho g⁻¹ v))
  rw [Representation.self_inv_apply, Representation.inv_self_apply] at hh
  exact hh.symm

/-- Intertwining on generators implies intertwining on their subgroup closure. -/
theorem intertwines_on_closure
    (rho : Representation k D V) (U : Representation k D W)
    (F : V →ₗ[k] W) (s : Set D)
    (h : ∀ g ∈ s, ∀ v, F (rho g v) = U g (F v)) :
    ∀ g ∈ Subgroup.closure s, ∀ v, F (rho g v) = U g (F v) := by
  intro g hg
  refine Subgroup.closure_induction
    (p := fun g _ => ∀ v, F (rho g v) = U g (F v)) h ?_ ?_ ?_ hg
  · intro v
    simp only [map_one, Module.End.one_apply]
  · intro a b _ _ ha hb v
    simp only [map_mul, Module.End.mul_apply, ha, hb]
  · intro a _ ha
    exact intertwines_inv rho U F a ha

/-- Extend a tuple of components from a basis. The given laws are at the inverse
deck lifts because inverse pullback at `g⁻¹` composes values with the homeomorphism of `g`. -/
def intertwinerOfBasis {ι : Type*} (b : Module.Basis ι k V)
    (rho : Representation k D V) (U : Representation k D W) (s : Set D)
    (hgen : Subgroup.closure s = ⊤) (T : ι → W)
    (h : ∀ g ∈ s, ∀ i, b.constr k T (rho g⁻¹ (b i)) = U g⁻¹ (T i)) :
    Representation.IntertwiningMap rho U := by
  let F := b.constr k T
  refine ⟨F, fun g => LinearMap.ext fun v => ?_⟩
  change F (rho g v) = U g (F v)
  have hg : g ∈ Subgroup.closure s := by rw [hgen]; exact Subgroup.mem_top g
  refine intertwines_on_closure rho U F s ?_ g hg v
  intro a ha
  have hcomp : F.comp (rho a⁻¹) = (U a⁻¹).comp F := by
    apply b.ext
    intro i
    simpa only [F, LinearMap.comp_apply, Module.Basis.constr_basis] using h a ha i
  have hinv (x : V) : F (rho a⁻¹ x) = U a⁻¹ (F x) :=
    DFunLike.congr_fun hcomp x
  have hf := intertwines_inv rho U F a⁻¹ hinv
  simpa only [inv_inv] using hf

/-- The intertwiner takes each basis vector to the corresponding component. -/
theorem intertwinerOfBasis_apply_basis {ι : Type*} (b : Module.Basis ι k V)
    (rho : Representation k D V) (U : Representation k D W) (s : Set D)
    (hgen : Subgroup.closure s = ⊤) (T : ι → W)
    (h : ∀ g ∈ s, ∀ i, b.constr k T (rho g⁻¹ (b i)) = U g⁻¹ (T i)) (i : ι) :
    intertwinerOfBasis b rho U s hgen T h (b i) = T i :=
  b.constr_basis k T i

/-- The algebraic isotypic subspace, expressed as the sum of intertwiner ranges.
For an irreducible source, these ranges are zero or copies of the source. -/
def intertwinerSpan (rho : Representation k D V) (U : Representation k D W) :
    Submodule k W :=
  ⨆ F : Representation.IntertwiningMap rho U, LinearMap.range F.toLinearMap

/-- Every component of an intertwining image lies in the algebraic isotypic subspace. -/
theorem apply_mem_intertwinerSpan {rho : Representation k D V} {U : Representation k D W}
    (F : Representation.IntertwiningMap rho U) (v : V) :
    F v ∈ intertwinerSpan rho U :=
  (le_iSup (fun E : Representation.IntertwiningMap rho U => LinearMap.range E.toLinearMap)
    F) ⟨v, rfl⟩

end Bolza.SpectralTrace.NativeSectorEquivarianceIntertwiner
