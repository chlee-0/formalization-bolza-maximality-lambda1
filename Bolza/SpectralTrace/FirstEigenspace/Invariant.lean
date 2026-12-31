/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Mathlib.RepresentationTheory.Intertwining
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Data.Real.Basic

/-! The irreducibility conditions used in the algebraic identification. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.SpectralTrace.FirstEigenspace.Invariant

variable {W : Type*} [AddCommGroup W] [Module ℝ W]

def Stable (S : Submodule ℝ W) (f : Module.End ℝ W) : Prop :=
  ∀ w ∈ S, f w ∈ S

def Irreducible {D : Type*} [Monoid D] (U : Representation ℝ D W) : Prop :=
  ∀ S : Submodule ℝ W, (∀ d, Stable S (U d)) → S = ⊥ ∨ S = ⊤

/-- In dimension three, excluding invariant lines and planes is exactly the
condition that each invariant subspace is bottom or top. -/
theorem irreducible_of_no_line_or_plane {D : Type*} [Monoid D] (U : Representation ℝ D W)
    [FiniteDimensional ℝ W] (hd : Module.finrank ℝ W = 3)
    (h : ∀ S : Submodule ℝ W, (∀ d, Stable S (U d)) →
      Module.finrank ℝ S ≠ 1 ∧ Module.finrank ℝ S ≠ 2) : Irreducible U := by
  intro S hS
  by_cases hb : S = ⊥
  · exact Or.inl hb
  right
  apply Submodule.eq_top_of_finrank_eq
  have hp : 0 < Module.finrank ℝ S := Nat.pos_of_ne_zero
    (fun hz => hb (Submodule.finrank_eq_zero.mp hz))
  have hle := S.finrank_le
  obtain ⟨h1, h2⟩ := h S hS
  omega

/-- A nonzero map into an irreducible representation is onto. -/
theorem intertwiner_surjective {D V : Type*} [Monoid D] [AddCommGroup V] [Module ℝ V]
    {R : Representation ℝ D V} {U : Representation ℝ D W} (hU : Irreducible U)
    (T : Representation.IntertwiningMap R U) (hT : T ≠ 0) : Function.Surjective T := by
  have hr := hU T.toLinearMap.range (by
    intro d v hv
    obtain ⟨w, rfl⟩ := hv
    exact ⟨R d w, DFunLike.congr_fun (T.isIntertwining' d) w⟩)
  rcases hr with hbot | htop
  · exact False.elim (hT (Representation.IntertwiningMap.ext (LinearMap.range_eq_bot.mp hbot)))
  · exact LinearMap.range_eq_top.mp htop

end Bolza.SpectralTrace.FirstEigenspace.Invariant
