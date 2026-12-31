/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Mathlib.Topology.ContinuousMap.Basic
import Mathlib.Topology.Separation.Hausdorff

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.TorusSideHandleCompactPasting

open Topology

/-- Compatible maps on finitely many compact parametrizations descend to
the Hausdorff space that they cover. -/
theorem exists_paste {ι : Type*} [Finite ι] {D : ι → Type*}
    [∀ i, TopologicalSpace (D i)] [∀ i, CompactSpace (D i)]
    {Y Z : Type*} [TopologicalSpace Y] [T2Space Y] [TopologicalSpace Z]
    (p : ∀ i, C(D i, Y)) (g : ∀ i, C(D i, Z))
    (hcover : ∀ y : Y, ∃ i x, p i x = y)
    (hglue : ∀ i j (x : D i) (y : D j), p i x = p j y → g i x = g j y) :
    ∃ F : C(Y, Z), ∀ i x, F (p i x) = g i x := by
  let P : C((Σ i, D i), Y) := ⟨fun x => p x.1 x.2, continuous_sigma fun i => (p i).continuous⟩
  let G : C((Σ i, D i), Z) := ⟨fun x => g x.1 x.2, continuous_sigma fun i => (g i).continuous⟩
  have hs : Function.Surjective P := by
    intro y
    obtain ⟨i, x, hx⟩ := hcover y
    exact ⟨⟨i, x⟩, hx⟩
  have hq := IsQuotientMap.of_surjective_continuous hs P.continuous
  have hg : Function.FactorsThrough G P := by
    intro x y h
    exact hglue x.1 y.1 x.2 y.2 h
  refine ⟨hq.lift G hg, fun i x => ?_⟩
  exact congrArg (fun U : C((Σ i, D i), Z) => U ⟨i, x⟩) (hq.lift_comp G hg)

end Bolza.TorusSideHandleCompactPasting
