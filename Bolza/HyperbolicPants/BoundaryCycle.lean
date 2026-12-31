/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Mathlib.Topology.UnitInterval
public import Mathlib.Topology.Separation.Hausdorff

@[expose] public section
noncomputable section

namespace Bolza.HyperbolicPants.BoundaryCycle
open Function Set _root_.Topology

/-- A boundary covered by six interval charts in cyclic order. -/
structure Cycle (X : Type*) [TopologicalSpace X] where
  vertex : Fin 6 → X
  edge : Fin 6 → unitInterval → X
  start : ∀ i, edge i 0 = vertex i
  finish : ∀ i, edge i 1 = vertex (i + 1)
  vertex_injective : Injective vertex
  edge_injective : ∀ i, Injective (edge i)
  edge_continuous : ∀ i, Continuous (edge i)
  cover : ∀ x, ∃ i t, edge i t = x
  cross : ∀ {i j t u}, i ≠ j → edge i t = edge j u → t = 0 ∨ t = 1

abbrev Parameters := Σ _ : Fin 6, unitInterval

def evaluate {X : Type*} [TopologicalSpace X] (c : Cycle X) (a : Parameters) : X :=
  c.edge a.1 a.2

private theorem same_fibres {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (c : Cycle X) (d : Cycle Y) {i j : Fin 6} {t u : unitInterval}
    (h : c.edge i t = c.edge j u) : d.edge i t = d.edge j u := by
  by_cases hij : i = j
  · subst j
    rw [c.edge_injective i h]
  · rcases c.cross hij h with rfl | rfl <;>
      rcases c.cross (Ne.symm hij) h.symm with rfl | rfl <;>
      simp only [c.start, c.finish] at h <;>
      simp only [d.start, d.finish] <;>
      exact congrArg d.vertex (c.vertex_injective h)

private theorem evaluate_continuous {X : Type*} [TopologicalSpace X] (c : Cycle X) :
    Continuous (evaluate c) :=
  continuous_sigma c.edge_continuous

private theorem evaluate_surjective {X : Type*} [TopologicalSpace X] (c : Cycle X) :
    Surjective (evaluate c) := by
  intro x
  obtain ⟨i, t, h⟩ := c.cover x
  exact ⟨⟨i, t⟩, h⟩

private theorem evaluate_factors {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (c : Cycle X) (d : Cycle Y) : FactorsThrough (evaluate d) (evaluate c) := by
  rintro ⟨i, t⟩ ⟨j, u⟩ h
  exact same_fibres c d (i := i) (j := j) (t := t) (u := u) h

private def descend {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (c : Cycle X) (d : Cycle Y) (x : X) : Y :=
  evaluate d (surjInv (evaluate_surjective c) x)

private theorem descend_evaluate {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (c : Cycle X) (d : Cycle Y) (a : Parameters) :
    descend c d (evaluate c a) = evaluate d a := by
  let p := surjInv (evaluate_surjective c) (evaluate c a)
  have hp : evaluate c p = evaluate c a :=
    rightInverse_surjInv (evaluate_surjective c) (evaluate c a)
  exact evaluate_factors c d hp

private theorem descend_edge {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (c : Cycle X) (d : Cycle Y) (i : Fin 6) (t : unitInterval) :
    descend c d (c.edge i t) = d.edge i t :=
  descend_evaluate c d ⟨i, t⟩

private theorem descend_continuous {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [T2Space X] (c : Cycle X) (d : Cycle Y) : Continuous (descend c d) := by
  have hq := IsQuotientMap.of_surjective_continuous
    (evaluate_surjective c) (evaluate_continuous c)
  have h : descend c d ∘ evaluate c = evaluate d := funext (descend_evaluate c d)
  exact hq.continuous_iff.mpr (h.symm ▸ evaluate_continuous d)

private theorem descend_inverse {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [T2Space X] [T2Space Y] (c : Cycle X) (d : Cycle Y) (x : X) :
    descend d c (descend c d x) = x := by
  obtain ⟨i, t, rfl⟩ := c.cover x
  rw [descend_edge, descend_edge]

/-- Matching the six charts gives a homeomorphism of labelled boundaries. -/
theorem exists_match {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [T2Space X] [T2Space Y] (c : Cycle X) (d : Cycle Y) :
    ∃ e : X ≃ₜ Y, ∀ i t, e (c.edge i t) = d.edge i t := by
  let e : X ≃ₜ Y :=
    { toFun := descend c d
      invFun := descend d c
      left_inv := descend_inverse c d
      right_inv := descend_inverse d c
      continuous_toFun := descend_continuous c d
      continuous_invFun := descend_continuous d c }
  exact ⟨e, descend_edge c d⟩

end Bolza.HyperbolicPants.BoundaryCycle
