/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThetaFamily.MobiusAtlas
public import Mathlib.Topology.Path

@[expose] public section
noncomputable section

namespace Bolza.ThetaFamily.AtlasMetric.Chain

open scoped UpperHalfPlane unitInterval
open Set Topology
open ThetaFamily.MobiusAtlas

universe u v
variable {X : Type u} [TopologicalSpace X] {A : MobiusAtlas.{u, v} X}
variable {x y z : X}

/-- A native segment lifted through one chart. Its entire path lies in the chart domain. -/
structure Link (A : MobiusAtlas.{u, v} X) (x y : X) where
  index : A.ι
  path : Path x y
  mem_dom : ∀ s, path s ∈ A.dom index
  dist_path : ∀ s t : unitInterval,
    dist (A.chart index (path s)) (A.chart index (path t)) =
      dist (A.chart index x) (A.chart index y) * |(s : ℝ) - t|

def Link.cost (L : Link A x y) : ℝ :=
  dist (A.chart L.index x) (A.chart L.index y)

theorem Link.cost_nonneg (L : Link A x y) : 0 ≤ L.cost := dist_nonneg

def Link.reverse (L : Link A x y) : Link A y x where
  index := L.index
  path := L.path.symm
  mem_dom s := L.mem_dom (unitInterval.symm s)
  dist_path s t := by
    change dist (A.chart L.index (L.path (unitInterval.symm s)))
      (A.chart L.index (L.path (unitInterval.symm t))) = _
    rw [L.dist_path, dist_comm (A.chart L.index y), abs_sub_comm (s : ℝ)]
    congr 1
    change |(1 - (s : ℝ)) - (1 - (t : ℝ))| = |(t : ℝ) - (s : ℝ)|
    congr 1
    ring

@[simp] theorem Link.cost_reverse (L : Link A x y) : L.reverse.cost = L.cost :=
  dist_comm _ _

/-- Affine restriction, including reversed or constant subsegments. -/
def Link.sub (L : Link A x y) (s t : unitInterval) : Link A (L.path s) (L.path t) where
  index := L.index
  path :=
    { toFun := fun u => L.path (Icc.convexComb s t u)
      continuous_toFun := L.path.continuous.comp (Icc.continuous_convexComb _ _)
      source' := by simp
      target' := by simp }
  mem_dom u := L.mem_dom _
  dist_path a b := by
    change dist (A.chart L.index (L.path (Icc.convexComb s t a)))
      (A.chart L.index (L.path (Icc.convexComb s t b))) = _
    rw [L.dist_path, L.dist_path s t]
    simp only [Icc.coe_convexComb]
    have h : ((1 - (a : ℝ)) * s + a * t) - ((1 - (b : ℝ)) * s + b * t) =
        ((t : ℝ) - s) * ((a : ℝ) - b) := by ring
    rw [h, abs_mul, abs_sub_comm (t : ℝ), mul_assoc]

theorem Link.cost_sub (L : Link A x y) (s t : unitInterval) :
    (L.sub s t).cost = L.cost * |(s : ℝ) - t| :=
  L.dist_path s t

/-- An endpoint-indexed finite list. The indices enforce exact matching at each join. -/
inductive Chain (A : MobiusAtlas.{u, v} X) : X → X → Type (max u v)
  | nil (x : X) : Chain A x x
  | cons {x y z : X} (head : Link A x y) (tail : Chain A y z) : Chain A x z

def Chain.cost (c : Chain A x y) : ℝ :=
  Chain.rec (motive := fun _ _ _ => ℝ)
    (fun _ => 0) (fun L _ tailCost => L.cost + tailCost) c

theorem Chain.cost_nonneg (c : Chain A x y) : 0 ≤ c.cost := by
  induction c with
  | nil => exact (le_rfl : (0 : ℝ) ≤ 0)
  | cons L c ih => exact add_nonneg L.cost_nonneg ih

def Chain.append (c : Chain A x y) (d : Chain A y z) : Chain A x z :=
  Chain.rec (motive := fun p q _ => Chain A q z → Chain A p z)
    (fun _ d => d) (fun L _ appendTail d => .cons L (appendTail d)) c d

@[simp] theorem Chain.cost_append (c : Chain A x y) (d : Chain A y z) :
    (c.append d).cost = c.cost + d.cost := by
  induction c with
  | nil =>
    change d.cost = 0 + d.cost
    rw [zero_add]
  | cons L c ih =>
    change L.cost + (c.append d).cost = (L.cost + c.cost) + d.cost
    rw [ih, add_assoc]

def Chain.reverse (c : Chain A x y) : Chain A y x :=
  Chain.rec (motive := fun p q _ => Chain A q p)
    (fun p => .nil p)
    (fun L _ reverseTail => reverseTail.append (.cons L.reverse (.nil _))) c

@[simp] theorem Chain.cost_reverse (c : Chain A x y) : c.reverse.cost = c.cost := by
  induction c with
  | nil => rfl
  | cons L c ih =>
    change (c.reverse.append (.cons L.reverse (.nil _))).cost = L.cost + c.cost
    rw [cost_append, ih]
    change c.cost + (L.reverse.cost + 0) = L.cost + c.cost
    rw [L.cost_reverse, add_zero, add_comm]

/-- All points along all links lie in the prescribed set. -/
def Chain.Stays (c : Chain A x y) (U : Set X) : Prop :=
  Chain.rec (motive := fun _ _ _ => Prop)
    (fun _ => True) (fun L _ tailStays => (∀ s, L.path s ∈ U) ∧ tailStays) c

theorem Chain.Stays.mono (c : Chain A x y) {U V : Set X} (hUV : U ⊆ V)
    (hc : c.Stays U) : c.Stays V := by
  induction c with
  | nil => trivial
  | cons L c ih =>
    change (∀ s, L.path s ∈ U) ∧ c.Stays U at hc
    exact ⟨fun s => hUV (hc.1 s), ih hc.2⟩

end Bolza.ThetaFamily.AtlasMetric.Chain
