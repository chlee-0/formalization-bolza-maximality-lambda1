/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThetaFamily.AtlasMetric.ChainCharts
import Mathlib.Topology.Connected.Clopen

@[expose] public section
noncomputable section

namespace Bolza.ThetaFamily.AtlasMetric.ChainDistance

open scoped UpperHalfPlane
open Set Metric Topology
open ThetaFamily.MobiusAtlas
open ThetaFamily.AtlasMetric.Chain
open ThetaFamily.AtlasMetric.ChainCharts

universe u v
variable {X : Type u} [TopologicalSpace X] (A : MobiusAtlas.{u, v} X)

/-- Reachability and its complement are both open because each point has a link neighborhood. -/
theorem chain_nonempty [ConnectedSpace X] (x y : X) : Nonempty (Chain A x y) := by
  let S : Set X := {p | Nonempty (Chain A x p)}
  have hlocal (p : X) : ∃ U : Set X, IsOpen U ∧ p ∈ U ∧
      ∀ q ∈ U, (q ∈ S ↔ p ∈ S) := by
    obtain ⟨i, hi⟩ := A.cover p
    obtain ⟨R, hR, hball⟩ := exists_chartClosedBall A i hi
    let U := chartPreimage A i (ball (A.chart i p) (R / 4))
    have hp : p ∈ U := ⟨hi, mem_ball_self (by positivity)⟩
    refine ⟨U, isOpen_chartPreimage A i isOpen_ball, hp, fun q hq => ?_⟩
    obtain ⟨L, _⟩ := link_in_chartBall A i _ hR hball hp hq
    exact ⟨fun ⟨c⟩ => ⟨c.append (.cons L.reverse (.nil _))⟩,
      fun ⟨c⟩ => ⟨c.append (.cons L (.nil _))⟩⟩
  have ho : IsOpen S := isOpen_iff_forall_mem_open.mpr fun p hp => by
    obtain ⟨U, hU, hpU, hmem⟩ := hlocal p
    exact ⟨U, fun q hq => (hmem q hq).mpr hp, hU, hpU⟩
  have hc : IsOpen Sᶜ := isOpen_iff_forall_mem_open.mpr fun p hp => by
    obtain ⟨U, hU, hpU, hmem⟩ := hlocal p
    exact ⟨U, fun q hq hqS => hp ((hmem q hq).mp hqS), hU, hpU⟩
  have he : S = univ := IsClopen.eq_univ ⟨isOpen_compl_iff.mp hc, ho⟩ ⟨x, ⟨.nil x⟩⟩
  exact show y ∈ S from he.symm ▸ mem_univ y

/-- The infimum of all costs of finite chains between the given endpoints. -/
def chainDist (x y : X) : ℝ :=
  sInf (range (Chain.cost : Chain A x y → ℝ))

theorem chainDist_le_cost {x y : X} (c : Chain A x y) : chainDist A x y ≤ c.cost :=
  csInf_le ⟨0, fun _ ⟨b, hb⟩ => hb ▸ b.cost_nonneg⟩ ⟨c, rfl⟩

theorem le_chainDist [ConnectedSpace X] {x y : X} {d : ℝ}
    (hd : ∀ c : Chain A x y, d ≤ c.cost) : d ≤ chainDist A x y := by
  obtain ⟨c⟩ := chain_nonempty A x y
  exact le_csInf ⟨c.cost, mem_range_self c⟩ (by rintro _ ⟨b, rfl⟩; exact hd b)

theorem exists_chain_cost_lt [ConnectedSpace X] {x y : X} {d : ℝ}
    (hd : chainDist A x y < d) : ∃ c : Chain A x y, c.cost < d := by
  by_contra! h
  exact hd.not_ge (le_chainDist A h)

theorem chainDist_self [ConnectedSpace X] (x : X) : chainDist A x x = 0 :=
  le_antisymm (chainDist_le_cost A (.nil x)) (le_chainDist A Chain.cost_nonneg)

theorem chainDist_comm [ConnectedSpace X] (x y : X) : chainDist A x y = chainDist A y x := by
  have h (p q : X) : chainDist A p q ≤ chainDist A q p :=
    le_chainDist A fun c => c.cost_reverse ▸ chainDist_le_cost A c.reverse
  exact le_antisymm (h x y) (h y x)

theorem chainDist_triangle [ConnectedSpace X] (x y z : X) :
    chainDist A x z ≤ chainDist A x y + chainDist A y z := by
  by_contra! h
  let ε := (chainDist A x z - (chainDist A x y + chainDist A y z)) / 2
  have hε : 0 < ε := half_pos (sub_pos.mpr h)
  obtain ⟨c, hc⟩ := exists_chain_cost_lt A (lt_add_of_pos_right (chainDist A x y) hε)
  obtain ⟨d, hd⟩ := exists_chain_cost_lt A (lt_add_of_pos_right (chainDist A y z) hε)
  have hcd := chainDist_le_cost A (c.append d)
  rw [Chain.cost_append] at hcd
  dsimp [ε] at hc hd
  linarith

end Bolza.ThetaFamily.AtlasMetric.ChainDistance
