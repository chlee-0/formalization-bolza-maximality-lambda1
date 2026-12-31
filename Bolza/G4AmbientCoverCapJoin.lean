/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.MetricPants.ReferencePathJoin
public import Mathlib.Analysis.Complex.Basic
import all Bolza.G4TorusSidesCrosscutTrim
import Mathlib.Topology.Order.Compact

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.G4AmbientCoverCapJoin

open Set
open G4TorusSidesCrosscutTrim (subpath_injective)
open PaperSkeleton.MetricPants.ReferencePathJoin (trans_injective)

private theorem subpath_subset {x y : ℂ} (p : Path x y) {s t : unitInterval}
    (hst : s ≤ t) : range (p.subpath s t) ⊆ range p := by
  rw [Path.range_subpath_of_le p s t hst]
  exact image_subset_range _ _

/-- Join two embedded cap pieces by trimming at the first meeting on
the first piece. The new cap uses only points of the two old pieces. -/
theorem exists_simple_join {x y z : ℂ} (p : Path x y) (q : Path y z)
    (hp : Function.Injective p) (hq : Function.Injective q) (hxz : x ≠ z) :
    ∃ s : Path x z, Function.Injective s ∧ range s ⊆ range p ∪ range q := by
  let T := p ⁻¹' range q
  have hT : IsCompact T := ((isCompact_range q.continuous).isClosed.preimage p.continuous).isCompact
  have hy : (1 : unitInterval) ∈ T := by
    change p 1 ∈ range q
    rw [p.target]
    exact ⟨0, q.source⟩
  obtain ⟨u, hu, hmin⟩ := hT.exists_isLeast ⟨1, hy⟩
  obtain ⟨v, hv⟩ : p u ∈ range q := hu
  have h₀ : (0 : unitInterval) ≤ u := u.property.1
  have h₁ : v ≤ (1 : unitInterval) := v.property.2
  by_cases hleft : u = 0
  · have he : x = q v := p.source.symm.trans ((congrArg p hleft.symm).trans hv.symm)
    have hvlt : v < 1 := lt_of_le_of_ne h₁ (fun h =>
      hxz (he.trans ((congrArg q h).trans q.target)))
    let r : Path x z := (q.subpath v 1).cast he q.target.symm
    have hr : range r = range (q.subpath v 1) := rfl
    exact ⟨r, subpath_injective q hq hvlt,
      hr.subset.trans ((subpath_subset q h₁).trans subset_union_right)⟩
  · have hult : 0 < u := lt_of_le_of_ne h₀ (Ne.symm hleft)
    by_cases hright : v = 1
    · have he : z = p u := q.target.symm.trans ((congrArg q hright.symm).trans hv)
      let r : Path x z := (p.subpath 0 u).cast p.source.symm he
      have hr : range r = range (p.subpath 0 u) := rfl
      exact ⟨r, subpath_injective p hp hult,
        hr.subset.trans ((subpath_subset p h₀).trans subset_union_left)⟩
    · have hvlt : v < 1 := lt_of_le_of_ne h₁ hright
      let a : Path x (p u) := (p.subpath 0 u).cast p.source.symm rfl
      let b : Path (p u) z := (q.subpath v 1).cast hv.symm q.target.symm
      have ha : range a = range (p.subpath 0 u) := rfl
      have hb : range b = range (q.subpath v 1) := rfl
      refine ⟨a.trans b, trans_injective a b (subpath_injective p hp hult)
        (subpath_injective q hq hvlt) ?_, ?_⟩
      · intro w hw hw'
        rw [ha, Path.range_subpath_of_le p 0 u h₀] at hw
        obtain ⟨t, ht, rfl⟩ := hw
        have htT : t ∈ T := subpath_subset q h₁ (hb.subset hw')
        exact congrArg p (le_antisymm ht.2 (hmin htT))
      · rw [Path.trans_range, ha, hb]
        exact union_subset_union (subpath_subset p h₀) (subpath_subset q h₁)

end Bolza.G4AmbientCoverCapJoin
