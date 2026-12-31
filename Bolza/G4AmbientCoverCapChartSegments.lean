/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.G4AmbientCoverCapAccess
public import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Normed.Module.Convex

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.G4AmbientCoverCapChartSegments

open Set Metric Topology
open G4AmbientCoverCapAccess (Joined)

/-- A straight segment in the coordinate ball pulls back to a simple
connector. The guard only has to be checked at its coordinate values. -/
theorem joined_of_safe_chart_segment {U S : Set ℂ} (g : U → ℂ) (hg : IsOpenEmbedding g)
    {c : ℂ} {r : ℝ} (hball : ball c r ⊆ range g) {x y : U}
    (hx : g x ∈ ball c r) (hy : g y ∈ ball c r)
    (hguard : ∀ (t : unitInterval) (u : U), g u = (Path.segment (g x) (g y)) t → u.val ∈ S) :
    Joined S x.val y.val := by
  by_cases hxy : x = y
  · exact Or.inl (congrArg Subtype.val hxy)
  let s := Path.segment (g x) (g y)
  have hsi : Function.Injective s := Path.segment_injective_of_ne (fun h => hxy (hg.injective h))
  have hsub : range s ⊆ range g :=
    (Path.range_segment (g x) (g y)).subset.trans (((convex_ball c r).segment_subset hx hy).trans hball)
  let E := hg.isEmbedding.toHomeomorph
  let v (t : unitInterval) : range g := ⟨s t, hsub (mem_range_self t)⟩
  let u (t : unitInterval) : U := E.symm (v t)
  have huc : Continuous u := E.symm.continuous.comp (s.continuous.subtype_mk _)
  have hread (t : unitInterval) : g (u t) = s t :=
    congrArg Subtype.val (E.apply_symm_apply (v t))
  have h₀ : u 0 = x := hg.injective ((hread 0).trans s.source)
  have h₁ : u 1 = y := hg.injective ((hread 1).trans s.target)
  let q : Path x.val y.val :=
    ⟨⟨fun t => (u t).val, continuous_subtypeVal.comp huc⟩,
      congrArg Subtype.val h₀, congrArg Subtype.val h₁⟩
  refine Or.inr ⟨q, ?_, ?_⟩
  · intro t t' he
    have he' : u t = u t' := Subtype.ext he
    exact hsi ((hread t).symm.trans ((congrArg g he').trans (hread t')))
  · rintro _ ⟨t, rfl⟩
    exact hguard t (u t) (hread t)

end Bolza.G4AmbientCoverCapChartSegments
