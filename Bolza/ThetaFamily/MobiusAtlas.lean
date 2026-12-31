/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThinPartUniformizingAction

@[expose] public section

namespace Bolza.ThetaFamily.MobiusAtlas

open scoped UpperHalfPlane MatrixGroups
open Filter Topology
open ThinPartUniformizingAction (nativeSL2)

universe u v

/-- An atlas with locally positive Möbius changes of coordinates. Chart
values outside their domains are irrelevant. -/
structure MobiusAtlas (X : Type u) [TopologicalSpace X] where
  ι : Type v
  dom : ι → Set X
  chart : ι → X → ℍ
  isOpen_dom : ∀ i, IsOpen (dom i)
  isOpenEmbedding_chart : ∀ i, IsOpenEmbedding (fun x : dom i => chart i x.val)
  cover : ∀ x, ∃ i, x ∈ dom i
  compat : ∀ i j x, x ∈ dom i → x ∈ dom j →
    ∃ a : SL(2, ℝ), ∀ᶠ y in 𝓝 x, chart j y = nativeSL2 a (chart i y)

end Bolza.ThetaFamily.MobiusAtlas
