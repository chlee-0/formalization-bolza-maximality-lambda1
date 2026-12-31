/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import TauCeti.Analysis.Complex.RiemannSurface.Divisor.Meromorphic
import TauCeti.Analysis.Complex.RiemannSurface.FunctionField.Divisor

namespace Bolza.PaperSkeleton.YangYau.GonalityDivisor

open TauCeti.RiemannSurface
open TauCeti.AlgebraicGeometry (WeilDivisor)
open scoped Manifold

universe u

variable {X : Type u} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X]
  [CompactSpace X] [T2Space X] [ConnectedSpace X]

/-- A second section of an effective divisor gives a nonconstant finite holomorphic
map (`Divisor/Meromorphic.lean:257`). Its fibre over infinity, counted with multiplicity,
is bounded by the divisor (`FunctionField/Divisor.lean:248,267`). -/
theorem exists_finiteHolomorphicMap_degree_le
    (D : WeilDivisor X) (hD : 0 ≤ D) (hSections : 1 < Module.finrank ℂ (divisorSections D ⊤)) :
    ∃ F : FiniteHolomorphicMap X (OnePoint ℂ), (degree F : ℤ) ≤ WeilDivisor.degree D := by
  obtain ⟨F, hOrder⟩ := exists_finiteHolomorphicMap_of_one_lt_finrank_divisorSections D hSections
  exact ⟨F, F.degree_le_degree_of_neg_le_meromorphicOrderAt hD hOrder⟩

end Bolza.PaperSkeleton.YangYau.GonalityDivisor
