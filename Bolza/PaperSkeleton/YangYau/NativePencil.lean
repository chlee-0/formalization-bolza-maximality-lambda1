/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.YangYau.AnalyticGenus
import Bolza.PaperSkeleton.YangYau.CanonicalPencil
import Bolza.PaperSkeleton.YangYau.GonalityDivisor

noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.YangYau.NativePencil

open Model
open TauCeti.RiemannSurface
open scoped Manifold

/-- A supplied genus-at-least-two surface with its complex atlas
has a finite map to the sphere of degree at most its native genus. -/
theorem exists_sphere_map_degree_le_genus (X : Surface) [ChartedSpace ℂ X.carrier]
    [IsManifold 𝓘(ℂ) 1 X.carrier] (g : ℕ) (hg : HasGenus X g) (hTwo : 2 ≤ g) :
    ∃ f : FiniteHolomorphicMap X.carrier (OnePoint ℂ), degree f ≤ g := by
  letI := AnalyticGenus.carrier_connected X
  have hGenus : analyticGenus X.carrier = g := AnalyticGenus.analytic_genus_eq X g hg
  have hTwoAnalytic : 2 ≤ analyticGenus X.carrier := by rwa [hGenus]
  obtain ⟨D, hEffective, hDegree, hSections⟩ :=
    CanonicalPencil.exists_effective_divisor hTwoAnalytic
  obtain ⟨f, hBound⟩ :=
    GonalityDivisor.exists_finiteHolomorphicMap_degree_le D hEffective hSections
  rw [hDegree, hGenus] at hBound
  exact ⟨f, by exact_mod_cast hBound⟩

#print axioms GonalityDivisor.exists_finiteHolomorphicMap_degree_le
#print axioms exists_sphere_map_degree_le_genus

end Bolza.PaperSkeleton.YangYau.NativePencil
