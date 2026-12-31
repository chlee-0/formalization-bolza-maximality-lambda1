/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.YangYau.EffectiveSubdivisor
import TauCeti.Analysis.Complex.RiemannSurface.Differential.Residue.Duality

noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.YangYau.CanonicalPencil

open Opposite TopologicalSpace
open TauCeti.AlgebraicGeometry (WeilDivisor)
open TauCeti.RiemannSurface
open OneForm
open scoped Manifold

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X]
  [CompactSpace X] [T2Space X] [ConnectedSpace X]

/-- Positive analytic genus supplies an effective canonical divisor. -/
theorem exists_effective_canonical (hg : 0 < analyticGenus X) :
    ∃ K : WeilDivisor X, 0 ≤ K ∧ IsCanonicalDivisor K := by
  have hfin : 0 < Module.finrank ℂ (holomorphicOneForms X) := by
    rwa [finrank_holomorphicOneForms_eq_analyticGenus]
  letI : Nontrivial (holomorphicOneForms X) := Module.nontrivial_of_finrank_pos (R := ℂ) hfin
  obtain ⟨⟨ω, hω⟩, hne⟩ := exists_ne (0 : holomorphicOneForms X)
  have hωne : ω ≠ 0 := fun h ↦ hne (by simp [h])
  have hhol := mem_holomorphicOneForms.mp hω
  have htop (x : X) : ω.order x ≠ ⊤ :=
    fun h ↦ hωne ((order_eq_top_iff_eq_zero hhol x).mp h)
  exact ⟨ω.divisor, divisor_nonneg hhol,
    isCanonicalDivisor_divisor (meromorphicAt_of_mem_holomorphicOneForms hω) htop⟩

/-- An effective canonical divisor contains a divisor of degree equal
to the analytic genus with at least two independent global sections. -/
theorem exists_effective_divisor (hg : 2 ≤ analyticGenus X) :
    ∃ D : WeilDivisor X, 0 ≤ D ∧ WeilDivisor.degree D = (analyticGenus X : ℤ) ∧
      1 < Module.finrank ℂ (divisorSections D ⊤) := by
  obtain ⟨K, hKeffective, hK⟩ := exists_effective_canonical (by omega : 0 < analyticGenus X)
  have hKdegree := hK.degree_eq_two_mul_analyticGenus_sub_two
  obtain ⟨D, hDeffective, hDK, hDdegree⟩ :=
    EffectiveSubdivisor.exists_of_degree_le K (analyticGenus X) hKeffective (by omega)
  have hRest : 0 ≤ K - D := sub_nonneg.mpr hDK
  have hRestdim := LinearMap.finrank_le_finrank_of_injective
    (f := ((divisorSheafMapOfLE hRest).hom.app (op (⊤ : Opens X))).hom)
    (divisorSheafMapOfLE_app_injective hRest ⊤)
  rw [finrank_divisorSheaf_zero] at hRestdim
  have hRR := IsCanonicalDivisor.finrank_divisorSheaf_sub_finrank_divisorSheaf D hK
  rw [hDdegree, (divisorSheafSectionsEquiv D ⊤).finrank_eq] at hRR
  exact ⟨D, hDeffective, hDdegree, by omega⟩

#print axioms exists_effective_canonical
#print axioms exists_effective_divisor

end Bolza.PaperSkeleton.YangYau.CanonicalPencil
