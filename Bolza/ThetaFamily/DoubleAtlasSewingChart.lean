/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThetaFamily.DoubleAtlasSewingDomain
public import Bolza.ThetaFamily.DoubleAtlasGeometry

@[expose] public section
noncomputable section

namespace Bolza.ThetaFamily.DoubleAtlasSewingChart

open scoped UpperHalfPlane
open Set Metric Topology
open HyperbolicPolygons.Hexagon HyperbolicPolygons.Lines HyperbolicPolygons.Coordinates
open HyperbolicPants.Gluing
open ThetaFamily.Double ThetaFamily.CuffCircle
open ThetaFamily.DoubleAtlasSewingDomain ThetaFamily.DoubleAtlasClosedSewing
open ThetaFamily.DoubleAtlasGeometry

/-- The closed side opposite the cooriented line's half-plane. -/
def opposite (L : GeodesicLine) : Set ℍ :=
  {z | 0 ≤ form (coord z) L.outward}

private def halfIncl (D S : Set ℍ) (z : ↥(D ∩ S)) : D := ⟨z.val, z.property.1⟩

private theorem halfIncl_closed {D S : Set ℍ} (hS : IsClosed S) :
    IsClosedEmbedding (halfIncl D S) := by
  apply closedEmbedding_into hS
  · exact IsEmbedding.subtypeVal
  · ext z
    constructor
    · rintro ⟨u, rfl⟩
      exact u.property.2
    · intro hz
      exact ⟨⟨z.val, z.property, hz⟩, rfl⟩

private theorem plane_cover (L : GeodesicLine) (D : Set ℍ) :
    range (halfIncl D L.halfPlane) ∪ range (halfIncl D (opposite L)) = univ := by
  apply eq_univ_of_forall
  intro z
  rcases le_total (form (coord z.val) L.outward) 0 with hn | hp
  · exact Or.inl ⟨⟨z.val, z.property, hn⟩, rfl⟩
  · exact Or.inr ⟨⟨z.val, z.property, hp⟩, rfl⟩

/-- Descend the two half-disk coordinate maps to an open embedding on
the exact double quotient when the disk and pants identify the same pairs. -/
theorem sew_halfCharts {H : RightAngledHexagon} {t : Fin 3 → ℝ} {U : Bool → Set (Pants H)}
    (hopen : ∀ b, IsOpen (U b))
    (hglue : ∀ i s, cuffParam H i s ∈ U false ↔ paired H t i s ∈ U true)
    (L : GeodesicLine) {D : Set ℍ} (hD : IsOpen D)
    (e₀ : U false ≃ₜ ↥(D ∩ L.halfPlane)) (e₁ : U true ≃ₜ ↥(D ∩ opposite L))
    (hmatch : ∀ (x : U false) (y : U true),
      incl H t false x.val = incl H t true y.val ↔ (e₀ x).val = (e₁ y).val) :
    ∃ chart : sewnDomain H t U → ℍ,
      IsOpen (sewnDomain H t U) ∧ IsOpenEmbedding chart ∧ range chart = D ∧
      (∀ x, chart (sewnIncl U hglue false x) = (e₀ x).val) ∧
      ∀ y, chart (sewnIncl U hglue true y) = (e₁ y).val := by
  have hn : IsClosed L.halfPlane := isClosed_le (score_continuous L) continuous_const
  have hp : IsClosed (opposite L) := isClosed_le continuous_const (score_continuous L)
  let f₀ := halfIncl D L.halfPlane ∘ e₀
  let f₁ := halfIncl D (opposite L) ∘ e₁
  have hf₀ : IsClosedEmbedding f₀ := (halfIncl_closed hn).comp e₀.isClosedEmbedding
  have hf₁ : IsClosedEmbedding f₁ := (halfIncl_closed hp).comp e₁.isClosedEmbedding
  have hy : range f₀ ∪ range f₁ = univ := by
    change range (halfIncl D L.halfPlane ∘ e₀) ∪ range (halfIncl D (opposite L) ∘ e₁) = univ
    rw [Function.Surjective.range_comp e₀.surjective, Function.Surjective.range_comp e₁.surjective]
    exact plane_cover L D
  have hcross (x : U false) (y : U true) :
      sewnIncl U hglue false x = sewnIncl U hglue true y ↔ f₀ x = f₁ y := by
    constructor
    · intro he
      exact Subtype.ext ((hmatch x y).mp (congrArg Subtype.val he))
    · intro he
      exact Subtype.ext ((hmatch x y).mpr (congrArg Subtype.val he))
  obtain ⟨e, h₀, h₁⟩ := closed_pair_homeomorph (sewnIncl_closed hglue false)
    (sewnIncl_closed hglue true) hf₀ hf₁ (sewnIncl_cover hglue) hy hcross
  refine ⟨Subtype.val ∘ e, sewnDomain_open hopen hglue,
    hD.isOpenEmbedding_subtypeVal.comp e.isOpenEmbedding, ?_, ?_, ?_⟩
  · rw [Function.Surjective.range_comp e.surjective, Subtype.range_val]
  · intro x
    exact congrArg Subtype.val (h₀ x)
  · intro y
    exact congrArg Subtype.val (h₁ y)

end Bolza.ThetaFamily.DoubleAtlasSewingChart
