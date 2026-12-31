/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.Theta
public import Bolza.PaperSkeleton.Straightening.SimpleGeodesics
import Mathlib.Tactic.Group

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.MetricPants.CuffLifts

open Set Model Theta ClosedGeodesics ClosedGeodesicsAxis
open Straightening.Carriers Straightening.AxisTranslations Straightening.Simplicity
open Straightening.SimpleGeodesics ClosedGeodesicsLoops
open scoped UpperHalfPlane

/-- The chosen primitive generator for each *ambient* cuff. Boundary circles
of a cut piece will instead be indexed by orbits of lifts. -/
structure Generators {X : GenusTwo} {l : Lengths} (D : PantsDecomposition X l) where
  element : Fin 3 → X.val.group
  primitive : ∀ i, Primitive (element i)
  noCrossing : ∀ i (k : X.val.group), ¬ Crosses (element i) (k * element i * k⁻¹)
  represents : ∀ i, Represents X.val (element i) (D.curves i).path
  length : ∀ i, translationLength X.val (element i) = l.val i

variable {X : GenusTwo} {l : Lengths} {D : PantsDecomposition X l}

theorem generators_exist (D : PantsDecomposition X l) : Nonempty (Generators D) := by
  classical
  choose g hg hc hr hl using fun i => simpleGeodesic_class X.val (D.curves i)
  exact ⟨⟨g, hg, hc, hr, fun i => (hl i).symm.trans (D.lengths i)⟩⟩

private theorem path_range (c : Geodesics.SimpleGeodesic X.val) :
    range c.path = range c.periodicExtension := by
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨t, rfl⟩
    exact ⟨(t : ℝ), c.agrees t⟩
  · rw [periodic_range_eq_image_Ico _ c.periodic 0]
    rintro _ ⟨t, ht, rfl⟩
    exact ⟨⟨t, ht.1, (show t < 1 by simpa only [zero_add] using ht.2).le⟩,
      (c.agrees _).symm⟩

theorem projected_carrier (G : Generators D) (i : Fin 3) :
    X.val.projection '' carrier (G.element i) = range (D.curves i).path := by
  obtain ⟨a⟩ := axisData_nonempty X.val _ (G.primitive i).1
  rw [path_range]
  exact (simpleGeodesic_range_eq_projected_carrier _ a (G.represents i)
    ((D.lengths i).trans (G.length i).symm)).symm

theorem preimage_cuff (G : Generators D) (i : Fin 3) :
    X.val.projection ⁻¹' range (D.curves i).path =
      ⋃ k : X.val.group, carrier (k * G.element i * k⁻¹) := by
  rw [← projected_carrier G i]
  ext z
  simp only [mem_preimage, mem_image, mem_iUnion, carrier_conj]
  constructor
  · rintro ⟨w, hw, he⟩
    obtain ⟨k, hk⟩ := (projection_eq_iff_deck X.val w z).mp he
    exact ⟨k, w, hw, hk⟩
  · rintro ⟨k, w, hw, rfl⟩
    exact ⟨w, hw, (projection_invariant X.val k w).symm⟩

private theorem conj_ne {S : Surface} (g k : S.group) (hg : g ≠ 1) :
    k * g * k⁻¹ ≠ 1 := by
  intro h
  apply hg
  calc
    g = k⁻¹ * (k * g * k⁻¹) * k := by group
    _ = 1 := by rw [h]; simp

theorem disjoint_lifts (G : Generators D) (i j : Fin 3) (k m : X.val.group)
    (hne : carrier (k * G.element i * k⁻¹) ≠ carrier (m * G.element j * m⁻¹)) :
    Disjoint (carrier (k * G.element i * k⁻¹)) (carrier (m * G.element j * m⁻¹)) := by
  apply Set.disjoint_left.mpr
  intro z hz hw
  by_cases hij : i = j
  · subst j
    let n := k⁻¹ * m
    have he : n * G.element i * n⁻¹ = k⁻¹ * (m * G.element i * m⁻¹) * k := by
      dsimp [n]
      group
    have himage : ∀ g : X.val.group,
        carrier (k⁻¹ * g * (k⁻¹)⁻¹) = ((k⁻¹ : X.val.group) : ℍ ≃ᵢ ℍ) '' carrier g :=
      fun g => carrier_conj k⁻¹ g
    have hleft : k⁻¹ * (k * G.element i * k⁻¹) * (k⁻¹)⁻¹ = G.element i := by group
    have hright : k⁻¹ * (m * G.element i * m⁻¹) * (k⁻¹)⁻¹ = n * G.element i * n⁻¹ := by
      rw [he, inv_inv]
    have hl := himage (k * G.element i * k⁻¹)
    have hr := himage (m * G.element i * m⁻¹)
    rw [hleft] at hl
    rw [hright] at hr
    apply G.noCrossing i n
    refine ⟨(G.primitive i).1, conj_ne _ _ (G.primitive i).1, ?_, ?_⟩
    · intro heq
      exact hne ((Set.image_injective.mpr
        (((k⁻¹ : X.val.group) : ℍ ≃ᵢ ℍ).injective)) (hl.symm.trans (heq.trans hr)))
    · rw [hl, hr]
      exact ⟨_, mem_image_of_mem _ hz, mem_image_of_mem _ hw⟩
  · have hi : X.val.projection z ∈ range (D.curves i).path := by
      change z ∈ X.val.projection ⁻¹' range (D.curves i).path
      rw [preimage_cuff G i]
      exact mem_iUnion.mpr ⟨k, hz⟩
    have hj : X.val.projection z ∈ range (D.curves j).path := by
      change z ∈ X.val.projection ⁻¹' range (D.curves j).path
      rw [preimage_cuff G j]
      exact mem_iUnion.mpr ⟨m, hw⟩
    exact Set.disjoint_left.mp (D.disjoint hij) hi hj

end Bolza.PaperSkeleton.MetricPants.CuffLifts
