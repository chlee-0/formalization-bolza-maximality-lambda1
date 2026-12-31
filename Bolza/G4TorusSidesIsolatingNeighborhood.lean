/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.G4TorusSidesCyclicTraceIsolation
import Bolza.G4PushOffTube
import Bolza.PaperSkeleton.Straightening.Simplicity

@[expose] public section
set_option autoImplicit false

namespace Bolza.G4TorusSidesIsolatingNeighborhood

open Set Topology
open PaperSkeleton.Model PaperSkeleton.ClosedGeodesics PaperSkeleton.ClosedGeodesicsLoops
open PaperSkeleton.Straightening.Simplicity (projection_eq_iff_deck)
open G4AmbientBridgeCylinder G4TorusSidesCyclicTraceIsolation
open scoped UpperHalfPlane

variable {X : Surface} {g : X.group} (a : AxisData X g)

/-- The union over the entire deck group is the full inverse image
of the surface trace. -/
theorem full_preimage_eq_translatedTraces (G : C(ℝ, ℍ)) :
    cylinderProjection a ⁻¹' range (X.projection ∘ G) =
      translatedTraces a G univ := by
  ext z
  constructor
  · rintro ⟨t, ht⟩
    obtain ⟨w, hw⟩ := (cylinderPoint_openQuotient a).surjective z
    have he : X.projection (G t) = X.projection w := by
      rw [← cylinderProjection_point a w, hw]
      exact ht
    obtain ⟨k, hk⟩ := (projection_eq_iff_deck X _ _).mp he
    exact ⟨k, mem_univ _, t, (congrArg (cylinderPoint a) hk).trans hw⟩
  · rintro ⟨k, _, t, rfl⟩
    exact ⟨t, by simp only [Function.comp_apply, cylinderProjection_point, projection_invariant]⟩

/-- Thicken a compact region with injective projection while excluding
all selected competing lifts of each of the two marked curves. -/
theorem exists_isolating_neighborhood
    {A : Set Cylinder} (hA : IsCompact A) (hi : InjOn (cylinderProjection a) A)
    (G H : C(ℝ, ℍ))
    (hG : ∀ t : ℝ, G (t + 1) = (g : ℍ ≃ᵢ ℍ) (G t))
    (hH : ∀ t : ℝ, H (t + 1) = (g : ℍ ≃ᵢ ℍ) (H t))
    (T U : Set X.group)
    (hT : Disjoint A (translatedTraces a G T)) (hU : Disjoint A (translatedTraces a H U)) :
    ∃ W : Set Cylinder, IsOpen W ∧ A ⊆ W ∧ InjOn (cylinderProjection a) W ∧
      Disjoint W (translatedTraces a G T) ∧ Disjoint W (translatedTraces a H U) := by
  have hlocal (z : Cylinder) (_ : z ∈ A) :
      ∃ V ∈ nhds z, InjOn (cylinderProjection a) (V ∩ (univ : Set Cylinder)) := by
    obtain ⟨V, ho, hz, hinj⟩ := cylinderProjection_locally_injective a z
    exact ⟨V, ho.mem_nhds hz, hinj.mono inter_subset_left⟩
  obtain ⟨V, ho, hAV, hinj⟩ := G4PushOffTube.exists_relative_injective_tube
    (cylinderProjection_continuous a) hA hi hlocal
  have hG' := (isClosed_translatedTraces a G hG T).isOpen_compl
  have hH' := (isClosed_translatedTraces a H hH U).isOpen_compl
  refine ⟨V ∩ ((translatedTraces a G T)ᶜ ∩ (translatedTraces a H U)ᶜ),
    ho.inter (hG'.inter hH'), ?_, ?_, ?_, ?_⟩
  · exact fun _ hz => ⟨hAV hz, disjoint_left.mp hT hz, disjoint_left.mp hU hz⟩
  · have hVi : InjOn (cylinderProjection a) V := by
      simpa only [inter_univ] using hinj
    exact hVi.mono inter_subset_left
  · exact disjoint_left.mpr (fun _ hz => hz.2.1)
  · exact disjoint_left.mpr (fun _ hz => hz.2.2)

end Bolza.G4TorusSidesIsolatingNeighborhood
