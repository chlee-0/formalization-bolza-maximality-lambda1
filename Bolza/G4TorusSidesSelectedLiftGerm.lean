/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.G4TorusSidesIsolatingNeighborhood
public import Bolza.G4AmbientBridgeNativeTrace
import all Bolza.G4AmbientBridgeAvoidance

@[expose] public section
set_option autoImplicit false

namespace Bolza.G4TorusSidesSelectedLiftGerm

open Set Topology PaperSkeleton.Model PaperSkeleton.ClosedGeodesics PaperSkeleton.ClosedGeodesicsLoops
open G4AmbientBridgeCylinder G4TorusSidesCyclicTraceIsolation G4TorusSidesIsolatingNeighborhood
open G4AmbientBridgeAvoidance (translate_misses_trace range_projection)
open scoped UpperHalfPlane

/-- Near any point of the selected moving lift, the full native
preimage agrees with just that lift. Keep a neighborhood of
injective projection at the specified point. -/
theorem exists_selected_lift_germ {X : Surface} {g : X.group}
    (a : AxisData X g) {x : X.carrier} (p : Path x x)
    (hp : InjOn p {t : unitInterval | (t : ℝ) < 1}) (G : C(ℝ, ℍ))
    (hpr : ∀ t : unitInterval, X.projection (G (t : ℝ)) = p t)
    (hG : ∀ t : ℝ, G (t + 1) = (g : ℍ ≃ᵢ ℍ) (G t))
    {z : Cylinder} (hz : z ∈ range (cylinderPoint a ∘ G)) :
    ∃ U : Set Cylinder, IsOpen U ∧ z ∈ U ∧ InjOn (cylinderProjection a) U ∧
      ∀ y ∈ U, cylinderProjection a y ∈ range p ↔ y ∈ range (cylinderPoint a ∘ G) := by
  let T := {k : X.group | ¬ ∃ j : ℤ, k = g ^ j}
  have hclosed := isClosed_translatedTraces a G hG T
  have havoid : Disjoint (translatedTraces a G T) (range (cylinderPoint a ∘ G)) := by
    apply disjoint_left.mpr
    rintro _ ⟨k, hk, t, rfl⟩ hw
    exact disjoint_left.mp (translate_misses_trace a p hp G hpr hG k hk) (mem_range_self t) hw
  obtain ⟨V, hV, hzV, hi⟩ := cylinderProjection_locally_injective a z
  let U := V ∩ (translatedTraces a G T)ᶜ
  have hprange := range_projection p G hpr hG
  have hall : cylinderProjection a ⁻¹' range p = translatedTraces a G univ := by
    rw [← hprange]
    exact full_preimage_eq_translatedTraces a G
  refine ⟨U, hV.inter hclosed.isOpen_compl,
    ⟨hzV, fun h => disjoint_left.mp havoid h hz⟩, hi.mono inter_subset_left, ?_⟩
  intro y hy
  constructor
  · intro hy'
    obtain ⟨k, _, t, rfl⟩ := hall.subset hy'
    by_cases hk : k ∈ T
    · exact (hy.2 ⟨k, hk, t, rfl⟩).elim
    · have hnot : ¬ ¬ ∃ j : ℤ, k = g ^ j := hk
      obtain ⟨n, rfl⟩ := not_not.mp hnot
      exact ⟨t, (cylinderPoint_fibres a _ _).mpr ⟨n, rfl⟩⟩
  · rintro ⟨t, rfl⟩
    rw [Function.comp_apply, cylinderProjection_point, ← hprange]
    exact mem_range_self t

end Bolza.G4TorusSidesSelectedLiftGerm
