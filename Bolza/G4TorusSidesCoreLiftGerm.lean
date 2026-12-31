/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.G4TorusSidesForeignFixedVisit
import Bolza.G4TorusSidesCyclicTraceIsolation
import Bolza.G4TorusSidesForeignLiftEmbedding

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.G4TorusSidesCoreLiftGerm

open Set Topology PaperSkeleton.Model PaperSkeleton.Geodesics
open PaperSkeleton.ClosedGeodesics PaperSkeleton.ClosedGeodesicsAxis
open PaperSkeleton.ClosedGeodesicsLoops
open PaperSkeleton.Straightening.SimpleGeodesics (simpleGeodesic_axis_injective)
open PaperSkeleton.MetricPants.FermiStrips (chart chart_axis)
open G4AmbientBridgeCylinder G4AmbientBridgeLift G4TorusSidesCyclicTraceIsolation
open G4TorusSidesForeignFixedVisit (exists_foreign_fixed_lift)
open G4TorusSidesForeignLiftEmbedding (foreign_lift_disjoint_base)
open scoped UpperHalfPlane

/-- Exclude every other cuff lift in an open neighborhood of the
cyclic core. -/
theorem exists_core_germ {X : Surface} {g : X.group}
    (a : AxisData X g) (ξ : SimpleGeodesic X)
    (hξ : Represents X g ξ.path) (hlen : ξ.length = translationLength X g) :
    ∃ U : Set Cylinder, IsOpen U ∧ ({0} ×ˢ (univ : Set UnitAddCircle)) ⊆ U ∧
      ∀ w ∈ U, cylinderProjection a w ∈ range ξ.path ↔ w.1 = 0 := by
  let H : C(ℝ, ℍ) := ⟨axisLift a, by
    rw [show axisLift a = (fun t => chart a (0, t)) from
      funext fun t => (chart_axis a t).symm]
    exact (chart a).continuous.comp (continuous_const.prodMk continuous_id)⟩
  let T := {k : X.group | ¬ ∃ j : ℤ, k = g ^ j}
  let U := (translatedTraces a H T)ᶜ
  let S : Set Cylinder := {0} ×ˢ (univ : Set UnitAddCircle)
  have hS : S ⊆ range (cylinderPoint a ∘ H) := by
    rintro ⟨r, θ⟩ ⟨hr, _⟩
    have hr₀ : r = 0 := hr
    subst r
    obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective θ
    exact ⟨t, cylinderPoint_axis a t⟩
  have hperiod : InjOn (X.projection ∘ H) (Ico (0 : ℝ) 1) :=
    simpleGeodesic_axis_injective ξ a hξ hlen
  refine ⟨U, (isClosed_translatedTraces a H (axisLift_add_one a) T).isOpen_compl, ?_, ?_⟩
  · rintro _ hw ⟨k, hk, t, rfl⟩
    exact disjoint_left.mp
      (foreign_lift_disjoint_base a H (axisLift_add_one a) hperiod hk)
      (mem_range_self t) (hS hw)
  · intro w hw
    constructor
    · intro hwξ
      by_contra h
      have hwS : w ∉ S := fun hs => h hs.1
      obtain ⟨k, t, hk, ht⟩ := exists_foreign_fixed_lift a ξ hξ hlen hwS hwξ
      exact hw ⟨k, hk, t, ht⟩
    · intro h
      exact (projected_core ξ a hξ hlen).subset ⟨w, ⟨h, mem_univ _⟩, rfl⟩

end Bolza.G4TorusSidesCoreLiftGerm
