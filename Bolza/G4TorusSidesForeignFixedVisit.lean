/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.G4AmbientBridgeLift
import Bolza.PaperSkeleton.Straightening.Simplicity

@[expose] public section
set_option autoImplicit false

namespace Bolza.G4TorusSidesForeignFixedVisit

open Set PaperSkeleton.Model PaperSkeleton.Geodesics PaperSkeleton.ClosedGeodesics
open PaperSkeleton.ClosedGeodesicsAxis PaperSkeleton.ClosedGeodesicsLoops
open PaperSkeleton.Straightening.Simplicity (projection_eq_iff_deck)
open G4AmbientBridgeCylinder G4AmbientBridgeLift
open scoped UpperHalfPlane

/-- A lift of a cuff point away from the core lies on a foreign lift
of the cuff in the cyclic cylinder. -/
theorem exists_foreign_fixed_lift {X : Surface} {g : X.group}
    (a : AxisData X g) (ξ : SimpleGeodesic X)
    (hξ : Represents X g ξ.path) (hlen : ξ.length = translationLength X g)
    {w : Cylinder} (hw : w ∉ ({0} ×ˢ (univ : Set UnitAddCircle)))
    (hwξ : cylinderProjection a w ∈ range ξ.path) :
    ∃ (k : X.group) (u : ℝ), (¬ ∃ n : ℤ, k = g ^ n) ∧
      cylinderPoint a ((k : ℍ ≃ᵢ ℍ) (axisLift a u)) = w := by
  obtain ⟨⟨r, θ⟩, hr, he⟩ := (projected_core ξ a hξ hlen).symm.subset hwξ
  have hr₀ : r = 0 := hr.1
  subst r
  obtain ⟨u, hu⟩ := QuotientAddGroup.mk_surjective θ
  have hc : cylinderPoint a (axisLift a u) = (0, θ) := by
    rw [cylinderPoint_axis, hu]
  obtain ⟨y, hy⟩ := (cylinderPoint_openQuotient a).surjective w
  have hproj : X.projection (axisLift a u) = X.projection y := by
    rw [← cylinderProjection_point a (axisLift a u), ← cylinderProjection_point a y, hc, hy]
    exact he
  obtain ⟨k, hk⟩ := (projection_eq_iff_deck X _ _).mp hproj
  refine ⟨k, u, ?_, (congrArg (cylinderPoint a) hk).trans hy⟩
  rintro ⟨n, rfl⟩
  have hwy : cylinderPoint a (axisLift a u) = w :=
    ((cylinderPoint_fibres a _ _).mpr ⟨n, hk.symm⟩).trans hy
  apply hw
  rw [← hwy, hc]
  exact hr

end Bolza.G4TorusSidesForeignFixedVisit
