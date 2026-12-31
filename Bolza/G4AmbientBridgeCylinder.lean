/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.MetricPants.FermiStrips
import Bolza.PaperSkeleton.MetricPants.LiftedSides
public import Bolza.ThinPartFermiQuotient
import Mathlib.Topology.Covering.Basic

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.G4AmbientBridgeCylinder

open Set Topology
open Bolza.PaperSkeleton
open Model ClosedGeodesics ClosedGeodesicsAxis ClosedGeodesicsLoops
open MetricPants.FermiStrips (chart chart_add_int chart_axis)
open MetricPants.LiftedSides (projection_open)
open Bolza.ThinPartFermiQuotient (plane_projection_openQuotient plane_projection_eq_iff)
open scoped UpperHalfPlane

abbrev Cylinder := ℝ × UnitAddCircle

variable {X : Surface} {g : X.group}

/-- The full period-one cylinder, with no restriction on the radial coordinate. -/
def cylinderPoint (a : AxisData X g) (z : ℍ) : Cylinder :=
  Bolza.ThinPartFermiVolume.projection ((chart a).symm z)

theorem cylinderPoint_openQuotient (a : AxisData X g) : IsOpenQuotientMap (cylinderPoint a) :=
  plane_projection_openQuotient.comp (chart a).symm.isOpenQuotientMap

theorem cylinderPoint_fibres (a : AxisData X g) (z w : ℍ) :
    cylinderPoint a z = cylinderPoint a w ↔
      ∃ n : ℤ, w = ((g ^ n : X.group) : ℍ ≃ᵢ ℍ) z := by
  unfold cylinderPoint
  rw [plane_projection_eq_iff]
  constructor
  · rintro ⟨n, hn⟩
    let p := (chart a).symm z
    have hz : chart a p = z := (chart a).apply_symm_apply z
    have hw : w = chart a (p.1, p.2 + (n : ℝ)) :=
      ((chart a).apply_symm_apply w).symm.trans (congrArg (chart a) hn)
    exact ⟨n, hw.trans ((chart_add_int a p.1 p.2 n).trans
      (congrArg ((g ^ n : X.group) : ℍ ≃ᵢ ℍ) hz))⟩
  · rintro ⟨n, rfl⟩
    let p := (chart a).symm z
    have hp : chart a (p.1, p.2) = z := (chart a).apply_symm_apply z
    refine ⟨n, (chart a).injective ?_⟩
    rw [(chart a).apply_symm_apply, chart_add_int a p.1 p.2 n, hp]

theorem cylinderPoint_axis (a : AxisData X g) (t : ℝ) :
    cylinderPoint a (axisLift a t) = (0, (t : UnitAddCircle)) := by
  rw [← chart_axis a t]
  change Bolza.ThinPartFermiVolume.projection ((chart a).symm (chart a (0, t))) = _
  rw [(chart a).symm_apply_apply]
  rfl

/-- Project the cyclic intermediate quotient to the original surface. -/
@[no_expose] def cylinderProjection (a : AxisData X g) (u : Cylinder) : X.carrier :=
  X.projection ((cylinderPoint_openQuotient a).surjective u).choose

theorem cylinderProjection_point (a : AxisData X g) (z : ℍ) :
    cylinderProjection a (cylinderPoint a z) = X.projection z := by
  let w := ((cylinderPoint_openQuotient a).surjective (cylinderPoint a z)).choose
  have hw : cylinderPoint a w = cylinderPoint a z :=
    ((cylinderPoint_openQuotient a).surjective (cylinderPoint a z)).choose_spec
  obtain ⟨n, hn⟩ := (cylinderPoint_fibres a z w).mp hw.symm
  change X.projection w = X.projection z
  rw [hn, projection_invariant]

theorem cylinderProjection_continuous (a : AxisData X g) :
    Continuous (cylinderProjection a) := by
  apply (cylinderPoint_openQuotient a).continuous_comp_iff.mp
  rw [show cylinderProjection a ∘ cylinderPoint a = X.projection from
    funext (cylinderProjection_point a)]
  exact projection_continuous X

theorem cylinderProjection_open (a : AxisData X g) : IsOpenMap (cylinderProjection a) := by
  apply (cylinderPoint_openQuotient a).isOpenMap_iff.mpr
  rw [show cylinderProjection a ∘ cylinderPoint a = X.projection from
    funext (cylinderProjection_point a)]
  exact projection_open X

theorem cylinderProjection_locally_injective (a : AxisData X g) :
    ∀ u : Cylinder, ∃ V : Set Cylinder, IsOpen V ∧ u ∈ V ∧ InjOn (cylinderProjection a) V := by
  intro u
  obtain ⟨z, rfl⟩ := (cylinderPoint_openQuotient a).surjective u
  obtain ⟨U, hU, hinj⟩ := isLocallyInjective_iff_nhds.mp
    (projection_covering X).isLocalHomeomorph.isLocallyInjective z
  refine ⟨cylinderPoint a '' interior U,
    (cylinderPoint_openQuotient a).isOpenMap _ isOpen_interior,
    mem_image_of_mem _ (mem_interior_iff_mem_nhds.mpr hU), ?_⟩
  rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ he
  rw [cylinderProjection_point, cylinderProjection_point] at he
  exact congrArg (cylinderPoint a) (hinj (interior_subset hp) (interior_subset hq) he)

end Bolza.G4AmbientBridgeCylinder
