/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.OctagonTriangleInteriors
import Bolza.VectorTrial
import Bolza.KYBall.OctagonMarkedMirrorFaces
import Bolza.SpectralTrace.BolzaTriangleGeometryInvariantDegree

/-! Orbit separation excludes the three marked mirrors in the interior.
The result uses the literal branch fibers, including ramified points. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Bolza.KYBall.OctagonMarkedInterior

open Set Topology GluedCurve
open scoped UpperHalfPlane
open R2EOctagonBelyiSide.Action (pOct octagonGroup r rotation)
open R2EOctagonBelyiSide.Points (center midpoint)
open R2EOctagonBelyiSide.NormalizedMap (Normalization octagonQuotient)
open R2EOctagonBelyiSide.SectorReflection (mirror)
open R2FMetricTransport.Base (BiholomorphicComparison)
open SpectralTrace.BolzaTriangleGeometryOrbifold
  (orbitProjection orbitProjection_eq_iff curveOrbifoldProjection curveOrbifoldProjection_apply
    curveOrbifoldProjection_fiber)
open SpectralTrace.BolzaTriangleGeometryNormalizer (orientedGroup)
open SpectralTrace.BolzaTriangleGeometryQuotient (centralTurn)
open SpectralTrace.BolzaTriangleGeometryDeckAction (centralTurn_acts_as_hyperelliptic)
open SpectralTrace.BolzaTriangleGeometryInvariantDegree (branch_eq_iff_orbit)
open SpectralTrace.BolzaTriangleGeometryBase (edgeMotion)
open WPNativeBolzaEvaluation (Geometry)
open OctagonMarkedDeveloping (comparisonIsometry projection_comparisonIsometry)
open OctagonTriangleInteriors (reflectedRegion orbit_separates_mirror orbit_injOn_reflectedRegion)

local notation "coord" => SphereGeneratorAction.coordinates
local notation "branch" => BranchProjection.branch

variable (G : Geometry) {N : Normalization} (F : BiholomorphicComparison (octagonQuotient N))

/-- The target point always uses the same chosen metric and cover. -/
def point (z : ℍ) : Space := G.projection (comparisonIsometry G F z)

private theorem point_eq (z : ℍ) : point G F z = F.homeomorph (pOct z) :=
  projection_comparisonIsometry G F z

theorem point_continuous : Continuous (point G F) := by
  have h : point G F = F.homeomorph ∘ pOct := funext (point_eq G F)
  rw [h]
  exact F.homeomorph.continuous.comp
    (ThinPartEmbeddedCollar.ambientProjection_continuous octagonGroup)

private theorem branch_eq_of_coordinates {p q : Space} (h : coord p = coord q) :
    branch p = branch q := by
  apply SphereMarking.lineHomeomorph.injective
  change SphereMarking.surface p = SphereMarking.surface q
  apply Subtype.ext
  ext i
  fin_cases i
  · exact congrFun h 1
  · exact congrFun h 2
  · exact congrFun h 0

/-- Equality of marked sphere coordinates places the two developing
points in the same oriented triangle orbit, at every fiber. -/
theorem orbit_eq_of_coordinates {z w : ℍ}
    (h : coord (point G F z) = coord (point G F w)) :
    orbitProjection z = orbitProjection w := by
  have hp (v : ℍ) : point G F v = (R2FMetricTransport.geometry F).projection v :=
    point_eq G F v
  rw [← curveOrbifoldProjection_apply F z, ← curveOrbifoldProjection_apply F w, ← hp z, ← hp w,
    curveOrbifoldProjection_fiber]
  rcases (branch_eq_iff_orbit _ _).mp (branch_eq_of_coordinates h) with he | he
  · exact ⟨1, by simpa using he.symm⟩
  · exact ⟨centralTurn, (centralTurn_acts_as_hyperelliptic F _).trans he.symm⟩

theorem coordinates_injOn_reflected : InjOn (coord ∘ point G F) reflectedRegion :=
  fun _ hz _ hw he => orbit_injOn_reflectedRegion hz hw (orbit_eq_of_coordinates G F he)

private theorem orbit_edge (z : ℍ) : orbitProjection z = orbitProjection (edgeMotion z) :=
  (orbitProjection_eq_iff _ _).mpr
    ⟨⟨edgeMotion, Subgroup.subset_closure (by simp)⟩, rfl⟩

private theorem orbit_rotate (z : ℍ) : orbitProjection z = orbitProjection ((r : ℍ ≃ᵢ ℍ) z) :=
  (orbitProjection_eq_iff _ _).mpr
    ⟨⟨rotation, Subgroup.subset_closure (by simp)⟩, rfl⟩

private theorem coordinates_rotate (z : ℍ) :
    let v := coord (point G F z)
    coord (point G F ((r : ℍ ≃ᵢ ℍ) z)) = ![v 0, -v 2, v 1] := by
  dsimp only
  simp only [point_eq, OctagonQuarterMarking.rotation_projects]
  exact GlobalQuarter.coordinate_law _

/-- No point of the reflected chamber interior can project to any of
its three marked faces. -/
theorem interior_off_walls
    (hc : branch (F.homeomorph (pOct center)) = ((0 : ℂ) : OnePoint ℂ))
    (hm : branch (F.homeomorph (pOct midpoint)) = ((1 : ℂ) : OnePoint ℂ))
    {z : ℍ} (hz : z ∈ reflectedRegion) :
    let v := coord (point G F z)
    v 2 ≠ 0 ∧ v 1 ≠ v 2 ∧ v 0 ≠ v 1 := by
  let v := coord (point G F z)
  have haxis : coord (point G F (mirror z)) = ![v 0, v 1, -v 2] :=
    OctagonMarkedMirrorFaces.coordinates_axis G F hm z
  have hsep := orbit_separates_mirror hz
  change v 2 ≠ 0 ∧ v 1 ≠ v 2 ∧ v 0 ≠ v 1
  constructor
  · intro hy
    have he : v = coord (point G F (mirror z)) := by
      rw [haxis]
      funext i
      fin_cases i <;> simp [hy]
    exact hsep (orbit_eq_of_coordinates G F he)
  constructor
  · intro hxy
    have hrot := coordinates_rotate G F (mirror z)
    change coord (point G F ((r : ℍ ≃ᵢ ℍ) (mirror z))) =
      ![(coord (point G F (mirror z))) 0, -(coord (point G F (mirror z))) 2,
        (coord (point G F (mirror z))) 1] at hrot
    rw [haxis] at hrot
    have he : v = coord (point G F ((r : ℍ ≃ᵢ ℍ) (mirror z))) := by
      rw [hrot]
      funext i
      fin_cases i <;> simp [hxy]
    exact hsep ((orbit_eq_of_coordinates G F he).trans (orbit_rotate (mirror z)).symm)
  · intro hzx
    have hcirc : coord (point G F (edgeMotion (mirror z))) = ![v 1, v 0, v 2] :=
      OctagonMarkedHalfTurn.coordinates_circular_mirror G F hc hm haxis
    have he : v = coord (point G F (edgeMotion (mirror z))) := by
      rw [hcirc]
      funext i
      fin_cases i <;> simp [hzx]
    exact hsep ((orbit_eq_of_coordinates G F he).trans (orbit_edge (mirror z)).symm)

end Bolza.KYBall.OctagonMarkedInterior

#print axioms Bolza.KYBall.OctagonMarkedInterior.orbit_eq_of_coordinates
#print axioms Bolza.KYBall.OctagonMarkedInterior.coordinates_injOn_reflected
#print axioms Bolza.KYBall.OctagonMarkedInterior.interior_off_walls
