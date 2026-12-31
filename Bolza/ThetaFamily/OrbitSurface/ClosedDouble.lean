/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThetaFamily.OrbitSurface.ConcreteAtlas
public import Bolza.ThetaFamily.OrbitSurface.SurfaceOfOrbits
public import Bolza.ThetaFamily.OrbitSurface.QuotientIdentification

@[expose] public section
noncomputable section

namespace Bolza.ThetaFamily.OrbitSurface.ClosedDouble

open scoped UpperHalfPlane
open Set Topology
open HyperbolicPolygons.Hexagon
open PaperSkeleton.Model
open PaperSkeleton.Theta (Lengths Triple)
open ThetaFamily.Double
open ThetaFamily.OrbitSurface.ConcreteAtlas
open ThetaFamily.OrbitSurface.SurfaceOfOrbits
open ThetaFamily.OrbitSurface.QuotientIdentification
open ThinPartEmbeddedCollar

/-- The closed hyperbolic surface obtained from the actual sewn double. -/
def closedDoubleSurface (l : Lengths) (t : Triple) : Surface :=
  let D := pieceCover (thetaHexagon l) t
  let K := Classical.choose D.compact_orbits
  surfaceOfOrbits D.G D.localDisjoint D.positive K
    (Classical.choose_spec D.compact_orbits).1 (Classical.choose_spec D.compact_orbits).2

theorem closedDoubleSurface_projection (l : Lengths) (t : Triple) :
    (closedDoubleSurface l t).projection =
      ambientProjection (pieceCover (thetaHexagon l) t).G := rfl

/-- Compare the orbit carrier of the packed surface with the sewn double. -/
def closedDoubleHomeomorph (l : Lengths) (t : Triple) :
    (closedDoubleSurface l t).carrier ≃ₜ Double (thetaHexagon l) t :=
  orbitHomeomorph (pieceCover (thetaHexagon l) t)

theorem closedDoubleHomeomorph_projection (l : Lengths) (t : Triple) (z : ℍ) :
    closedDoubleHomeomorph l t ((closedDoubleSurface l t).projection z) =
      (pieceCover (thetaHexagon l) t).pr z :=
  orbitHomeomorph_projection (pieceCover (thetaHexagon l) t) z

end Bolza.ThetaFamily.OrbitSurface.ClosedDouble
