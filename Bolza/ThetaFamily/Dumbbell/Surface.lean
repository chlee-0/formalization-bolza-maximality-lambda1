/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThetaFamily.Dumbbell.FullAtlas
public import Bolza.ThetaFamily.OrbitSurface.SurfaceOfOrbits
public import Bolza.ThetaFamily.OrbitSurface.QuotientIdentification

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.ThetaFamily.Dumbbell.Surface

open scoped UpperHalfPlane
open PaperSkeleton.Theta (Lengths Triple)
open ThetaFamily.Dumbbell.Quotient ThetaFamily.Dumbbell.Topology ThetaFamily.Dumbbell.FullAtlas
open ThetaFamily.Developing.DevelopedCover
open ThetaFamily.OrbitSurface.SurfaceOfOrbits ThetaFamily.OrbitSurface.QuotientIdentification

def dumbbellCover (l : Lengths) (t : Triple) :
    DevelopedCover (Dumbbell l t) (dumbbellAtlas l t) :=
  Classical.choice (exists_developedCover (dumbbellAtlas l t))

/-- The compact native hyperbolic surface developed from the sewn pants. -/
def dumbbellSurface (l : Lengths) (t : Triple) : PaperSkeleton.Model.Surface :=
  let D := dumbbellCover l t
  let K := Classical.choose D.compact_orbits
  surfaceOfOrbits D.G D.localDisjoint D.positive K
    (Classical.choose_spec D.compact_orbits).1 (Classical.choose_spec D.compact_orbits).2

def dumbbellHomeomorph (l : Lengths) (t : Triple) :
    (dumbbellSurface l t).carrier ≃ₜ Dumbbell l t :=
  orbitHomeomorph (dumbbellCover l t)

theorem dumbbellHomeomorph_projection (l : Lengths) (t : Triple) (z : ℍ) :
    dumbbellHomeomorph l t ((dumbbellSurface l t).projection z) = (dumbbellCover l t).pr z :=
  orbitHomeomorph_projection (dumbbellCover l t) z

end Bolza.ThetaFamily.Dumbbell.Surface
