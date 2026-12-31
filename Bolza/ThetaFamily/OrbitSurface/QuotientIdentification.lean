/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThetaFamily.Developing.DevelopedCover
public import Mathlib.Topology.Homeomorph.Quotient

@[expose] public section
noncomputable section

namespace Bolza.ThetaFamily.OrbitSurface.QuotientIdentification

open scoped UpperHalfPlane
open Topology
open ThetaFamily.MobiusAtlas
open ThetaFamily.Developing.DevelopedCover
open ThinPartEmbeddedCollar

universe u v
variable {X : Type u} [TopologicalSpace X] {A : MobiusAtlas.{u, v} X}

/-- The fiber relation of the development identifies the literal orbit
quotient homeomorphically with the atlas space. -/
def orbitHomeomorph (D : DevelopedCover X A) : Ambient D.G ≃ₜ X :=
  (Homeomorph.Quotient.congrRight (r := ambientOrbit D.G) (r' := Setoid.ker D.pr)
    (fun z w => (D.fiber_eq z w).symm)).trans
    (IsQuotientMap.homeomorph (f := ⟨D.pr, D.covering.continuous⟩)
      (D.covering.isQuotientMap D.surjective))

theorem orbitHomeomorph_projection (D : DevelopedCover X A) (z : ℍ) :
    orbitHomeomorph D (ambientProjection D.G z) = D.pr z := rfl

end Bolza.ThetaFamily.OrbitSurface.QuotientIdentification
