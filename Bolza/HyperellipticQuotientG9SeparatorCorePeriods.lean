/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.HyperellipticQuotientG9SeparatorBasedCirclePeriods
public import Bolza.HyperellipticQuotientG9SeparatorCenteredCylinder

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.HyperellipticQuotientG9SeparatorCorePeriods

open Set Topology Bolza.PaperSkeleton.Model Bolza.PaperSkeleton.Geodesics
open Bolza.PaperSkeleton.BersDraft.CutTopologyCuffCylinder (center)
open HyperellipticQuotientG9SeparatorBasedCirclePeriods
open HyperellipticQuotientG9SeparatorCenteredCylinder
open scoped UpperHalfPlane

variable {X : Surface} {c : SimpleGeodesic X} {z : ℍ}

/-- The core coordinate of the actual collar parametrizes the geodesic trace. -/
@[no_expose] def coreCircle (C : CenteredCylinder c z) :
    UnitAddCircle ≃ₜ range c.path := by
  let f : UnitAddCircle → X.carrier := fun θ => C.map (center, θ)
  have hc : Continuous f := C.embedded.continuous.comp (continuous_const.prodMk continuous_id)
  have hi : Function.Injective f := fun _ _ h => congrArg Prod.snd (C.embedded.injective h)
  letI positivePeriod : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  exact (hc.isClosedEmbedding hi).isEmbedding.toHomeomorph.trans (Homeomorph.setCongr C.core)

/-- On a marked collar core, matching two embedded based periods
reduces to choosing their orientation. -/
theorem core_periods (C : CenteredCylinder c z) {x : X.carrier} (p q : Path x x)
    (hp : range p ⊆ range c.path) (hq : range q ⊆ range c.path)
    (hpi : InjOn p {t | (t : ℝ) < 1}) (hqi : InjOn q {t | (t : ℝ) < 1}) :
    p.Homotopic q ∨ p.Homotopic q.symm :=
  embedded_circle_periods (coreCircle C) p q hp hq hpi hqi

end Bolza.HyperellipticQuotientG9SeparatorCorePeriods
