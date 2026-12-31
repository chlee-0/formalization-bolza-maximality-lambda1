/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.FormPullback

@[expose] public section
noncomputable section

namespace Bolza.NativeMemberRowsH1DensityTransport

open MeasureTheory FormPullback
open scoped ComplexConjugate

variable {X : Type*} [MeasurableSpace X] {vol : Measure X}

/-- The `variation` integrand under one change of frame. -/
theorem variation_density (g : Change vol) {mu mu' a a' b b' : X → ℂ}
    (hmu : mu' =ᵐ[vol] g.beltrami mu) (ha : a' =ᵐ[vol] g.covector a)
    (hb : b' =ᵐ[vol] g.covector b) :
    (fun x => -8 * (mu' x * a' x * b' x).re) =ᵐ[vol]
      fun x => -8 * (mu (g.map x) * a (g.map x) * b (g.map x)).re := by
  filter_upwards [g.unit, hmu, ha, hb] with x hx h1 h2 h3
  rw [h1, h2, h3]
  congr 1
  dsimp only [Change.beltrami, Change.covector]
  rw [phase_variation _ _ _ _ hx]
  cases g.anti <;> simp [twist, ← map_mul]

end Bolza.NativeMemberRowsH1DensityTransport

#print axioms Bolza.NativeMemberRowsH1DensityTransport.variation_density
