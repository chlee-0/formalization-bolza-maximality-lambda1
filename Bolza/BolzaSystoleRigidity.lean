/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.BolzaQuaternionOrder
import Mathlib.Tactic.Group

/-! # The systole bound from rigidity

* `R_B` (a `def`, never an axiom): every witness deck group lies in a conjugate of
  `nativeGroup lambdaB` by an isometry of `ℍ`,
  `∀ G : Geometry, ∃ h : ℍ ≃ᵢ ℍ, ∀ g ∈ G.group, h⁻¹ * g * h ∈ nativeGroup lambdaB`.
  This is the inclusion form; it is weaker than equality of the groups. The conjugating
  isometry may reverse orientation.
* `S_B_of_R_B (hR : R_B) : S_B`. For `g ∈ G.group`, `g ≠ 1`, the element
  `g' = h⁻¹ g h ∈ nativeGroup lambdaB` is not `1`, and
  `dist (h⁻¹ z) (g' (h⁻¹ z)) = dist z (g z)` because `h⁻¹` is an isometry. The accepted
  `BolzaQuaternionOrder.bolza_displacement` gives `systole ≤ dist z (g z)`. No
  `LocalDisjoint` is needed: the order-4 case `x0 = 0` is already excluded inside `Λ_B` by
  the congruence `x0 ≡ 1 (mod √2)`.
* `c1_systole_lower_of_R_B`: `WPNativeBolzaEvaluation.c1_systole_lower` with `S_B_of_R_B`.

`S_B` stays the consumer premise everywhere; no consumer changes here.

Vacuity. `R_B` and `S_B` quantify over all `Geometry` witnesses. If no witness exists, both
are vacuously true. A witness is supplied by (R2), the explicit uniformization of the Bolza
curve `y² = x⁵ - x` by `Λ_B`, which stays a named input. The uniqueness part (R1), that any
two witnesses are conjugate by an isometry of `ℍ`, is a later census.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.BolzaSystoleRigidity

open scoped UpperHalfPlane
open ThinPartUniformizingAction (nativeGroup)
open WPNativeBolzaEvaluation (systole)

/-- The rigidity input in inclusion form: every witness deck group lies in a conjugate of
`nativeGroup lambdaB` by an isometry of `ℍ`. A named `Prop`, not an axiom. -/
def R_B : Prop :=
  ∀ G : WPNativeBolzaEvaluation.Geometry, ∃ h : ℍ ≃ᵢ ℍ,
    ∀ g ∈ G.group, h⁻¹ * g * h ∈ nativeGroup BolzaQuaternionOrder.lambdaB

/-- The systole bound `S_B` from the rigidity input `R_B`. -/
theorem S_B_of_R_B (hR : R_B) : WPNativeBolzaEvaluation.S_B := by
  intro G g hg z
  obtain ⟨h, hh⟩ := hR G
  have hmem : h⁻¹ * (g : ℍ ≃ᵢ ℍ) * h ∈ nativeGroup BolzaQuaternionOrder.lambdaB :=
    hh (g : ℍ ≃ᵢ ℍ) g.2
  let g' : nativeGroup BolzaQuaternionOrder.lambdaB := ⟨h⁻¹ * (g : ℍ ≃ᵢ ℍ) * h, hmem⟩
  have hg' : g' ≠ 1 := by
    intro h1
    have h2 : h⁻¹ * (g : ℍ ≃ᵢ ℍ) * h = 1 := by
      have h1' := Subtype.ext_iff.mp h1
      exact h1'
    have h3 : (g : ℍ ≃ᵢ ℍ) = 1 := by
      calc (g : ℍ ≃ᵢ ℍ) = h * (h⁻¹ * (g : ℍ ≃ᵢ ℍ) * h) * h⁻¹ := by group
        _ = 1 := by rw [h2]; group
    exact hg (Subtype.ext h3)
  have hd := BolzaQuaternionOrder.bolza_displacement g' hg' (h⁻¹ z)
  have happ : (g' : ℍ ≃ᵢ ℍ) (h⁻¹ z) = h⁻¹ ((g : ℍ ≃ᵢ ℍ) z) := by
    change (h⁻¹ * (g : ℍ ≃ᵢ ℍ) * h) (h⁻¹ z) = h⁻¹ ((g : ℍ ≃ᵢ ℍ) z)
    rw [IsometryEquiv.mul_apply, IsometryEquiv.mul_apply, IsometryEquiv.apply_inv_self]
  calc systole ≤ dist (h⁻¹ z) ((g' : ℍ ≃ᵢ ℍ) (h⁻¹ z)) := hd
    _ = dist (h⁻¹ z) (h⁻¹ ((g : ℍ ≃ᵢ ℍ) z)) := by rw [happ]
    _ = dist z ((g : ℍ ≃ᵢ ℍ) z) := IsometryEquiv.dist_eq h⁻¹ z _

/-- The `C¹` systole lower bound of every witness from `R_B`. -/
theorem c1_systole_lower_of_R_B (hR : R_B) (G : WPNativeBolzaEvaluation.Geometry) :
    ENNReal.ofReal systole ≤
      ThinPartClosedLoops.c1Systole G.group G.disjoint G.analytic :=
  WPNativeBolzaEvaluation.c1_systole_lower (S_B_of_R_B hR) G

end Bolza.BolzaSystoleRigidity

#print axioms Bolza.BolzaSystoleRigidity.R_B
#print axioms Bolza.BolzaSystoleRigidity.S_B_of_R_B
#print axioms Bolza.BolzaSystoleRigidity.c1_systole_lower_of_R_B
