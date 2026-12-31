/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.Separation.Hausdorff

@[expose] public section
set_option autoImplicit false

namespace Bolza.G4TorusSidesSupport

open Set Topology

variable {Y : Type*} [TopologicalSpace Y] {A : Set Y}

/-- A homeomorphism that fixes the outside of a set takes the set into itself. -/
theorem maps_region (H : Y ≃ₜ Y) (hfix : ∀ z ∉ A, H z = z) : MapsTo H A A := by
  intro z hz
  by_contra hn
  have he : H z = z := H.injective (hfix (H z) hn)
  exact hn (he.symm ▸ hz)

/-- The pointwise fixed set is closed. This supplies matching values
where the two pieces of a supported homotopy meet. -/
theorem fixes_exterior_closure [T2Space Y] (H : Y ≃ₜ Y)
    (hfix : ∀ z ∉ A, H z = z) {z : Y} (hz : z ∈ closure Aᶜ) :
    H z = z :=
  (closure_minimal (fun _ hx => hfix _ hx) (isClosed_eq H.continuous continuous_id)) hz

end Bolza.G4TorusSidesSupport
