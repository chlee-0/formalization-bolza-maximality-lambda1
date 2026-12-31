/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.G4AmbientBridgeCylinder
import all Bolza.G4AmbientBridgeOrbit
import Bolza.G4TorusSidesCompactDeckHits
import Bolza.PaperSkeleton.Straightening.CrosscutLift

@[expose] public section
set_option autoImplicit false

namespace Bolza.G4TorusSidesCyclicDeckHits

open Set PaperSkeleton.Model PaperSkeleton.ClosedGeodesics
open G4AmbientBridgeCylinder
open G4AmbientBridgeOrbit (compact_representatives)
open PaperSkeleton.Straightening.CrosscutLift (lift_add_int)
open scoped UpperHalfPlane

/-- Reduce both the destination cylinder point and the source trace
parameter to compact sets. A single finite family of deck motions
then accounts for all visits to the compact cylinder region. -/
theorem exists_finite_period_transporters {X : Surface} {g : X.group}
    (a : AxisData X g) (G : C(ℝ, ℍ))
    (hG : ∀ t : ℝ, G (t + 1) = (g : ℍ ≃ᵢ ℍ) (G t))
    {K : Set Cylinder} (hK : IsCompact K) :
    ∃ B : Set X.group, B.Finite ∧
      ∀ (k : X.group) (n : ℤ) (u : ℝ), u ∈ Icc (0 : ℝ) 1 →
        cylinderPoint a ((k : ℍ ≃ᵢ ℍ) (G (u + n))) ∈ K →
        ∃ m : ℤ, g ^ m * k * g ^ n ∈ B := by
  obtain ⟨D, hD, hcover⟩ := compact_representatives a hK
  let C := G '' Icc (0 : ℝ) 1
  refine ⟨{d : X.group | ∃ z ∈ C, (d : ℍ ≃ᵢ ℍ) z ∈ D},
    G4TorusSidesCompactDeckHits.finite_deck_hits X (isCompact_Icc.image G.continuous) hD, ?_⟩
  intro k n u hu hk
  obtain ⟨m, hm⟩ := hcover _ hk
  refine ⟨m, G u, mem_image_of_mem G hu, ?_⟩
  rw [lift_add_int G hG u n] at hm
  rw [mul_assoc]
  exact hm

end Bolza.G4TorusSidesCyclicDeckHits
