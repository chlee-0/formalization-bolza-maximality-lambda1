/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.G4TorusSidesCompactDeckHits
public import Mathlib.Data.Set.Card
import Bolza.PaperSkeleton.Straightening.Simplicity

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.G4TorusSidesCompactContactFibres

open Set PaperSkeleton.Model
open PaperSkeleton.Straightening.Simplicity (projection_eq_iff_deck)
open G4TorusSidesCompactDeckHits (finite_deck_hits)
open scoped UpperHalfPlane

/-- A fibre of the surface projection meets a compact lifted region
in a finite set. -/
theorem finite_compact_fibre (X : Surface) {A : Set ℍ} (hA : IsCompact A)
    (x : X.carrier) : (A ∩ X.projection ⁻¹' {x}).Finite := by
  by_cases hn : (A ∩ X.projection ⁻¹' {x}).Nonempty
  · obtain ⟨z, _, hz⟩ := hn
    let D := {k : X.group | ∃ w ∈ ({z} : Set ℍ), (k : ℍ ≃ᵢ ℍ) w ∈ A}
    have hD : D.Finite := finite_deck_hits X isCompact_singleton hA
    let actionAt (k : X.group) : ℍ := (k : ℍ ≃ᵢ ℍ) z
    have hImage : (actionAt '' D).Finite := hD.image actionAt
    refine hImage.subset ?_
    rintro y ⟨hyA, hy⟩
    have hz' : X.projection z = x := hz
    have hy' : X.projection y = x := hy
    obtain ⟨k, hk⟩ := (projection_eq_iff_deck X z y).mp (hz'.trans hy'.symm)
    exact ⟨k, ⟨z, mem_singleton z, hk.symm ▸ hyA⟩, hk⟩
  · have he := Set.not_nonempty_iff_eq_empty.mp hn
    rw [he]
    exact finite_empty

/-- Finite native contact sets have finite full preimages in a compact
lifted region, even when projection on that region is many-to-one. -/
theorem finite_compact_preimage (X : Surface) {A : Set ℍ} (hA : IsCompact A)
    {K : Set X.carrier} (hK : K.Finite) : (A ∩ X.projection ⁻¹' K).Finite := by
  apply (hK.biUnion (fun x _ => finite_compact_fibre X hA x)).subset
  rintro y ⟨hyA, hy⟩
  exact mem_iUnion₂.mpr ⟨X.projection y, hy, hyA, mem_singleton _⟩

end Bolza.G4TorusSidesCompactContactFibres
