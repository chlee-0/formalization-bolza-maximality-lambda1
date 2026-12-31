/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.Straightening.SimpleGeodesics

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.Straightening.Disjointness

open Set Model ClosedGeodesics Geodesics Carriers AxisTranslations Simplicity SimpleGeodesics
open scoped UpperHalfPlane

variable {X : Surface} {g h : X.group}

/-- The two obstructions are a coincident translate and a crossing translate. -/
theorem projected_carriers_disjoint_iff (hg : g ≠ 1) (hh : h ≠ 1) :
    Disjoint (X.projection '' carrier g) (X.projection '' carrier h) ↔
      (∀ k : X.group, (k : ℍ ≃ᵢ ℍ) '' carrier h ≠ carrier g) ∧
      (∀ k : X.group, ¬ Crosses g (k * h * k⁻¹)) := by
  constructor
  · intro hd
    have hempty (k : X.group) : ¬ (carrier g ∩ ((k : ℍ ≃ᵢ ℍ) '' carrier h)).Nonempty := by
      rintro ⟨z, hz, w, hw, rfl⟩
      have he := (projection_eq_iff_deck X w ((k : ℍ ≃ᵢ ℍ) w)).mpr ⟨k, rfl⟩
      exact Set.disjoint_left.mp hd ⟨_, hz, rfl⟩ ⟨w, hw, he⟩
    refine ⟨fun k hk => hempty k ?_, fun k hc => hempty k ?_⟩
    · rw [hk, inter_self]
      obtain ⟨a⟩ := axisData_nonempty X g hg
      rw [← axisCarrier_eq_carrier a]
      exact ⟨_, mem_range_self 0⟩
    · rw [← carrier_conj]
      exact hc.2.2.2
  · rintro ⟨hne, hcross⟩
    apply Set.disjoint_left.mpr
    rintro _ ⟨z, hz, rfl⟩ ⟨w, hw, he⟩
    obtain ⟨k, hk⟩ := (projection_eq_iff_deck X w z).mp he
    apply hcross k
    refine ⟨hg, ?_, ?_, z, hz, ?_⟩
    · intro h1
      apply hh
      calc
        h = k⁻¹ * (k * h * k⁻¹) * k := by group
        _ = 1 := by rw [h1]; simp
    · rw [carrier_conj]
      exact (hne k).symm
    · rw [carrier_conj]
      exact ⟨w, hw, hk⟩

theorem simpleGeodesics_disjoint_iff (c d : SimpleGeodesic X)
    (hg : g ≠ 1) (hh : h ≠ 1) (hc : Represents X g c.path) (hd : Represents X h d.path)
    (hlc : c.length = translationLength X g) (hld : d.length = translationLength X h) :
    Disjoint (range c.periodicExtension) (range d.periodicExtension) ↔
      (∀ k : X.group, (k : ℍ ≃ᵢ ℍ) '' carrier h ≠ carrier g) ∧
      (∀ k : X.group, ¬ Crosses g (k * h * k⁻¹)) := by
  obtain ⟨a⟩ := axisData_nonempty X g hg
  obtain ⟨b⟩ := axisData_nonempty X h hh
  rw [simpleGeodesic_range_eq_projected_carrier c a hc hlc,
    simpleGeodesic_range_eq_projected_carrier d b hd hld]
  exact projected_carriers_disjoint_iff hg hh

theorem exists_disjoint_simpleGeodesics (X : Surface) (g h : X.group)
    (hg : Primitive g) (hh : Primitive h)
    (hselfg : ∀ k : X.group, ¬ Crosses g (k * g * k⁻¹))
    (hselfh : ∀ k : X.group, ¬ Crosses h (k * h * k⁻¹))
    (hne : ∀ k : X.group, (k : ℍ ≃ᵢ ℍ) '' carrier h ≠ carrier g)
    (hcross : ∀ k : X.group, ¬ Crosses g (k * h * k⁻¹)) :
    ∃ c d : SimpleGeodesic X, Represents X g c.path ∧ Represents X h d.path ∧
      c.length = translationLength X g ∧ d.length = translationLength X h ∧
      Disjoint (range c.periodicExtension) (range d.periodicExtension) := by
  obtain ⟨c, hc, hlc⟩ := exists_simpleGeodesic_of_primitive_non_crossing X g hg hselfg
  obtain ⟨d, hd, hld⟩ := exists_simpleGeodesic_of_primitive_non_crossing X h hh hselfh
  exact ⟨c, d, hc, hd, hlc, hld,
    (simpleGeodesics_disjoint_iff c d hg.1 hh.1 hc hd hlc hld).mpr ⟨hne, hcross⟩⟩

end Bolza.PaperSkeleton.Straightening.Disjointness
