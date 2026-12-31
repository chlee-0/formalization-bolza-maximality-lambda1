/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.Straightening.Stabilizer
import all Bolza.PeakTraceLemmasSeparatorOrbit
import Mathlib.Tactic.Group

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.G4AmbientBridgePower

open Bolza.PaperSkeleton.Model Bolza.PaperSkeleton.ClosedGeodesics
open Bolza.PaperSkeleton.ClosedGeodesicsAxis
open Bolza.PaperSkeleton.Straightening.Carriers
open Bolza.PaperSkeleton.Straightening.AxisTranslations
open Bolza.PaperSkeleton.Straightening.Stabilizer
open Bolza.PeakTraceLemmasSeparatorOrbit (powers_injective carrier_eq_of_commuting_primitive)
open scoped UpperHalfPlane

variable {X : Surface} {g : X.group}

private theorem conjugate_primitive {k : X.group} (hg : Primitive g) :
    Primitive (k * g * k⁻¹) := by
  refine ⟨?_, ?_⟩
  · intro h
    apply hg.1
    calc
      g = k⁻¹ * (k * g * k⁻¹) * k := by group
      _ = 1 := by rw [h]; group
  · intro d hd
    have he : carrier (d * (k * g * k⁻¹) * d⁻¹) = carrier (k * g * k⁻¹) :=
      (carrier_conj d (k * g * k⁻¹)).trans hd
    have hmove : k⁻¹ * (d * (k * g * k⁻¹) * d⁻¹) * (k⁻¹)⁻¹ =
        (k⁻¹ * d * k) * g * (k⁻¹ * d * k)⁻¹ := by group
    have hback : k⁻¹ * (k * g * k⁻¹) * (k⁻¹)⁻¹ = g := by group
    have hc : carrier ((k⁻¹ * d * k) * g * (k⁻¹ * d * k)⁻¹) = carrier g := by
      rw [← hmove, carrier_conj, he, ← carrier_conj, hback]
    have hs := (carrier_conj (k⁻¹ * d * k) g).symm.trans hc
    obtain ⟨n, hn⟩ := hg.2 _ hs
    refine ⟨n, ?_⟩
    calc
      d = k * (k⁻¹ * d * k) * k⁻¹ := by group
      _ = k * g ^ n * k⁻¹ := by rw [hn]
      _ = (k * g * k⁻¹) ^ n := by
        change (MulAut.conj k) (g ^ n) = (MulAut.conj k g) ^ n
        exact map_zpow (MulAut.conj k) g n

/-- A motion conjugating nonzero powers of a primitive axis generator
into its cyclic group belongs to that same cyclic group. -/
theorem cyclic_of_power_relation (a : AxisData X g) (hg : Primitive g)
    {k : X.group} {m n : ℤ} (hn : n ≠ 0) (h : k * g ^ n * k⁻¹ = g ^ m) :
    ∃ j : ℤ, k = g ^ j := by
  let d := k * g * k⁻¹
  have hd : Primitive d := conjugate_primitive hg
  have hpow : d ^ n = g ^ m := (map_zpow (MulAut.conj k) g n).symm.trans h
  have hne : d ^ n ≠ 1 := by
    intro he
    apply hn
    apply powers_injective a
    apply (MulAut.conj k).injective
    calc
      (MulAut.conj k) (g ^ n) = d ^ n := map_zpow (MulAut.conj k) g n
      _ = 1 := he
      _ = (MulAut.conj k) (g ^ (0 : ℤ)) := by rw [zpow_zero, map_one]
  obtain ⟨b⟩ := axisData_nonempty X (d ^ n) hne
  obtain ⟨r, _, _, hr⟩ := stabilizer_cyclic b
  have hg' : Commute g (d ^ n) := by
    rw [hpow]
    exact (Commute.refl g).zpow_right m
  obtain ⟨s, hs⟩ := (hr g).mp (stabilizes_of_commutes hg')
  obtain ⟨t, ht⟩ := (hr d).mp (stabilizes_of_commutes ((Commute.refl d).zpow_right n))
  have hc : Commute g d := by
    rw [hs, ht]
    exact ((Commute.refl r).zpow_left s).zpow_right t
  exact hg.2 k ((carrier_conj k g).symm.trans (carrier_eq_of_commuting_primitive a hg hd hc))

end Bolza.G4AmbientBridgePower
