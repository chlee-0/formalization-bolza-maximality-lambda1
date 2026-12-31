/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.Straightening.Stabilizer
import Bolza.PaperSkeleton.BersDraft.FiniteTraces.Orientation
import Mathlib.Tactic.Group

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PeakTraceLemmasSeparatorOrbit

open Set PaperSkeleton.Model PaperSkeleton.ClosedGeodesics
open PaperSkeleton.ClosedGeodesicsAxis
open PaperSkeleton.Straightening.Carriers PaperSkeleton.Straightening.AxisTranslations
open PaperSkeleton.Straightening.Stabilizer
open PaperSkeleton.BersDraft.FiniteTraces.Orientation
open scoped UpperHalfPlane

variable {X : Surface} {g d : X.group}

private theorem powers_injective (A : AxisData X g) :
    Function.Injective (fun n : ℤ => g ^ n) := by
  intro n m h
  have he := congrArg (fun k : X.group => (k : ℍ ≃ᵢ ℍ) (axisLift A 0)) h
  rw [← axisLift_add_int A 0 n, ← axisLift_add_int A 0 m] at he
  have hcast := axisLift_injective A he
  simp only [zero_add] at hcast
  exact_mod_cast hcast

private theorem commute_of_commuting_power (A : AxisData X g) {n : ℤ} (hn : n ≠ 0)
    (hd : Commute d (g ^ n)) : Commute g d := by
  have hp : g ^ n ≠ 1 := fun he => hn (powers_injective A (by simpa only [zpow_zero] using he))
  obtain ⟨B⟩ := axisData_nonempty X _ hp
  obtain ⟨k, _, _, hk⟩ := stabilizer_cyclic B
  have hgg : Commute g (g ^ n) := (Commute.refl g).zpow_right n
  obtain ⟨r, hr⟩ := (hk g).mp (stabilizes_of_commutes hgg)
  obtain ⟨s, hs⟩ := (hk d).mp (stabilizes_of_commutes hd)
  rw [hr, hs]
  exact ((Commute.refl k).zpow_left r).zpow_right s

private theorem carrier_eq_of_commuting_primitive (A : AxisData X g)
    (hg : Primitive g) (hd : Primitive d) (hc : Commute g d) : carrier d = carrier g := by
  obtain ⟨n, hn⟩ := hg.2 d (stabilizes_of_commutes hc.symm)
  obtain ⟨m, hm⟩ := hd.2 g (stabilizes_of_commutes hc)
  have hp : g ^ (n * m) = g := by rw [zpow_mul, ← hn, ← hm]
  have hn' : n * m = 1 := powers_injective A (by simpa only [zpow_one] using hp)
  rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp hn' with ⟨hn₁, _⟩ | ⟨hn₁, _⟩
  · rw [hn, hn₁, zpow_one]
  · rw [hn, hn₁, zpow_neg_one, carrier_inv]

/-- Distinct powers of a primitive dual cuff give distinct conjugates of
a primitive separator element with disjoint axis. -/
theorem separator_conjugates_injective (A : AxisData X g)
    (hg : Primitive g) (hd : Primitive d) (hdis : Disjoint (carrier g) (carrier d)) :
    Function.Injective (fun n : ℤ => g ^ n * d * (g ^ n)⁻¹) := by
  intro n m h
  by_contra hnm
  have hpow : g ^ (n - m) = (g ^ m)⁻¹ * g ^ n := by
    rw [← zpow_neg, ← zpow_add, sub_eq_add_neg, add_comm n (-m)]
  have he : g ^ (n - m) * d * (g ^ (n - m))⁻¹ = d := by
    have he' := congrArg (fun k : X.group => (g ^ m)⁻¹ * k * g ^ m) h
    calc
      _ = (g ^ m)⁻¹ * (g ^ n * d * (g ^ n)⁻¹) * g ^ m := by
        rw [hpow]
        group
      _ = (g ^ m)⁻¹ * (g ^ m * d * (g ^ m)⁻¹) * g ^ m := he'
      _ = d := by group
  have hc : Commute d (g ^ (n - m)) := by
    change d * g ^ (n - m) = g ^ (n - m) * d
    calc
      _ = (g ^ (n - m) * d * (g ^ (n - m))⁻¹) * g ^ (n - m) := by rw [he]
      _ = _ := by group
  have hsame := carrier_eq_of_commuting_primitive A hg hd
    (commute_of_commuting_power A (sub_ne_zero.mpr hnm) hc)
  have hz : axisLift A 0 ∈ carrier g := axisCarrier_eq_carrier A ▸ mem_range_self 0
  exact disjoint_left.mp hdis hz (hsame.symm ▸ hz)

end Bolza.PeakTraceLemmasSeparatorOrbit
