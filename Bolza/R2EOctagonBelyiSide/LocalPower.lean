/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.R2EOctagonBelyiSide.CayleyRotation
public import Bolza.R2EOctagonBelyiSide.DeckComplex
public import Bolza.R2EOctagonBelyiSide.TriangleProper
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Tactic.NormNum

/-! Local triangle orbits are exactly the fibers of the powered Cayley coordinate. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.R2EOctagonBelyiSide.LocalPower

open Topology Set Metric
open scoped UpperHalfPlane
open Bolza.R2EOctagonBelyiSide.Action
open Bolza.R2EOctagonBelyiSide.CayleyRotation
open Bolza.R2EOctagonBelyiSide.DeckComplex (triangle_motion_analytic)
open Bolza.R2EOctagonBelyiSide.TriangleProper
open ThinPartCayleySchwarz (toDisk fromDisk)
open ThinPartEmbeddedCollar (ambientProjection_eq_iff)

/-- The unscaled local complex power coordinate on the upper half-plane. -/
def powerCoordinate (z : ℍ) (n : ℕ) (w : ℍ) : ℂ := toDisk z w ^ n

private theorem primitive_from_action (z : ℍ) (g : triangleGroup) {n : ℕ}
    (hn : orderOf g = n) (ζ : ℂ)
    (hpow : ∀ (i : ℕ) (w : ℍ), toDisk z ((↑(g ^ i) : ℍ ≃ᵢ ℍ) w) =
      ζ ^ i * toDisk z w) : IsPrimitiveRoot ζ n := by
  constructor
  · let w := fromDisk z (1 / 2)
    have hw : toDisk z w = (1 / 2 : ℂ) := by
      apply toDisk_fromDisk z
      rw [norm_div, norm_one, Complex.norm_two]
      norm_num
    have hgn : g ^ n = 1 := hn ▸ pow_orderOf_eq_one g
    have he := hpow n w
    rw [hgn] at he
    change toDisk z w = ζ ^ n * toDisk z w at he
    rw [hw] at he
    apply mul_right_cancel₀ (by norm_num : (1 / 2 : ℂ) ≠ 0)
    rw [one_mul, ← he]
  · intro i hi
    have hg : g ^ i = 1 := by
      apply Subtype.ext
      apply IsometryEquiv.ext
      intro w
      apply toDisk_injective z
      change toDisk z ((↑(g ^ i) : ℍ ≃ᵢ ℍ) w) = toDisk z w
      rw [hpow, hi, one_mul]
    rw [← hn]
    exact orderOf_dvd_of_pow_eq_one hg

private theorem power_eq_of_motion (z : ℍ) (g : triangleGroup) {n i : ℕ} {ζ : ℂ}
    (hroot : IsPrimitiveRoot ζ n) (w : ℍ)
    (hi : toDisk z ((↑(g ^ i) : ℍ ≃ᵢ ℍ) w) = ζ ^ i * toDisk z w) :
    powerCoordinate z n ((↑(g ^ i) : ℍ ≃ᵢ ℍ) w) = powerCoordinate z n w := by
  unfold powerCoordinate
  rw [hi, mul_pow, pow_right_comm, hroot.pow_eq_one, one_pow, one_mul]

private theorem exists_motion_of_power_eq (z : ℍ) (g : triangleGroup) {n : ℕ} [NeZero n]
    {ζ : ℂ} (hroot : IsPrimitiveRoot ζ n)
    (hpow : ∀ (i : ℕ) (w : ℍ), toDisk z ((↑(g ^ i) : ℍ ≃ᵢ ℍ) w) = ζ ^ i * toDisk z w)
    {w v : ℍ} (he : powerCoordinate z n w = powerCoordinate z n v) :
    ∃ i : ℕ, (↑(g ^ i) : ℍ ≃ᵢ ℍ) w = v := by
  change toDisk z w ^ n = toDisk z v ^ n at he
  by_cases hw : toDisk z w = 0
  · have hv : toDisk z v = 0 := eq_zero_of_pow_eq_zero (by rw [← he, hw, zero_pow (NeZero.ne n)])
    refine ⟨0, ?_⟩
    change w = v
    exact toDisk_injective z (hw.trans hv.symm)
  · have hdiv : (toDisk z v / toDisk z w) ^ n = 1 := by
      rw [div_pow, ← he, div_self (pow_ne_zero n hw)]
    obtain ⟨i, _, hi⟩ := hroot.eq_pow_of_pow_eq_one hdiv
    refine ⟨i, toDisk_injective z ?_⟩
    change toDisk z ((↑(g ^ i) : ℍ ≃ᵢ ℍ) w) = toDisk z v
    rw [hpow, hi, div_mul_cancel₀ _ hw]

/-- An exact local model for the orbit relation, including the center of the disk. -/
theorem exists_powerCoordinate_ball (z : ℍ) (g : triangleGroup) (n : ℕ) (hn : 0 < n)
    (horder : orderOf g = n) (hstab : MulAction.stabilizer triangleGroup z = Subgroup.zpowers g) :
    ∃ ρ > 0, ∀ w ∈ ball z ρ, ∀ v ∈ ball z ρ,
      pTriangle w = pTriangle v ↔ powerCoordinate z n w = powerCoordinate z n v := by
  letI nNonzero : NeZero n := ⟨hn.ne'⟩
  have hgz : (g : ℍ ≃ᵢ ℍ) z = z := by
    have hg : g ∈ MulAction.stabilizer triangleGroup z := hstab.symm ▸ Subgroup.mem_zpowers g
    exact MulAction.mem_stabilizer_iff.mp hg
  obtain ⟨ζ, _, hζ⟩ := exists_cayley_multiplier (g : ℍ ≃ᵢ ℍ) (triangle_motion_analytic g) z hgz
  have hp (i : ℕ) (w : ℍ) :
      toDisk z ((↑(g ^ i) : ℍ ≃ᵢ ℍ) w) = ζ ^ i * toDisk z w :=
    cayley_multiplier_pow (g : ℍ ≃ᵢ ℍ) z ζ hζ i w
  have hroot := primitive_from_action z g horder ζ hp
  have hfin : IsOfFinOrder g :=
    orderOf_pos_iff.mp (horder.symm ▸ hn)
  obtain ⟨U, hU, hmeet⟩ := triangle_neighborhood z
  obtain ⟨ρ, hρ, hsub⟩ := Metric.mem_nhds_iff.mp hU
  refine ⟨ρ, hρ, fun w hw v hv => ?_⟩
  constructor
  · intro he
    obtain ⟨k, hk⟩ := (ambientProjection_eq_iff triangleGroup w v).mp he
    have hkz : k • z = z := hmeet k ⟨v, ⟨w, hsub hw, hk⟩, hsub hv⟩
    have hkm : k ∈ Subgroup.zpowers g := by
      rw [← hstab]
      exact MulAction.mem_stabilizer_iff.mpr hkz
    obtain ⟨i, rfl⟩ := (Submonoid.mem_powers_iff k g).mp
      (hfin.mem_powers_iff_mem_zpowers.mpr hkm)
    rw [← hk]
    exact (power_eq_of_motion z g hroot w (hp i w)).symm
  · intro he
    obtain ⟨i, hi⟩ := exists_motion_of_power_eq z g hroot hp he
    exact (ambientProjection_eq_iff triangleGroup w v).mpr ⟨g ^ i, hi⟩

end Bolza.R2EOctagonBelyiSide.LocalPower
