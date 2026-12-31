/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.G4AmbientBridgeCylinder
public import Bolza.PaperSkeleton.Straightening.Stabilizer
import Bolza.PaperSkeleton.Straightening.Simplicity
import Bolza.ThinPartNativeMinimum
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Tactic.Group
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.G4AmbientBridgeOrbit

open Set Metric
open Bolza.PaperSkeleton.Model Bolza.PaperSkeleton.ClosedGeodesics
open Bolza.PaperSkeleton.MetricPants.FermiStrips (chart chart_add_int)
open Bolza.PaperSkeleton.Straightening.Simplicity (reduce_period)
open Bolza.G4AmbientBridgeCylinder
open scoped UpperHalfPlane

variable {X : Surface} {g : X.group}

private theorem compact_representatives (a : AxisData X g) {K : Set Cylinder}
    (hK : IsCompact K) :
    ∃ D : Set ℍ, IsCompact D ∧
      ∀ z : ℍ, cylinderPoint a z ∈ K → ∃ n : ℤ, ((g ^ n : X.group) : ℍ ≃ᵢ ℍ) z ∈ D := by
  obtain ⟨R, _, hKR⟩ := (hK.image continuous_fst).isBounded.subset_closedBall_lt
    (0 : ℝ) (0 : ℝ)
  refine ⟨chart a '' (Icc (-R) R ×ˢ Icc (0 : ℝ) 1),
    (isCompact_Icc.prod isCompact_Icc).image (chart a).continuous, ?_⟩
  intro z hz
  let p := (chart a).symm z
  have hp : chart a (p.1, p.2) = z := (chart a).apply_symm_apply z
  have hr : |p.1| ≤ R := by
    have hm : p.1 ∈ Prod.fst '' K := ⟨cylinderPoint a z, hz, rfl⟩
    have h := hKR hm
    rwa [mem_closedBall, Real.dist_eq, sub_zero] at h
  obtain ⟨s, n, hs, he⟩ := reduce_period 0 p.2
  rw [zero_add] at hs
  have hs' : s = p.2 + ((-n : ℤ) : ℝ) := by rw [Int.cast_neg, he]; ring
  refine ⟨-n, (p.1, s), ⟨abs_le.mp hr, hs.1, hs.2.le⟩, ?_⟩
  rw [hs', chart_add_int, hp]

/-- A compact cylinder cannot contain a full orbit of a translated lift
unless the translating element conjugates a nonzero power into the cyclic group. -/
theorem power_relation_of_compact_orbit (a : AxisData X g) (k : X.group) (z : ℍ)
    {K : Set Cylinder} (hK : IsCompact K)
    (h : ∀ n : ℤ, cylinderPoint a (((k * g ^ n : X.group) : ℍ ≃ᵢ ℍ) z) ∈ K) :
    ∃ m n : ℤ, n ≠ 0 ∧ k * g ^ n * k⁻¹ = g ^ m := by
  classical
  obtain ⟨D, hD, hcover⟩ := compact_representatives a hK
  obtain ⟨R, _, hR⟩ := hD.isBounded.subset_closedBall_lt (0 : ℝ) z
  choose j hj using fun n => hcover (((k * g ^ n : X.group) : ℍ ≃ᵢ ℍ) z) (h n)
  let S : Set X.group := {u | dist z ((u : ℍ ≃ᵢ ℍ) z) ≤ R}
  letI : Finite S := (Bolza.ThinPartNativeMinimum.orbit_finite X.group X.disjoint z R).to_subtype
  let F (n : ℤ) : S := ⟨g ^ j n * k * g ^ n, by
    change dist z (((g ^ j n * k * g ^ n : X.group) : ℍ ≃ᵢ ℍ) z) ≤ R
    rw [dist_comm]
    apply hR
    rw [mul_assoc]
    exact hj n⟩
  obtain ⟨n, p, hnp, hp⟩ := Finite.exists_ne_map_eq_of_infinite F
  have he : g ^ j n * k * g ^ n = g ^ j p * k * g ^ p := congrArg Subtype.val hp
  refine ⟨j p - j n, n - p, sub_ne_zero.mpr hnp, ?_⟩
  rw [zpow_sub, zpow_sub]
  calc
    k * (g ^ n * (g ^ p)⁻¹) * k⁻¹ =
        (g ^ j n)⁻¹ * (g ^ j n * k * g ^ n) * (g ^ p)⁻¹ * k⁻¹ := by group
    _ = (g ^ j n)⁻¹ * g ^ j p := by rw [he]; group
    _ = (g ^ j p) * (g ^ j n)⁻¹ :=
      ((((Commute.refl g).zpow_left (j n)).zpow_right (j p)).inv_left).eq

end Bolza.G4AmbientBridgeOrbit
