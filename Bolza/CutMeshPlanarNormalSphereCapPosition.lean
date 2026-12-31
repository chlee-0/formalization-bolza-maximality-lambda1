/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.CutMeshPlanarNormalSphereCapAffine
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.CutMeshPlanarNormalSphereCapPosition

open Set Metric Topology
open scoped ComplexConjugate
open Bolza.R2EOctagonBelyiSide.SphereAffine
open Bolza.R2EOctagonBelyiSide.SphereReciprocal
open CutMeshPlanarNormalReciprocalDisk CutMeshPlanarNormalSphereCapInversion CutMeshPlanarNormalSphereCapAffine

private def poleMove (c : ℂ) : OnePoint ℂ ≃ₜ OnePoint ℂ :=
  (affine 1 (-c) one_ne_zero).trans reciprocal

private theorem poleMove_center (c : ℂ) : poleMove c (includeComplex c) = OnePoint.infty := by
  change reciprocal (affine 1 (-c) one_ne_zero (includeComplex c)) = _
  rw [affine_coe, one_mul, add_neg_cancel, reciprocal_zero]

private theorem poleMove_off_center {c z : ℂ} (hz : z ≠ c) :
    poleMove c (includeComplex z) = includeComplex (1 / (z - c)) := by
  change reciprocal (affine 1 (-c) one_ne_zero (includeComplex z)) = _
  rw [affine_coe, one_mul, ← sub_eq_add_neg, reciprocal_coe (sub_ne_zero.mpr hz)]

private theorem poleMove_center_closedCap {c : ℂ} {r : ℝ} (hr : 0 < r) :
    poleMove c '' (includeComplex '' closedBall c r) = (includeComplex '' ball 0 r⁻¹)ᶜ := by
  change (reciprocal ∘ affine 1 (-c) one_ne_zero) '' (includeComplex '' closedBall c r) = _
  rw [image_comp, affine_closedCap, one_mul, add_neg_cancel, norm_one, one_mul, reciprocal_centered_cap r hr]

private theorem poleMove_off_center_closedCap {c z : ℂ} {r : ℝ} (hr : 0 < r) (hz : r < ‖z - c‖) :
    poleMove c '' (includeComplex '' closedBall z r) =
      includeComplex '' closedBall (conj (z - c) / (diskPower (z - c) r : ℂ)) (r / diskPower (z - c) r) := by
  change (reciprocal ∘ affine 1 (-c) one_ne_zero) '' (includeComplex '' closedBall z r) = _
  rw [image_comp, affine_closedCap, one_mul, ← sub_eq_add_neg, norm_one, one_mul,
    reciprocal_off_pole_cap hr hz]

private theorem exists_affine_pair {u v : ℂ} (hne : u ≠ v) :
    ∃ (a b : ℂ) (ha : a ≠ 0),
      affine a b ha (includeComplex u) = includeComplex (-1) ∧
      affine a b ha (includeComplex v) = includeComplex 1 := by
  let a := (2 : ℂ) / (v - u)
  let b := -(1 : ℂ) - a * u
  have huv : v - u ≠ 0 := sub_ne_zero.mpr hne.symm
  have ha : a ≠ 0 := div_ne_zero (by norm_num) huv
  have hm : a * (v - u) = 2 := div_mul_cancel₀ _ huv
  refine ⟨a, b, ha, ?_, ?_⟩
  · rw [affine_coe, OnePoint.coe_eq_coe]
    dsimp only [b]
    ring
  · rw [affine_coe, OnePoint.coe_eq_coe]
    calc
      a * v + b = a * (v - u) - 1 := by dsimp only [b]; ring
      _ = 1 := by rw [hm] <;> norm_num

/-- Put the three marked centers at infinity, minus one, and one. The same
map sends the centered pole cap to an exterior disk and both other caps
to finite round disks whenever their radii avoid the pole. -/
theorem exists_round_cap_position_map (c : Fin 3 → ℂ) (hc : Function.Injective c) :
    ∃ F : OnePoint ℂ ≃ₜ OnePoint ℂ,
      F (includeComplex (c 0)) = OnePoint.infty ∧
      F (includeComplex (c 1)) = includeComplex (-1) ∧
      F (includeComplex (c 2)) = includeComplex 1 ∧
      ∀ r : Fin 3 → ℝ, (∀ i, 0 < r i) → (∀ i, i ≠ 0 → r i < ‖c i - c 0‖) →
        (∃ (p : ℂ) (s : ℝ), 0 < s ∧
          F '' (includeComplex '' closedBall (c 0) (r 0)) = (includeComplex '' ball p s)ᶜ) ∧
        ∀ i, i ≠ 0 → ∃ (p : ℂ) (s : ℝ), 0 < s ∧
          F '' (includeComplex '' closedBall (c i) (r i)) = includeComplex '' closedBall p s := by
  let u := 1 / (c 1 - c 0)
  let v := 1 / (c 2 - c 0)
  have h10 : (1 : Fin 3) ≠ 0 := by decide +kernel
  have h20 : (2 : Fin 3) ≠ 0 := by decide +kernel
  have h12 : (1 : Fin 3) ≠ 2 := by decide +kernel
  have huv : u ≠ v := by
    intro h
    have hsub : c 1 - c 0 = c 2 - c 0 := inv_injective (by simpa only [u, v, one_div] using h)
    have hcenters := congrArg (fun z : ℂ => z + c 0) hsub
    exact h12 (hc (by simpa only [sub_add_cancel] using hcenters))
  obtain ⟨a, b, ha, hu, hv⟩ := exists_affine_pair huv
  let L := affine a b ha
  let F := (poleMove (c 0)).trans L
  have hpos : 0 < ‖a‖ := norm_pos_iff.mpr ha
  refine ⟨F, ?_, ?_, ?_, ?_⟩
  · change L (poleMove (c 0) (includeComplex (c 0))) = _
    rw [poleMove_center, affine_infty]
  · change L (poleMove (c 0) (includeComplex (c 1))) = _
    rw [poleMove_off_center (fun h => h10 (hc h))]
    exact hu
  · change L (poleMove (c 0) (includeComplex (c 2))) = _
    rw [poleMove_off_center (fun h => h20 (hc h))]
    exact hv
  · intro r hr hsmall
    constructor
    · refine ⟨a * 0 + b, ‖a‖ * (r 0)⁻¹, mul_pos hpos (inv_pos.mpr (hr 0)), ?_⟩
      change (L ∘ poleMove (c 0)) '' (includeComplex '' closedBall (c 0) (r 0)) = _
      rw [image_comp, poleMove_center_closedCap (hr 0), affine_exteriorCap]
    · intro i hi
      let d := conj (c i - c 0) / (diskPower (c i - c 0) (r i) : ℂ)
      let s := r i / diskPower (c i - c 0) (r i)
      refine ⟨a * d + b, ‖a‖ * s, mul_pos hpos (div_pos (hr i) (diskPower_pos (hr i) (hsmall i hi))), ?_⟩
      change (L ∘ poleMove (c 0)) '' (includeComplex '' closedBall (c i) (r i)) = _
      rw [image_comp, poleMove_off_center_closedCap (hr i) (hsmall i hi), affine_closedCap]

end Bolza.CutMeshPlanarNormalSphereCapPosition
