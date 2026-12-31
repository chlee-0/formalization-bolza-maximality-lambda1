/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BolzaFN.C7Theta.SlitComplement
import Mathlib.Topology.Connected.PathConnected
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BolzaFN.C7Theta.SlitOctantPath

open Set Topology Metric
open SphereMarking (Ambient Sphere)
open SlitComplement (uncut)

def sign (b : Bool) : ℝ := if b then 1 else -1

theorem sign_ne_zero (b : Bool) : sign b ≠ 0 := by cases b <;> norm_num [sign]

def direction (x : Ambient) (hx : x ≠ 0) : Sphere :=
  ⟨‖x‖⁻¹ • x, mem_sphere_zero_iff_norm.mpr (by
    rw [norm_smul_of_nonneg (inv_nonneg.mpr (norm_nonneg x)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)])⟩

theorem direction_coord (x : Ambient) (hx : x ≠ 0) (i : Fin 3) :
    (direction x hx).val i = ‖x‖⁻¹ * x i := by
  rfl

theorem ne_zero_of_coord {x : Ambient} {i : Fin 3} (hi : x i ≠ 0) : x ≠ 0 := by
  intro hx
  apply hi
  rw [hx]
  rfl

theorem edge_coord_zero {p : Sphere} (i : Fin 3) (hp : p ∈ Matching.edge i) :
    p.val i = 0 := by
  fin_cases i <;> exact hp.1

theorem uncut_of_coords_ne_zero (p : Sphere) (hp : ∀ i, p.val i ≠ 0) : p ∈ uncut := by
  intro h
  obtain ⟨i, hi⟩ := mem_iUnion.mp h
  exact hp i (edge_coord_zero i hi)

private def rawCenter (v : Fin 3 → Bool) : Ambient := WithLp.toLp 2 (fun i => sign (v i))

private theorem rawCenter_ne_zero (v : Fin 3 → Bool) : rawCenter v ≠ 0 :=
  ne_zero_of_coord (i := 0) (sign_ne_zero (v 0))

@[no_expose] def center (v : Fin 3 → Bool) : Sphere := direction (rawCenter v) (rawCenter_ne_zero v)

theorem center_mem (v : Fin 3 → Bool) : center v ∈ uncut := by
  apply uncut_of_coords_ne_zero
  intro i
  rw [center, direction_coord]
  exact mul_ne_zero (inv_ne_zero (norm_ne_zero_iff.mpr (rawCenter_ne_zero v))) (sign_ne_zero (v i))

/-- An uncut point in a closed octant can be joined to the center of
that octant. All points after the start have three nonzero coordinates. -/
theorem joined_center (v : Fin 3 → Bool) {p : Sphere} (hp : p ∈ uncut)
    (hv : ∀ i, 0 ≤ sign (v i) * p.val i) : JoinedIn uncut p (center v) := by
  let g (t : unitInterval) : Ambient := (1 - (t : ℝ)) • p.val + (t : ℝ) • rawCenter v
  have hg : Continuous g :=
    ((continuous_const.sub continuous_subtypeVal).smul continuous_const).add
      (continuous_subtypeVal.smul continuous_const)
  have hg0 : g 0 = p.val := by simp [g]
  have hg1 : g 1 = rawCenter v := by simp [g]
  have hcoord (t : unitInterval) (i : Fin 3) :
      sign (v i) * g t i = (1 - (t : ℝ)) * (sign (v i) * p.val i) + (t : ℝ) := by
    change sign (v i) * ((1 - (t : ℝ)) * p.val i + (t : ℝ) * sign (v i)) = _
    cases h : v i <;> simp [sign, h] <;> ring
  have hpos (t : unitInterval) (ht : 0 < (t : ℝ)) (i : Fin 3) : 0 < sign (v i) * g t i := by
    rw [hcoord]
    exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr t.property.2) (hv i)) ht
  have hne (t : unitInterval) : g t ≠ 0 := by
    rcases eq_or_lt_of_le t.property.1 with he | he
    · have ht : t = 0 := Subtype.ext he.symm
      rw [ht, hg0]
      apply norm_ne_zero_iff.mp
      rw [mem_sphere_zero_iff_norm.mp p.property]
      exact one_ne_zero
    · apply ne_zero_of_coord (i := 0)
      intro hz
      simpa only [hz, mul_zero, lt_irrefl] using hpos t he 0
  let P : Path p (center v) :=
    { toFun := fun t => direction (g t) (hne t)
      continuous_toFun := ((hg.norm.inv₀ (fun t => norm_ne_zero_iff.mpr (hne t))).smul hg).subtype_mk _
      source' := by
        apply Subtype.ext
        change ‖g 0‖⁻¹ • g 0 = p.val
        rw [hg0, mem_sphere_zero_iff_norm.mp p.property, inv_one, one_smul]
      target' := by
        apply Subtype.ext
        change ‖g 1‖⁻¹ • g 1 = ‖rawCenter v‖⁻¹ • rawCenter v
        rw [hg1] }
  refine ⟨P, fun t => ?_⟩
  rcases eq_or_lt_of_le t.property.1 with he | he
  · have ht : t = 0 := Subtype.ext he.symm
    simpa only [ht, Path.source] using hp
  · apply uncut_of_coords_ne_zero
    intro i
    change (direction (g t) (hne t)).val i ≠ 0
    rw [direction_coord]
    exact mul_ne_zero (inv_ne_zero (norm_ne_zero_iff.mpr (hne t)))
      (fun hz => by simpa only [hz, mul_zero, lt_irrefl] using hpos t he i)

end Bolza.PaperSkeleton.BolzaFN.C7Theta.SlitOctantPath
