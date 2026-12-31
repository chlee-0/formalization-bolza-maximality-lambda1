/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThetaFamily.DoubleCollar
public import Bolza.ThetaFamily.DoubleRadial
public import Bolza.PaperSkeleton.Theta
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.ThetaFamily.DoublePlanarCollar
open Set Metric
open ThinPartFermi (Plane)
open HyperbolicPolygons.Hexagon HyperbolicPants.Gluing
open PaperSkeleton.Theta (pantsRegion)
open ThetaFamily.CuffCircle ThetaFamily.DoubleCollar ThetaFamily.DoubleRadial

def center (i : Fin 3) : Plane :=
  if i = 0 then 0 else if i = 1 then (-1, 0) else (1, 0)

def cuffRadius (i : Fin 3) : ℝ := if i = 0 then 3 else 1 / 2

def innerRadius (i : Fin 3) : ℝ := if i = 0 then 23 / 8 else 5 / 8

theorem cuffRadius_pos (i : Fin 3) : 0 < cuffRadius i := by
  fin_cases i <;> norm_num [cuffRadius]

theorem innerRadius_pos (i : Fin 3) : 0 < innerRadius i := by
  fin_cases i <;> norm_num [innerRadius]

theorem radii_ne (i : Fin 3) : innerRadius i ≠ cuffRadius i := by
  fin_cases i <;> norm_num [cuffRadius, innerRadius]

private theorem norm_le_add (p c : Plane) : ‖p‖ ≤ ‖p - c‖ + ‖c‖ := by
  simpa only [sub_add_cancel] using norm_add_le (p - c) c

private theorem two_center_le (p : Plane) (c d : Plane) :
    ‖d - c‖ ≤ ‖p - c‖ + ‖p - d‖ := by
  simpa only [sub_sub_sub_cancel_left] using norm_sub_le (p - c) (p - d)

private theorem hole_bounds (p c d : Plane) (hc : ‖c‖ = 1) (hd : ‖d - c‖ = 2)
    (hp : ‖p - c‖ ≤ 5 / 8) : ‖p‖ ≤ 3 ∧ (1 / 2 : ℝ) ≤ ‖p - d‖ := by
  have h₁ := norm_le_add p c
  have h₂ := two_center_le p c d
  rw [hc] at h₁
  rw [hd] at h₂
  exact ⟨by linarith, by linarith⟩

theorem annulus_subset_pants (i : Fin 3) :
    annulus (center i) (cuffRadius i) (innerRadius i) ⊆ pantsRegion := by
  intro p hp
  fin_cases i
  · have hp' := hp
    norm_num [annulus, center, cuffRadius, innerRadius, min_def, max_def] at hp'
    have hc₁ : ‖((1, 0) : Plane)‖ = 1 := by norm_num [Prod.norm_def, Real.norm_eq_abs]
    have hc₂ : ‖((-1, 0) : Plane)‖ = 1 := by norm_num [Prod.norm_def, Real.norm_eq_abs]
    have h₁ := norm_le_add p (1, 0)
    have h₂ := norm_le_add p (-1, 0)
    rw [hc₁] at h₁
    rw [hc₂] at h₂
    change ‖p‖ ≤ 3 ∧ (1 / 2 : ℝ) ≤ ‖p - (1, 0)‖ ∧ (1 / 2 : ℝ) ≤ ‖p - (-1, 0)‖
    exact ⟨hp'.2, by linarith [hp'.1], by linarith [hp'.1]⟩
  · have hp' := hp
    norm_num [annulus, center, cuffRadius, innerRadius, min_def, max_def] at hp'
    have h := hole_bounds p (-1, 0) (1, 0)
      (by norm_num [Prod.norm_def, Real.norm_eq_abs])
      (by norm_num [Prod.norm_def, Real.norm_eq_abs, Prod.fst_sub, Prod.snd_sub]) hp'.2
    exact ⟨h.1, h.2, hp'.1⟩
  · have hp' := hp
    norm_num [annulus, center, cuffRadius, innerRadius, min_def, max_def] at hp'
    have h := hole_bounds p (1, 0) (-1, 0)
      (by norm_num [Prod.norm_def, Real.norm_eq_abs])
      (by norm_num [Prod.norm_def, Real.norm_eq_abs, Prod.fst_sub, Prod.snd_sub]) hp'.2
    exact ⟨h.1, hp'.1, h.2⟩

def band (i : Fin 3) : Set pantsRegion :=
  Subtype.val ⁻¹' annulus (center i) (cuffRadius i) (innerRadius i)

theorem band_closed (i : Fin 3) : IsClosed (band i) :=
  isClosed_Icc.preimage ((continuous_subtypeVal.sub continuous_const).norm)

private theorem band_zero :
    band 0 = {q : pantsRegion | (23 / 8 : ℝ) ≤ ‖q.val‖} := by
  ext q
  have hq : ‖q.val‖ ≤ 3 := q.property.1
  norm_num [band, annulus, center, cuffRadius, innerRadius, min_def, max_def, hq]

private theorem band_one :
    band 1 = {q : pantsRegion | ‖q.val - (-1, 0)‖ ≤ (5 / 8 : ℝ)} := by
  ext q
  have hq : (1 / 2 : ℝ) ≤ ‖q.val - (-1, 0)‖ := q.property.2.2
  norm_num [band, annulus, center, cuffRadius, innerRadius, min_def, max_def, hq]

private theorem band_two :
    band 2 = {q : pantsRegion | ‖q.val - (1, 0)‖ ≤ (5 / 8 : ℝ)} := by
  ext q
  have hq : (1 / 2 : ℝ) ≤ ‖q.val - (1, 0)‖ := q.property.2.1
  norm_num [band, annulus, center, cuffRadius, innerRadius, min_def, max_def, hq]

theorem frontier_norm (i : Fin 3) {p : pantsRegion} (hp : p ∈ frontier (band i)) :
    ‖p.val - center i‖ = innerRadius i := by
  fin_cases i
  · change p ∈ frontier (band 0) at hp
    rw [band_zero] at hp
    have hq : (23 / 8 : ℝ) = ‖p.val‖ :=
      frontier_le_subset_eq continuous_const continuous_subtypeVal.norm hp
    change ‖p.val - (0 : Plane)‖ = 23 / 8
    simpa only [sub_zero] using hq.symm
  · change p ∈ frontier (band 1) at hp
    rw [band_one] at hp
    change ‖p.val - (-1, 0)‖ = (5 / 8 : ℝ)
    exact frontier_le_subset_eq (continuous_subtypeVal.sub continuous_const).norm
      continuous_const hp
  · change p ∈ frontier (band 2) at hp
    rw [band_two] at hp
    change ‖p.val - (1, 0)‖ = (5 / 8 : ℝ)
    exact frontier_le_subset_eq (continuous_subtypeVal.sub continuous_const).norm
      continuous_const hp

/-- The boundary sphere of another cuff misses this closed radial band. -/
theorem other_sphere_outside {i j : Fin 3} (hji : j ≠ i) {p : Plane}
    (hs : p ∈ sphere (center j) (cuffRadius j)) :
    p ∉ annulus (center i) (cuffRadius i) (innerRadius i) := by
  intro ha
  have h₁ := norm_le_add p (1, 0)
  have h₂ := norm_le_add p (-1, 0)
  have h₃ := two_center_le p (-1, 0) (1, 0)
  have hn₁ : ‖((1, 0) : Plane)‖ = 1 := by norm_num [Prod.norm_def, Real.norm_eq_abs]
  have hn₂ : ‖((-1, 0) : Plane)‖ = 1 := by norm_num [Prod.norm_def, Real.norm_eq_abs]
  have hn₃ : ‖((1, 0) : Plane) - (-1, 0)‖ = 2 := by
    norm_num [Prod.norm_def, Real.norm_eq_abs, Prod.fst_sub, Prod.snd_sub]
  rw [hn₁] at h₁
  rw [hn₂] at h₂
  rw [hn₃] at h₃
  rw [mem_sphere_iff_norm] at hs
  fin_cases i <;> fin_cases j <;> first
  | exact hji rfl
  | norm_num [center, cuffRadius, innerRadius, annulus, min_def, max_def] at hs ha <;>
      linarith [ha.1, ha.2]

/-- Interpret the annulus as a closed subset of the planar pants. -/
@[no_expose] def annulusBand (i : Fin 3) :
    annulus (center i) (cuffRadius i) (innerRadius i) ≃ₜ band i where
  toFun p := ⟨⟨p.val, annulus_subset_pants i p.property⟩, p.property⟩
  invFun p := ⟨p.val.val, p.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_subtypeVal.subtype_mk _).subtype_mk _
  continuous_invFun := (continuous_subtypeVal.comp continuous_subtypeVal).subtype_mk _

theorem annulusBand_val (i : Fin 3) (p : annulus (center i) (cuffRadius i) (innerRadius i)) :
    (annulusBand i p).val.val = p.val := by
  unfold annulusBand
  rfl

end Bolza.ThetaFamily.DoublePlanarCollar
