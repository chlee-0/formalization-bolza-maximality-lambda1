/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThinPartFermi
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.UnitInterval
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.ThetaFamily.DoubleRadial
open Set Metric
open ThinPartFermi (Plane)

def annulus (c : Plane) (r b : ℝ) : Set Plane :=
  {p | ‖p - c‖ ∈ Icc (min r b) (max r b)}

def radius (r b : ℝ) (u : unitInterval) : ℝ :=
  r + (b - r) * (u : ℝ)

private theorem radius_mem (r b : ℝ) (u : unitInterval) :
    radius r b u ∈ Icc (min r b) (max r b) := by
  rcases le_total r b with h | h
  · rw [min_eq_left h, max_eq_right h]
    have h₀ := mul_nonneg (sub_nonneg.mpr h) u.property.1
    have h₁ := mul_le_mul_of_nonneg_left u.property.2 (sub_nonneg.mpr h)
    exact ⟨by unfold radius; linarith, by unfold radius; linarith⟩
  · rw [min_eq_right h, max_eq_left h]
    have h₀ := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) u.property.1
    have h₁ := mul_le_mul_of_nonpos_left u.property.2 (sub_nonpos.mpr h)
    exact ⟨by unfold radius; linarith, by unfold radius; linarith⟩

private theorem radius_pos {r b : ℝ} (hr : 0 < r) (hb : 0 < b) (u : unitInterval) :
    0 < radius r b u :=
  (lt_min hr hb).trans_le (radius_mem r b u).1

theorem radius_inj {r b : ℝ} (hne : b ≠ r) :
    Function.Injective (radius r b) := by
  intro u v h
  apply Subtype.ext
  change r + (b - r) * (u : ℝ) = r + (b - r) * (v : ℝ) at h
  exact mul_left_cancel₀ (sub_ne_zero.mpr hne) (add_left_cancel h)

theorem radius_one (r b : ℝ) : radius r b 1 = b := by
  change r + (b - r) * 1 = b
  linarith

private theorem radius_surj {r b d : ℝ} (hne : b ≠ r) (hd : d ∈ Icc (min r b) (max r b)) :
    ∃ u : unitInterval, radius r b u = d := by
  have hm : (d - r) / (b - r) ∈ Icc (0 : ℝ) 1 := by
    rcases lt_or_gt_of_ne hne with h | h
    · rw [min_eq_right h.le, max_eq_left h.le] at hd
      refine ⟨div_nonneg_of_nonpos (sub_nonpos.mpr hd.2) (sub_nonpos.mpr h.le), ?_⟩
      exact (div_le_iff_of_neg (sub_neg.mpr h)).mpr (by simpa using sub_le_sub_right hd.1 r)
    · rw [min_eq_left h.le, max_eq_right h.le] at hd
      refine ⟨div_nonneg (sub_nonneg.mpr hd.1) (sub_nonneg.mpr h.le), ?_⟩
      exact (div_le_iff₀ (sub_pos.mpr h)).mpr (by simpa using sub_le_sub_right hd.2 r)
  refine ⟨⟨_, hm⟩, ?_⟩
  change r + (b - r) * ((d - r) / (b - r)) = d
  rw [mul_div_cancel₀ _ (sub_ne_zero.mpr hne)]
  linarith

private def point (c : Plane) (r b : ℝ) (p : sphere c r × unitInterval) : Plane :=
  c + (radius r b p.2 / r) • (p.1.val - c)

private theorem point_norm (c : Plane) {r b : ℝ} (hr : 0 < r) (hb : 0 < b)
    (p : sphere c r × unitInterval) :
    ‖point c r b p - c‖ = radius r b p.2 := by
  unfold point
  rw [add_sub_cancel_left, norm_smul_of_nonneg (div_nonneg (radius_pos hr hb _).le hr.le),
    mem_sphere_iff_norm.mp p.1.property, div_mul_cancel₀ _ hr.ne']

private def toAnnulus (c : Plane) {r b : ℝ} (hr : 0 < r) (hb : 0 < b)
    (p : sphere c r × unitInterval) : annulus c r b :=
  ⟨point c r b p, by
    change ‖point c r b p - c‖ ∈ Icc (min r b) (max r b)
    rw [point_norm c hr hb]
    exact radius_mem r b p.2⟩

private theorem toAnnulus_injective (c : Plane) {r b : ℝ} (hr : 0 < r) (hb : 0 < b)
    (hne : b ≠ r) : Function.Injective (toAnnulus c hr hb) := by
  intro p q h
  have hpq : point c r b p = point c r b q := congrArg Subtype.val h
  have hd := congrArg (fun z : Plane => ‖z - c‖) hpq
  simp only [point_norm c hr hb] at hd
  have he := radius_inj hne hd
  apply Prod.ext _ he
  apply Subtype.ext
  have hs : (radius r b q.2 / r) • (p.1.val - c) =
      (radius r b q.2 / r) • (q.1.val - c) := by
    apply add_left_cancel (a := c)
    simpa only [point, he] using hpq
  have hn : radius r b q.2 / r ≠ 0 := (div_pos (radius_pos hr hb _) hr).ne'
  have hnorm := congrArg (fun v : Plane => (radius r b q.2 / r)⁻¹ • v) hs
  simpa only [smul_smul, inv_mul_cancel₀ hn, one_smul, sub_left_inj] using hnorm

private theorem toAnnulus_surjective (c : Plane) {r b : ℝ} (hr : 0 < r) (hb : 0 < b)
    (hne : b ≠ r) : Function.Surjective (toAnnulus c hr hb) := by
  intro p
  let d := ‖p.val - c‖
  have hd : 0 < d := (lt_min hr hb).trans_le p.property.1
  obtain ⟨u, hu⟩ := radius_surj hne p.property
  let q : sphere c r := ⟨c + (r / d) • (p.val - c), by
    apply mem_sphere_iff_norm.mpr
    rw [add_sub_cancel_left, norm_smul_of_nonneg (div_nonneg hr.le hd.le)]
    exact div_mul_cancel₀ r hd.ne'⟩
  refine ⟨(q, u), Subtype.ext ?_⟩
  change c + (radius r b u / r) • ((c + (r / d) • (p.val - c)) - c) = p.val
  rw [show radius r b u = d from hu, add_sub_cancel_left, smul_smul,
    div_mul_div_cancel₀ hr.ne', div_self hd.ne', one_smul]
  abel

/-- Radial coordinates based on the cuff sphere, valid for an inward or
outward collar. The formula only uses the norm of the planar model. -/
@[no_expose] def radialAnnulus (c : Plane) {r b : ℝ} (hr : 0 < r) (hb : 0 < b)
    (hne : b ≠ r) : (sphere c r × unitInterval) ≃ₜ annulus c r b := by
  letI sphereCompact : CompactSpace (sphere c r) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere c r)
  have hu : Continuous fun p : sphere c r × unitInterval => (p.2 : ℝ) :=
    continuous_subtypeVal.comp continuous_snd
  have hq : Continuous fun p : sphere c r × unitInterval => p.1.val :=
    continuous_subtypeVal.comp continuous_fst
  have hk : Continuous fun p : sphere c r × unitInterval => radius r b p.2 / r :=
    (continuous_const.add (continuous_const.mul hu)).div_const r
  have hc : Continuous (toAnnulus c hr hb) :=
    (continuous_const.add (hk.smul (hq.sub continuous_const))).subtype_mk _
  let e : (sphere c r × unitInterval) ≃ annulus c r b :=
    Equiv.ofBijective _ ⟨toAnnulus_injective c hr hb hne, toAnnulus_surjective c hr hb hne⟩
  exact e.toHomeomorphOfContinuousClosed hc hc.isClosedMap

theorem radialAnnulus_at_cuff (c : Plane) {r b : ℝ} (hr : 0 < r) (hb : 0 < b)
    (hne : b ≠ r) (p : sphere c r) : (radialAnnulus c hr hb hne (p, 0)).val = p.val := by
  unfold radialAnnulus
  change c + (radius r b 0 / r) • (p.val - c) = p.val
  simp [radius, hr.ne']

theorem radialAnnulus_norm (c : Plane) {r b : ℝ} (hr : 0 < r) (hb : 0 < b)
    (hne : b ≠ r) (p : sphere c r × unitInterval) :
    ‖(radialAnnulus c hr hb hne p).val - c‖ = radius r b p.2 := by
  unfold radialAnnulus
  exact point_norm c hr hb p

end Bolza.ThetaFamily.DoubleRadial
