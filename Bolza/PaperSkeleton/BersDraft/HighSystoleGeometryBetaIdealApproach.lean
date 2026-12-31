/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.HyperbolicPolygons.Lines
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.HighSystoleGeometryBetaIdealApproach

open Set HyperbolicPolygons.Lines
open scoped UpperHalfPlane

/-- An arc in the closure of a native line, from a prescribed point to
a finite real end on the same side of the vertical axis. -/
structure IdealApproach (L : GeodesicLine) (z : ℍ) where
  endpoint : ℝ
  same_sign : z.re * endpoint > 0
  arc : C(unitInterval, ℂ)
  start : arc 0 = (z : ℂ)
  finish : arc 1 = (endpoint : ℂ)
  im_nonneg : ∀ t, 0 ≤ (arc t).im
  on_line : ∀ t, t ≠ 1 → ∃ w ∈ L.carrier, (w : ℂ) = arc t

private def coordinateArc (f h : unitInterval → ℝ) (hf : Continuous f) (hh : Continuous h) :
    C(unitInterval, ℂ) :=
  ⟨fun t => ⟨f t, h t⟩,
    by
      have hc : Continuous (fun t => (f t : ℂ) + (h t : ℂ) * Complex.I) :=
        (Complex.continuous_ofReal.comp hf).add ((Complex.continuous_ofReal.comp hh).mul continuous_const)
      exact hc.congr (fun t => by
        apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im])⟩

private theorem vertical_approach {L : GeodesicLine} {z : ℍ} {a : ℝ}
    (hL : L.carrier = {w | w.re = a}) (hz : z ∈ L.carrier) (hne : z.re ≠ 0) :
    Nonempty (IdealApproach L z) := by
  let h (t : unitInterval) := (1 - (t : ℝ)) * z.im
  have hh : Continuous h := (continuous_const.sub continuous_subtypeVal).mul continuous_const
  have hn (t : unitInterval) : 0 ≤ h t := mul_nonneg (sub_nonneg.mpr t.property.2) z.im_pos.le
  let Q := coordinateArc (fun _ => z.re) h continuous_const hh
  refine ⟨⟨z.re, mul_self_pos.mpr hne, Q, ?_, ?_, hn, ?_⟩⟩
  · apply Complex.ext
    · rfl
    · change (1 - (0 : ℝ)) * z.im = z.im
      ring
  · apply Complex.ext
    · simp [Q, coordinateArc]
    · change (1 - (1 : ℝ)) * z.im = ((z.re : ℝ) : ℂ).im
      simp
  · intro t ht
    have ht' : (t : ℝ) < 1 := lt_of_le_of_ne t.property.2 (fun e => ht (Subtype.ext e))
    let w : ℍ := ⟨Q t, mul_pos (sub_pos.mpr ht') z.im_pos⟩
    have hz' : z.re = a := by
      rw [hL] at hz
      exact hz
    refine ⟨w, ?_, rfl⟩
    rw [hL]
    exact hz'

private theorem circle_real_bounds {z : ℍ} {a R : ℝ} (hR : 0 < R)
    (hz : (z.re - a)^2 + z.im^2 = R^2) : a - R < z.re ∧ z.re < a + R := by
  have hh : (z.re - a)^2 < R^2 := by nlinarith only [hz, sq_pos_of_pos z.im_pos]
  have habs : |z.re - a| < R := by simpa only [abs_of_pos hR] using (sq_lt_sq.mp hh)
  exact ⟨by linarith only [(abs_lt.mp habs).1], by linarith only [(abs_lt.mp habs).2]⟩

private theorem circle_endpoint {z : ℍ} {a R : ℝ} (hR : 0 < R)
    (hz : (z.re - a)^2 + z.im^2 = R^2) (hne : z.re ≠ 0) :
    ∃ r : ℝ, (r - a)^2 = R^2 ∧ r ∈ Icc (a - R) (a + R) ∧ 0 < z.re * r := by
  obtain ⟨hl, hr⟩ := circle_real_bounds hR hz
  rcases lt_or_gt_of_ne hne with hn | hp
  · exact ⟨a - R, by ring, ⟨le_rfl, by linarith only [hR]⟩, mul_pos_of_neg_of_neg hn (hl.trans hn)⟩
  · exact ⟨a + R, by ring, ⟨by linarith only [hR], le_rfl⟩, mul_pos hp (hp.trans hr)⟩

private theorem interpolate_in_circle {z : ℍ} {a R r : ℝ}
    (hz : a - R < z.re ∧ z.re < a + R) (hr : r ∈ Icc (a - R) (a + R))
    (t : unitInterval) (ht : t ≠ 1) :
    0 < R^2 - (((1 - (t : ℝ)) * z.re + (t : ℝ) * r) - a)^2 := by
  have ht' : (t : ℝ) < 1 := lt_of_le_of_ne t.property.2 (fun he => ht (Subtype.ext he))
  have hleft := mul_pos (sub_pos.mpr ht') (sub_pos.mpr hz.1)
  have hright := mul_pos (sub_pos.mpr ht') (sub_pos.mpr hz.2)
  have hrl := mul_nonneg t.property.1 (sub_nonneg.mpr hr.1)
  have hrr := mul_nonneg t.property.1 (sub_nonneg.mpr hr.2)
  let u := (1 - (t : ℝ)) * z.re + (t : ℝ) * r
  have h₁ : 0 < u - (a - R) := by dsimp [u]; nlinarith only [hleft, hrl]
  have h₂ : 0 < a + R - u := by dsimp [u]; nlinarith only [hright, hrr]
  nlinarith only [mul_pos h₁ h₂]

private theorem circle_approach {L : GeodesicLine} {z : ℍ} {a R : ℝ} (hR : 0 < R)
    (hL : L.carrier = {w | (w.re - a)^2 + w.im^2 = R^2})
    (hz : z ∈ L.carrier) (hne : z.re ≠ 0) :
    Nonempty (IdealApproach L z) := by
  have hz' : (z.re - a)^2 + z.im^2 = R^2 := by
    rw [hL] at hz
    exact hz
  obtain ⟨r, hre, hr, hsign⟩ := circle_endpoint hR hz' hne
  let f (t : unitInterval) := (1 - (t : ℝ)) * z.re + (t : ℝ) * r
  let h (t : unitInterval) := Real.sqrt (R^2 - (f t - a)^2)
  have hf : Continuous f := ((continuous_const.sub continuous_subtypeVal).mul continuous_const).add
    (continuous_subtypeVal.mul continuous_const)
  have hh : Continuous h :=
    Real.continuous_sqrt.comp (continuous_const.sub ((hf.sub continuous_const).pow 2))
  let Q := coordinateArc f h hf hh
  have h₀ : f 0 = z.re := by change (1 - 0) * z.re + 0 * r = z.re; ring
  have h₁ : f 1 = r := by change (1 - 1) * z.re + 1 * r = r; ring
  refine ⟨⟨r, hsign, Q, ?_, ?_, fun _ => Real.sqrt_nonneg _, ?_⟩⟩
  · apply Complex.ext h₀
    change Real.sqrt (R^2 - (f 0 - a)^2) = z.im
    rw [h₀, show R^2 - (z.re - a)^2 = z.im^2 by linarith only [hz'],
      Real.sqrt_sq z.im_pos.le]
  · apply Complex.ext
    · change f 1 = ((r : ℝ) : ℂ).re
      rw [Complex.ofReal_re]
      exact h₁
    · change Real.sqrt (R^2 - (f 1 - a)^2) = ((r : ℝ) : ℂ).im
      rw [h₁, hre, sub_self, Real.sqrt_zero, Complex.ofReal_im]
  · intro t ht
    have hpos := interpolate_in_circle (circle_real_bounds hR hz') hr t ht
    let w : ℍ := ⟨Q t, Real.sqrt_pos.2 hpos⟩
    refine ⟨w, ?_, rfl⟩
    rw [hL]
    change (f t - a)^2 + (Real.sqrt (R^2 - (f t - a)^2))^2 = R^2
    rw [Real.sq_sqrt hpos.le]
    ring

theorem exists_ideal_approach {L : GeodesicLine} {z : ℍ} (hz : z ∈ L.carrier)
    (hne : z.re ≠ 0) : Nonempty (IdealApproach L z) := by
  rcases carrier_vertical_or_circle L with ⟨a, ha⟩ | ⟨a, R, hR, hL⟩
  · exact vertical_approach ha hz hne
  · exact circle_approach hR hL hz hne

end Bolza.PaperSkeleton.BersDraft.HighSystoleGeometryBetaIdealApproach
