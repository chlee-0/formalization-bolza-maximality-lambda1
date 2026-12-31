/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PeakMarkedChart.HandleCircleLift
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PeakMarkedChart.HandleCircle

open Set Topology Function
open TorusOneHoledCircleDegree (eq_of_circle_eq)
open ThinPartFermiQuotient (circle_eq_iff)
open scoped unitInterval

local instance positiveUnitPeriod : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

private theorem opposite_cover (a b : ℝ) (θ : UnitAddCircle) :
    θ ∈ (fun x : ℝ => (x : UnitAddCircle)) '' Icc a b ∨
      θ ∈ (fun x : ℝ => (x : UnitAddCircle)) '' Icc b (a + 1) := by
  let d := AddCircle.equivIco (1 : ℝ) a θ
  by_cases h : d.val ≤ b
  · exact Or.inl ⟨d.val, ⟨d.property.1, h⟩, AddCircle.coe_equivIco⟩
  · exact Or.inr ⟨d.val, ⟨(lt_of_not_ge h).le, d.property.2.le⟩, AddCircle.coe_equivIco⟩

private theorem opposite_endpoints {a b x y : ℝ} (hx : x ∈ Icc a b)
    (hy : y ∈ Icc b (a + 1)) (he : (x : UnitAddCircle) = (y : UnitAddCircle)) :
    (x = b ∧ y = b) ∨ (x = a ∧ y = a + 1) := by
  have hxy : x ≤ y := hx.2.trans hy.1
  have hle : y - x ≤ 1 := by linarith only [hy.2, hx.1]
  rcases hle.lt_or_eq with h | h
  · have hd : |x - y| < 1 := by rw [abs_of_nonpos (sub_nonpos.mpr hxy)]; linarith
    have h' := eq_of_circle_eq he hd
    have hxb : x = b := le_antisymm hx.2 (h'.symm ▸ hy.1)
    exact Or.inl ⟨hxb, h'.symm.trans hxb⟩
  · exact Or.inr ⟨by linarith only [h, hy.2, hx.1], by linarith only [h, hy.2, hx.1]⟩

/-- The other interval in each circle fibre of the overlap rectangle.
The two endpoints are kept in the order of the continuous real lift. -/
def complement (F : C(unitInterval × unitInterval, ℝ)) :
    C(unitInterval × unitInterval, UnitAddCircle) :=
  ⟨fun w => ((max (F (w.1, 0)) (F (w.1, 1)) +
      (min (F (w.1, 0)) (F (w.1, 1)) + 1 - max (F (w.1, 0)) (F (w.1, 1))) * w.2.val : ℝ) :
      UnitAddCircle),
    (AddCircle.continuous_mk' (1 : ℝ)).comp (by
      have h₀ : Continuous (fun w : unitInterval × unitInterval => F (w.1, 0)) :=
        F.continuous.comp (continuous_fst.prodMk continuous_const)
      have h₁ : Continuous (fun w : unitInterval × unitInterval => F (w.1, 1)) :=
        F.continuous.comp (continuous_fst.prodMk continuous_const)
      exact (h₀.max h₁).add ((((h₀.min h₁).add continuous_const).sub (h₀.max h₁)).mul
        (continuous_subtypeVal.comp continuous_snd)))⟩

private theorem linear_range {a b : ℝ} (h : a < b) :
    range (fun t : unitInterval => a + (b - a) * t.val) = Icc a b := by
  ext x
  constructor
  · rintro ⟨t, rfl⟩
    have hd := (sub_pos.mpr h).le
    have h₀ := mul_nonneg hd t.property.1
    have h₁ := mul_le_mul_of_nonneg_left t.property.2 hd
    exact ⟨by linarith, by linarith⟩
  · intro hx
    have hd := sub_pos.mpr h
    refine ⟨⟨(x - a) / (b - a),
      div_nonneg (sub_nonneg.mpr hx.1) hd.le, (div_le_iff₀ hd).mpr (by linarith [hx.2])⟩, ?_⟩
    change a + (b - a) * ((x - a) / (b - a)) = x
    rw [mul_div_cancel₀ _ hd.ne']
    ring

/-- Exact fibres of the complementary rectangle in a closed cylinder.
It covers the rest of the band and meets the overlap at just the two
attachment intervals on each circle. -/
theorem complement_fibres (f : C(unitInterval × unitInterval, UnitAddCircle))
    (F : C(unitInterval × unitInterval, ℝ))
    (hF : ∀ w, (F w : UnitAddCircle) = f w)
    (hf : ∀ s : unitInterval, Injective fun t : unitInterval => f (s, t))
    (s : unitInterval) :
    (Injective fun t : unitInterval => complement F (s, t)) ∧
    (∀ θ, (∃ t, f (s, t) = θ) ∨ ∃ t, complement F (s, t) = θ) ∧
    (∀ t, (∃ u, complement F (s, t) = f (s, u)) ↔ t = 0 ∨ t = 1) := by
  let a := min (F (s, 0)) (F (s, 1))
  let b := max (F (s, 0)) (F (s, 1))
  let g : C(unitInterval, ℝ) :=
    ⟨fun t => F (s, t), F.continuous.comp (continuous_const.prodMk continuous_id)⟩
  have hg : Injective fun t => (g t : UnitAddCircle) := by
    intro t u he
    exact hf s ((hF (s, t)).symm.trans (he.trans (hF (s, u))))
  obtain ⟨hr, hab, hb⟩ := HandleCircleLift.fibre_image g hg
  change range g = Icc a b at hr
  change a < b at hab
  change b < a + 1 at hb
  let h : unitInterval → ℝ := fun t => b + (a + 1 - b) * t.val
  have hh : range h = Icc b (a + 1) := linear_range hb
  have hi (t : unitInterval) : h t ∈ Icc b (a + 1) := hh ▸ mem_range_self t
  have hf' (t : unitInterval) : (g t : UnitAddCircle) = f (s, t) := hF (s, t)
  have hc' (t : unitInterval) : (h t : UnitAddCircle) = complement F (s, t) := rfl
  have hi' : Injective h := by
    intro t u he
    change b + (a + 1 - b) * t.val = b + (a + 1 - b) * u.val at he
    apply Subtype.ext
    exact mul_left_cancel₀ (sub_pos.mpr hb).ne' (add_left_cancel he)
  have h0 : h 0 = b := by change b + (a + 1 - b) * 0 = b; ring
  have h1 : h 1 = a + 1 := by change b + (a + 1 - b) * 1 = a + 1; ring
  refine ⟨?_, ?_, ?_⟩
  · intro t u he
    apply hi'
    apply eq_of_circle_eq ((hc' t).trans (he.trans (hc' u).symm))
    exact abs_lt.mpr ⟨by linarith [(hi t).1, (hi u).2], by linarith [(hi t).2, (hi u).1]⟩
  · intro θ
    rcases opposite_cover a b θ with ⟨x, hx, hxθ⟩ | ⟨x, hx, hxθ⟩
    · obtain ⟨t, ht⟩ : x ∈ range g := hr.symm ▸ hx
      exact Or.inl ⟨t, (hf' t).symm.trans ((congrArg (fun v : ℝ => (v : UnitAddCircle)) ht).trans hxθ)⟩
    · obtain ⟨t, ht⟩ : x ∈ range h := hh.symm ▸ hx
      exact Or.inr ⟨t, (hc' t).symm.trans ((congrArg (fun v : ℝ => (v : UnitAddCircle)) ht).trans hxθ)⟩
  · intro t
    constructor
    · rintro ⟨u, he⟩
      have hug : g u ∈ Icc a b := hr ▸ mem_range_self u
      rcases opposite_endpoints hug (hi t) ((hf' u).trans (he.symm.trans (hc' t).symm)) with he | he
      · exact Or.inl (hi' (he.2.trans h0.symm))
      · exact Or.inr (hi' (he.2.trans h1.symm))
    · rintro (rfl | rfl)
      · obtain ⟨u, hu⟩ : b ∈ range g := hr.symm ▸ (show b ∈ Icc a b from ⟨hab.le, le_rfl⟩)
        refine ⟨u, (hc' 0).symm.trans ?_⟩
        rw [h0, ← hu, hf']
      · obtain ⟨u, hu⟩ : a ∈ range g := hr.symm ▸ (show a ∈ Icc a b from ⟨le_rfl, hab.le⟩)
        refine ⟨u, (hc' 1).symm.trans ?_⟩
        rw [h1, ← hf' u, hu]
        exact ((circle_eq_iff _ _).mpr ⟨1, by rw [Int.cast_one]⟩).symm

private theorem endpoint_order (F : C(unitInterval × unitInterval, ℝ))
    (hne : ∀ s : unitInterval, F (s, 0) ≠ F (s, 1)) :
    (∀ s : unitInterval, F (s, 0) < F (s, 1)) ∨
      (∀ s : unitInterval, F (s, 1) < F (s, 0)) := by
  let d : unitInterval → ℝ := fun s => F (s, 1) - F (s, 0)
  have hd : Continuous d := (F.continuous.comp (continuous_id.prodMk continuous_const)).sub
    (F.continuous.comp (continuous_id.prodMk continuous_const))
  have hz (s : unitInterval) : d s ≠ 0 := sub_ne_zero.mpr (hne s).symm
  have no_change (s t : unitInterval) (hs : d s ≤ 0) (ht : 0 ≤ d t) : False := by
    obtain ⟨v, hv⟩ : 0 ∈ range d :=
      (isPreconnected_range hd).ordConnected.out (mem_range_self s) (mem_range_self t) ⟨hs, ht⟩
    exact hz v hv
  rcases lt_or_gt_of_ne (hz 0) with h | h
  · exact Or.inr fun s => sub_neg.mp (lt_of_not_ge fun hs => no_change 0 s h.le hs)
  · exact Or.inl fun s => sub_pos.mp (lt_of_not_ge fun hs => no_change s 0 hs h.le)

private theorem complement_zero_one (F : C(unitInterval × unitInterval, ℝ)) (s : unitInterval) :
    complement F (s, 0) = ((max (F (s, 0)) (F (s, 1)) : ℝ) : UnitAddCircle) ∧
    complement F (s, 1) = ((min (F (s, 0)) (F (s, 1)) : ℝ) : UnitAddCircle) := by
  let a := min (F (s, 0)) (F (s, 1))
  let b := max (F (s, 0)) (F (s, 1))
  change ((b + (a + 1 - b) * 0 : ℝ) : UnitAddCircle) = (b : UnitAddCircle) ∧
    ((b + (a + 1 - b) * 1 : ℝ) : UnitAddCircle) = (a : UnitAddCircle)
  constructor
  · rw [mul_zero, add_zero]
  · rw [show b + (a + 1 - b) * 1 = a + 1 by ring]
    exact ((circle_eq_iff _ _).mpr ⟨1, by rw [Int.cast_one]⟩).symm

/-- The two ends of the complementary handle match the two sides of the
overlap in one uniform order over the entire radial interval. -/
theorem complement_end_order (f : C(unitInterval × unitInterval, UnitAddCircle))
    (F : C(unitInterval × unitInterval, ℝ))
    (hF : ∀ w, (F w : UnitAddCircle) = f w)
    (hf : ∀ s : unitInterval, Injective fun t : unitInterval => f (s, t)) :
    (∀ s : unitInterval, complement F (s, 0) = f (s, 1) ∧ complement F (s, 1) = f (s, 0)) ∨
    (∀ s : unitInterval, complement F (s, 0) = f (s, 0) ∧ complement F (s, 1) = f (s, 1)) := by
  have hn (s : unitInterval) : F (s, 0) ≠ F (s, 1) := by
    intro he
    have h : f (s, 0) = f (s, 1) := by rw [← hF (s, 0), ← hF (s, 1), he]
    exact (zero_ne_one : (0 : unitInterval) ≠ 1) (hf s h)
  rcases endpoint_order F hn with h | h
  · refine Or.inl fun s => ?_
    simpa only [max_eq_right (h s).le, min_eq_left (h s).le, hF] using complement_zero_one F s
  · refine Or.inr fun s => ?_
    simpa only [max_eq_left (h s).le, min_eq_right (h s).le, hF] using complement_zero_one F s

end Bolza.PeakMarkedChart.HandleCircle
