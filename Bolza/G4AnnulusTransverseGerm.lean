/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.G4TorusSidesLocalStraightening
import all Bolza.G4AnnulusFiniteCrosscut
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.G4AnnulusTransverseGerm

open Set Metric Topology PaperSkeleton.Model
open G4TorusSidesLocalStraightening (exists_local_straight_chart)
open G4AnnulusFiniteCrosscut (height height_right height_segment)

private theorem normal_height {a b : ℂ} (hne : a ≠ b) :
    height a b ((b - a) * Complex.I) = 1 := by
  change (((b - a)⁻¹ * ((b - a) * Complex.I))).im = 1
  rw [← mul_assoc, inv_mul_cancel₀ (sub_ne_zero.mpr hne.symm), one_mul, Complex.I_im]

private theorem chord_height {a b : ℂ} (hne : a ≠ b)
    {w : ℂ} (hw : w ∈ range (Path.segment a b)) :
    height a b w = height a b a := by
  obtain ⟨t, rfl⟩ := hw
  rw [height_segment, height_right hne, sub_self, mul_zero, add_zero]

private theorem scaled_normal_in_ball (z n : ℂ) {r : ℝ} (hr : 0 < r)
    (t : unitInterval) :
    z + ((r / (‖n‖ + 1)) * (t.val - 1 / 2)) • n ∈ ball z r := by
  have hden : 0 < ‖n‖ + 1 := add_pos_of_nonneg_of_pos (norm_nonneg _) zero_lt_one
  have hs : 0 < r / (‖n‖ + 1) := div_pos hr hden
  have ht : |t.val - 1 / 2| ≤ 1 := by
    rw [abs_le]
    exact ⟨by linarith [t.property.1], by linarith [t.property.2]⟩
  have hc : (r / (‖n‖ + 1)) * ‖n‖ < r := by
    rw [div_mul_eq_mul_div]
    exact (div_lt_iff₀ hden).mpr (by nlinarith only [hr])
  rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_mul,
    abs_of_pos hs]
  exact (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hs.le ht)
    (norm_nonneg n)).trans_lt hc

/-- Choose a short transverse arc through an actual point of the
moving trace. Its interior mark is its only meeting with that trace,
and it lies in the prescribed open neighborhood. -/
theorem exists_transverse_trace_arc {X : Surface} {x z : X.carrier}
    (p : Path x x) (hp : InjOn p {t : unitInterval | (t : ℝ) < 1}) (hz : z ∈ range p)
    {O : Set X.carrier} (hO : IsOpen O) (hzO : z ∈ O) :
    ∃ (a b : X.carrier) (s : Path a b) (m : unitInterval),
      Function.Injective s ∧ range s ⊆ O ∧ m ∈ Ioo (0 : unitInterval) 1 ∧
      s m = z ∧ ∀ t, s t ∈ range p ↔ t = m := by
  obtain ⟨W, f, u, v, _, hzW, hf, _, _, _, huv, htrace⟩ :=
    exists_local_straight_chart p hp hz
  let zW : W := ⟨z, hzW⟩
  let U := (Subtype.val : W → X.carrier) ⁻¹' O
  have hU : IsOpen U := hO.preimage continuous_subtypeVal
  have hfz : f zW ∈ f '' U := mem_image_of_mem f (show zW ∈ U from hzO)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp ((hf.isOpenMap _ hU).mem_nhds hfz)
  let n := (v - u) * Complex.I
  let k := r / (‖n‖ + 1)
  have hk : 0 < k := div_pos hr (add_pos_of_nonneg_of_pos (norm_nonneg _) zero_lt_one)
  let w (t : unitInterval) := f zW + (k * (t.val - 1 / 2)) • n
  have hw (t : unitInterval) : w t ∈ f '' U := hball (scaled_normal_in_ball (f zW) n hr t)
  let E := hf.isEmbedding.toHomeomorph
  let q (t : unitInterval) : W := E.symm ⟨w t, image_subset_range f U (hw t)⟩
  have hcoord (t : unitInterval) : f (q t) = w t :=
    congrArg (fun y : range f => y.val) (E.apply_symm_apply ⟨w t, image_subset_range f U (hw t)⟩)
  have hwc : Continuous w := continuous_const.add ((continuous_const.mul
    (continuous_subtypeVal.sub continuous_const)).smul continuous_const)
  have hq : Continuous q := E.symm.continuous.comp (hwc.subtype_mk _)
  let s : Path (q 0).val (q 1).val :=
    ⟨⟨fun t => (q t).val, continuous_subtypeVal.comp hq⟩, rfl, rfl⟩
  let m : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  have hmI : m ∈ Ioo (0 : unitInterval) 1 := by
    change (0 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) < 1
    norm_num
  have hm : s m = z := by
    have he : f (q m) = f zW := (hcoord m).trans (by
      change f zW + (k * (1 / 2 - 1 / 2)) • n = f zW
      rw [sub_self, mul_zero, zero_smul, add_zero])
    exact congrArg (fun y : W => y.val) (hf.injective he)
  let ℓ := height u v
  have hℓz : ℓ (f zW) = ℓ u := chord_height huv ((htrace zW).mp hz)
  have hℓ (t : unitInterval) : ℓ (f (q t)) = ℓ u + k * (t.val - 1 / 2) := by
    rw [hcoord]
    change ℓ (f zW + (k * (t.val - 1 / 2)) • n) = _
    rw [map_add, map_smul, hℓz, show ℓ n = 1 from normal_height huv, smul_eq_mul, mul_one]
  refine ⟨_, _, s, m, ?_, ?_, hmI, hm, ?_⟩
  · intro t t' h
    have he : q t = q t' := Subtype.ext h
    have hh := congrArg (fun a : W => ℓ (f a)) he
    rw [hℓ t, hℓ t'] at hh
    have hd := mul_left_cancel₀ hk.ne' (add_left_cancel hh)
    apply Subtype.ext
    linarith only [hd]
  · rintro _ ⟨t, rfl⟩
    obtain ⟨y, hy, hyw⟩ := hw t
    have he := hf.injective (hyw.trans (hcoord t).symm)
    change (q t).val ∈ O
    rw [← he]
    exact hy
  · intro t
    constructor
    · intro ht
      have hh : ℓ (f (q t)) = ℓ u := chord_height huv ((htrace (q t)).mp ht)
      rw [hℓ] at hh
      have hk' : k * (t.val - 1 / 2) = 0 :=
        add_left_cancel (hh.trans (add_zero (ℓ u)).symm)
      exact Subtype.ext (sub_eq_zero.mp ((mul_eq_zero.mp hk').resolve_left hk.ne'))
    · rintro rfl
      rwa [hm]

end Bolza.G4AnnulusTransverseGerm
