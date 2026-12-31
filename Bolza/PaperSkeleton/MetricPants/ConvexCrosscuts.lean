/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.Straightening.CrosscutBridge
public import Mathlib.Analysis.Convex.GaugeRescale

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.MetricPants.ConvexCrosscuts

open Set Metric Topology Bornology
open Straightening.CrosscutBridge Straightening.CrosscutSeparation
open scoped Pointwise

private theorem opposite_normalized {a b : ℂ} (hb : b ≠ 0) (h : 0 ∈ openSegment ℝ a b) :
    (‖a‖⁻¹ : ℝ) • a = -((‖b‖⁻¹ : ℝ) • b) := by
  rw [openSegment_eq_image] at h
  obtain ⟨t, ht, he⟩ := h
  let r := t / (1 - t)
  have hr : 0 < r := div_pos ht.1 (sub_pos.mpr ht.2)
  have hab : a = -(r • b) := by
    have hz : (1 - t) • a = -(t • b) := eq_neg_of_add_eq_zero_left he
    calc
      a = ((1 - t)⁻¹ : ℝ) • ((1 - t) • a) := by rw [smul_smul]; simp [(sub_pos.mpr ht.2).ne']
      _ = -(r • b) := by rw [hz, smul_neg, smul_smul]; simp [r, div_eq_mul_inv, mul_comm]
  have hb' : ‖b‖ ≠ 0 := norm_ne_zero_iff.mpr hb
  calc
    (‖a‖⁻¹ : ℝ) • a = -(((r * ‖b‖)⁻¹ * r : ℝ) • b) := by
      rw [hab, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos hr, smul_neg, smul_smul]
    _ = -((‖b‖⁻¹ : ℝ) • b) := by
      rw [show ((r * ‖b‖)⁻¹ * r : ℝ) = ‖b‖⁻¹ by field_simp [hr.ne', hb']]

private theorem disk_crosscut (e : ℂ ≃ₜ ℂ) (F : C(unitInterval, ℂ)) {Ω : Set ℂ}
    (eΩ : e '' Ω = ball 0 1) (hF : Function.Injective F)
    (hFin : ∀ t ∈ Ioo (0 : unitInterval) 1, F t ∈ Ω)
    (hnorm : ‖e (F 1)‖ = 1) (hneg : e (F 0) = -e (F 1)) :
    let A : C(unitInterval, ℂ) := ⟨fun t => e (F t), e.continuous.comp F.continuous⟩
    Path.IsCrosscut (⟨A, hneg, rfl⟩ : Path (-e (F 1)) (e (F 1))) (ball (0 : ℂ) 1) := by
  dsimp only
  apply crosscut_of_compactified hnorm _ hneg rfl (e.injective.comp hF).injOn
  intro t ht ht'
  have hlt : t ∈ Ioo (0 : unitInterval) 1 := ⟨
    lt_of_le_of_ne (show (0 : unitInterval) ≤ t from t.property.1) ht.symm,
    lt_of_le_of_ne (show t ≤ (1 : unitInterval) from t.property.2) ht'⟩
  apply mem_ball_zero_iff.mp
  rw [← eΩ]
  exact mem_image_of_mem _ (hFin t hlt)

private theorem centered_crossing {Ω : Set ℂ} (ho : IsOpen Ω) (hc : Convex ℝ Ω)
    (hb : IsBounded Ω) (h₀ : (0 : ℂ) ∈ Ω) (F G : C(unitInterval, ℂ))
    (hFi : Function.Injective F) (hGi : Function.Injective G)
    (hFin : ∀ t ∈ Ioo (0 : unitInterval) 1, F t ∈ Ω)
    (hGin : ∀ t ∈ Ioo (0 : unitInterval) 1, G t ∈ Ω)
    (hF₀ : F 0 ∈ frontier Ω) (hF₁ : F 1 ∈ frontier Ω)
    (hG₀ : G 0 ∈ frontier Ω) (hG₁ : G 1 ∈ frontier Ω)
    (hFseg : 0 ∈ openSegment ℝ (F 0) (F 1)) (hGseg : 0 ∈ openSegment ℝ (G 0) (G 1))
    (h₁ : G 1 ≠ F 1) (h₂ : G 1 ≠ F 0) : (range F ∩ range G).Nonempty := by
  let B := ball (0 : ℂ) 1
  have hΩ : Ω ∈ nhds 0 := ho.mem_nhds h₀
  have hB : B ∈ nhds 0 := isOpen_ball.mem_nhds (mem_ball_self zero_lt_one)
  have hbΩ := NormedSpace.isVonNBounded_of_isBounded ℝ hb
  have hbB := NormedSpace.isVonNBounded_ball ℝ ℂ 1
  let e := gaugeRescaleHomeomorph Ω B hc hΩ hbΩ (convex_ball _ _) hB hbB
  have heΩ : e '' Ω = ball 0 1 := by
    have h := image_gaugeRescaleHomeomorph_interior hc hΩ hbΩ (convex_ball (0 : ℂ) 1) hB hbB
    rw [ho.interior_eq, isOpen_ball.interior_eq] at h
    exact h
  have hrad {p : ℂ} (hp : p ∈ frontier Ω) : e p = (‖p‖⁻¹ : ℝ) • p := by
    change (gauge Ω p / gauge B p) • p = _
    rw [(gauge_eq_one_iff_mem_frontier hc hΩ).mpr hp, gauge_unit_ball, one_div]
  have hpnz {p : ℂ} (hp : p ∈ frontier Ω) : p ≠ 0 := by
    rintro rfl
    exact hp.2 (ho.interior_eq.symm ▸ h₀)
  have hnorm {p : ℂ} (hp : p ∈ frontier Ω) : ‖e p‖ = 1 := by
    rw [hrad hp, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hpnz hp))]
  have hFneg : e (F 0) = -e (F 1) := by
    rw [hrad hF₀, hrad hF₁]
    exact opposite_normalized (hpnz hF₁) hFseg
  have hGneg : e (G 0) = -e (G 1) := by
    rw [hrad hG₀, hrad hG₁]
    exact opposite_normalized (hpnz hG₁) hGseg
  let F' : C(unitInterval, ℂ) := ⟨fun t => e (F t), e.continuous.comp F.continuous⟩
  let G' : C(unitInterval, ℂ) := ⟨fun t => e (G t), e.continuous.comp G.continuous⟩
  let α : Path (-e (F 1)) (e (F 1)) := ⟨F', hFneg, rfl⟩
  let β : Path (-e (G 1)) (e (G 1)) := ⟨G', hGneg, rfl⟩
  have ha : α.IsCrosscut (ball 0 1) := disk_crosscut e F heΩ hFi hFin (hnorm hF₁) hFneg
  have hb' : β.IsCrosscut (ball 0 1) := disk_crosscut e G heΩ hGi hGin (hnorm hG₁) hGneg
  obtain ⟨p, ⟨s, hs⟩, ⟨t, ht⟩⟩ := crosscuts_intersect α β ha hb' (hnorm hF₁) (hnorm hG₁)
    (fun he => h₁ (e.injective he)) (fun he => h₂ (e.injective (he.trans hFneg.symm)))
  exact ⟨F s, mem_range_self s, ⟨t, e.injective (ht.trans hs.symm)⟩⟩

/-- Proper arcs in a convex open plane domain intersect when the open
segments between their respective endpoints intersect. The bounded domain
used for radial transport contains both whole arcs. -/
theorem convex_crosscuts_intersect {Ω : Set ℂ} (ho : IsOpen Ω) (hc : Convex ℝ Ω)
    (F G : C(unitInterval, ℂ)) (hFi : Function.Injective F) (hGi : Function.Injective G)
    (hFin : ∀ t ∈ Ioo (0 : unitInterval) 1, F t ∈ Ω)
    (hGin : ∀ t ∈ Ioo (0 : unitInterval) 1, G t ∈ Ω)
    (hF₀ : F 0 ∈ frontier Ω) (hF₁ : F 1 ∈ frontier Ω)
    (hG₀ : G 0 ∈ frontier Ω) (hG₁ : G 1 ∈ frontier Ω)
    (h₁ : G 1 ≠ F 1) (h₂ : G 1 ≠ F 0) (w : ℂ) (hw : w ∈ Ω)
    (hFseg : w ∈ openSegment ℝ (F 0) (F 1)) (hGseg : w ∈ openSegment ℝ (G 0) (G 1)) :
    (range F ∩ range G).Nonempty := by
  let e : ℂ ≃ₜ ℂ := Homeomorph.addLeft (-w)
  let U := e '' Ω
  have hUo : IsOpen U := e.isOpenMap _ ho
  have hUc : Convex ℝ U := by
    change Convex ℝ ((-w +ᵥ Ω) : Set ℂ)
    exact hc.vadd (-w)
  let F' : C(unitInterval, ℂ) := ⟨fun t => e (F t), e.continuous.comp F.continuous⟩
  let G' : C(unitInterval, ℂ) := ⟨fun t => e (G t), e.continuous.comp G.continuous⟩
  have hcompact : IsCompact (range F' ∪ range G') :=
    (isCompact_range F'.continuous).union (isCompact_range G'.continuous)
  obtain ⟨R, hR, hball⟩ := hcompact.isBounded.subset_ball_lt 0 (0 : ℂ)
  let W := U ∩ ball 0 R
  have hW (p : ℂ) (hp : p ∈ frontier Ω) (hb : e p ∈ ball 0 R) : e p ∈ frontier W := by
    have he : e p ∈ frontier U := by rw [← e.image_frontier]; exact mem_image_of_mem e hp
    refine ⟨isOpen_ball.closure_inter ⟨he.1, hb⟩, ?_⟩
    intro hz
    exact he.2 (interior_mono inter_subset_left hz)
  have hzero : (0 : ℂ) ∈ W := ⟨⟨w, hw, neg_add_cancel w⟩, mem_ball_self hR⟩
  have hF' : ∀ t, F' t ∈ ball (0 : ℂ) R := fun t => hball (Or.inl (mem_range_self t))
  have hG' : ∀ t, G' t ∈ ball (0 : ℂ) R := fun t => hball (Or.inr (mem_range_self t))
  have translated_segment {a b : ℂ} (h : w ∈ openSegment ℝ a b) :
      0 ∈ openSegment ℝ (e a) (e b) := by
    change 0 ∈ openSegment ℝ (-w + a) (-w + b)
    simpa only [neg_add_cancel] using (mem_openSegment_translate ℝ (-w)).2 h
  obtain ⟨p, ⟨s, hs⟩, ⟨t, ht⟩⟩ := centered_crossing (hUo.inter isOpen_ball)
    (hUc.inter (convex_ball _ _)) (isBounded_ball.subset inter_subset_right) hzero F' G'
    (e.injective.comp hFi) (e.injective.comp hGi)
    (fun t ht => ⟨mem_image_of_mem e (hFin t ht), hF' t⟩)
    (fun t ht => ⟨mem_image_of_mem e (hGin t ht), hG' t⟩)
    (hW _ hF₀ (hF' 0)) (hW _ hF₁ (hF' 1)) (hW _ hG₀ (hG' 0)) (hW _ hG₁ (hG' 1))
    (translated_segment hFseg) (translated_segment hGseg)
    (fun he => h₁ (e.injective he)) (fun he => h₂ (e.injective he))
  exact ⟨F s, mem_range_self s, ⟨t, e.injective (ht.trans hs.symm)⟩⟩

end Bolza.PaperSkeleton.MetricPants.ConvexCrosscuts
