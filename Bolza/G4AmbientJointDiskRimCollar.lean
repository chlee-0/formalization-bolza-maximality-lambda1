/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PeakTriple.SectorDisk
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.G4AmbientJointDiskRimCollar

open Set Metric TauCeti
open PeakTriple.SectorDisk (Ball MarkedDisk jordan_disk)
open PaperSkeleton.MetricPants.PlanarCrosscutExhaustion.Domain (inside)

private def radius (s t : unitInterval) : ℝ :=
  1 - (s : ℝ) / 2 * ((t : ℝ) * (1 - (t : ℝ)))

private theorem radius_pos_le_one (s t : unitInterval) :
    0 < radius s t ∧ radius s t ≤ 1 := by
  have ha : 0 ≤ (s : ℝ) / 2 := div_nonneg s.property.1 (by linarith)
  have hb : 0 ≤ 1 - (t : ℝ) := sub_nonneg.mpr t.property.2
  have ht : (t : ℝ) * (1 - (t : ℝ)) ≤ 1 :=
    (mul_le_mul_of_nonneg_left (sub_le_self 1 t.property.1) t.property.1).trans
      (by simpa only [mul_one] using t.property.2)
  have hl := mul_le_mul_of_nonneg_left ht ha
  have hg := mul_nonneg ha (mul_nonneg t.property.1 hb)
  unfold radius
  constructor <;> linarith [s.property.2]

private theorem radius_lt_one {s t : unitInterval} (hs : 0 < s)
    (ht : t ∈ Ioo (0 : unitInterval) 1) : radius s t < 1 := by
  have hs' : 0 < (s : ℝ) := hs
  have ht₀ : 0 < (t : ℝ) := ht.1
  have ht₁ : (t : ℝ) < 1 := ht.2
  exact sub_lt_self 1 (mul_pos (half_pos hs') (mul_pos ht₀ (sub_pos.mpr ht₁)))

private def rimPoint {J : Set ℂ} (D : MarkedDisk (filledHull J) J)
    {x y : ℂ} (a : Path x y) (ha : range a ⊆ J) (t : unitInterval) : filledHull J :=
  ⟨a t, D.rim_subset (ha (mem_range_self t))⟩

private theorem chart_norm {J : Set ℂ} (D : MarkedDisk (filledHull J) J)
    {x y : ℂ} (a : Path x y) (ha : range a ⊆ J) (t : unitInterval) :
    ‖(D.chart (rimPoint D a ha t)).val‖ = 1 :=
  mem_sphere_zero_iff_norm.mp ((D.boundary _).mpr (ha (mem_range_self t)))

private def push {J : Set ℂ} (D : MarkedDisk (filledHull J) J)
    {x y : ℂ} (a : Path x y) (ha : range a ⊆ J)
    (w : unitInterval × unitInterval) : Ball :=
  ⟨radius w.1 w.2 • (D.chart (rimPoint D a ha w.2)).val, by
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs,
      abs_of_pos (radius_pos_le_one w.1 w.2).1, chart_norm D a ha w.2, mul_one]
    exact (radius_pos_le_one w.1 w.2).2⟩

private theorem push_continuous {J : Set ℂ} (D : MarkedDisk (filledHull J) J)
    {x y : ℂ} (a : Path x y) (ha : range a ⊆ J) : Continuous (push D a ha) := by
  have hs : Continuous (fun w : unitInterval × unitInterval => (w.1 : ℝ)) :=
    continuous_subtypeVal.comp continuous_fst
  have ht : Continuous (fun w : unitInterval × unitInterval => (w.2 : ℝ)) :=
    continuous_subtypeVal.comp continuous_snd
  have hr : Continuous (fun w : unitInterval × unitInterval => radius w.1 w.2) :=
    continuous_const.sub ((hs.div_const 2).mul (ht.mul (continuous_const.sub ht)))
  have hu : Continuous (rimPoint D a ha) := a.continuous.subtype_mk _
  exact (hr.smul (continuous_subtypeVal.comp (D.chart.continuous.comp
    (hu.comp continuous_snd)))).subtype_mk _

private theorem push_eq_chart {J : Set ℂ} (D : MarkedDisk (filledHull J) J)
    {x y : ℂ} (a : Path x y) (ha : range a ⊆ J) (s t : unitInterval)
    (h : radius s t = 1) : push D a ha (s, t) = D.chart (rimPoint D a ha t) := by
  apply Subtype.ext
  change radius s t • (D.chart (rimPoint D a ha t)).val = _
  rw [h, one_smul]

private theorem push_injective {J : Set ℂ} (D : MarkedDisk (filledHull J) J)
    {x y : ℂ} (a : Path x y) (ha : range a ⊆ J) (hi : Function.Injective a)
    (s : unitInterval) : Function.Injective (fun t => push D a ha (s, t)) := by
  intro t u h
  have he : radius s t • (D.chart (rimPoint D a ha t)).val =
      radius s u • (D.chart (rimPoint D a ha u)).val := congrArg Subtype.val h
  have hn := congrArg (fun z : ℂ => ‖z‖) he
  simp only [norm_smul, Real.norm_eq_abs, abs_of_pos (radius_pos_le_one s t).1,
    abs_of_pos (radius_pos_le_one s u).1, chart_norm D a ha, mul_one] at hn
  rw [← hn] at he
  have hcancel := congrArg (fun z : ℂ => (radius s t)⁻¹ • z) he
  simp only [smul_smul, inv_mul_cancel₀ (radius_pos_le_one s t).1.ne', one_smul] at hcancel
  exact hi (congrArg Subtype.val (D.chart.injective (Subtype.ext hcancel)))

private theorem exists_positive_in_open {V : Set unitInterval}
    (hV : IsOpen V) (h₀ : (0 : unitInterval) ∈ V) :
    ∃ s : unitInterval, 0 < s ∧ s ∈ V := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hV 0 h₀
  let d : ℝ := min (1 / 2) (ε / 2)
  have hd : 0 < d := lt_min (by linarith) (half_pos hε)
  have hd₁ : d ≤ 1 := (min_le_left _ _).trans (by linarith)
  let s : unitInterval := ⟨d, hd.le, hd₁⟩
  refine ⟨s, hd, hball ?_⟩
  change dist d (0 : ℝ) < ε
  rw [Real.dist_eq, sub_zero, abs_of_pos hd]
  exact (min_le_right _ _).trans_lt (half_lt_self hε)

/-- Push a marked rim subarc into its Jordan sector within the same
open window. The two chosen arm points stay fixed, so neighboring
sectors can use the identical endpoints. -/
theorem exists_collar_crosscut {J W : Set ℂ} (hJ : IsJordanCurve J) (hW : IsOpen W)
    {x y : ℂ} (a : Path x y) (hi : Function.Injective a)
    (ha : range a ⊆ J) (haW : range a ⊆ W) :
    ∃ p : Path x y, p.IsCrosscut (inside J) ∧ range p ⊆ W := by
  obtain ⟨D⟩ := jordan_disk hJ
  let g : unitInterval × unitInterval → ℂ := Subtype.val ∘ D.chart.symm ∘ push D a ha
  have hg : Continuous g := continuous_subtypeVal.comp
    (D.chart.symm.continuous.comp (push_continuous D a ha))
  have hpoint (s t : unitInterval) (hr : radius s t = 1) : g (s, t) = a t := by
    change (D.chart.symm (push D a ha (s, t))).val = a t
    rw [push_eq_chart D a ha s t hr, D.chart.symm_apply_apply] <;> rfl
  have hbase : ({0} : Set unitInterval) ×ˢ (univ : Set unitInterval) ⊆ g ⁻¹' W := by
    rintro ⟨s, t⟩ ⟨hs, _⟩
    have hs₀ : s = 0 := hs
    subst s
    change g (0, t) ∈ W
    rw [hpoint 0 t (by simp [radius])]
    exact haW (mem_range_self t)
  obtain ⟨V, T, hV, _, hV₀, hT, hrect⟩ := generalized_tube_lemma
    isCompact_singleton isCompact_univ (hW.preimage hg) hbase
  obtain ⟨s, hs, hsV⟩ := exists_positive_in_open hV (hV₀ (mem_singleton _))
  let p : Path x y :=
    { toFun := fun t => g (s, t)
      continuous_toFun := hg.comp (continuous_const.prodMk continuous_id)
      source' := (hpoint s 0 (by simp [radius])).trans a.source
      target' := (hpoint s 1 (by simp [radius])).trans a.target }
  refine ⟨p, ?_, ?_⟩
  · have hf : frontier (inside J) = J := hJ.frontier_filledHull_sdiff
    rw [Path.isCrosscut_def, hf]
    refine ⟨?_, ha a.source_mem_range, ha a.target_mem_range, ?_⟩
    · intro t u h
      change g (s, t) = g (s, u) at h
      have he : D.chart.symm (push D a ha (s, t)) =
          D.chart.symm (push D a ha (s, u)) := Subtype.ext h
      exact push_injective D a ha hi s (D.chart.symm.injective he)
    · intro t ht
      let z := D.chart.symm (push D a ha (s, t))
      change z.val ∈ filledHull J \ J
      refine ⟨z.property, fun h => ?_⟩
      have hh := mem_sphere_zero_iff_norm.mp ((D.boundary z).mpr h)
      have he : D.chart z = push D a ha (s, t) := D.chart.apply_symm_apply _
      rw [he] at hh
      change ‖radius s t • (D.chart (rimPoint D a ha t)).val‖ = 1 at hh
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (radius_pos_le_one s t).1,
        chart_norm D a ha t, mul_one] at hh
      exact (radius_lt_one hs ht).ne hh
  · rintro _ ⟨t, rfl⟩
    exact hrect ⟨hsV, hT (mem_univ t)⟩

end Bolza.G4AmbientJointDiskRimCollar
