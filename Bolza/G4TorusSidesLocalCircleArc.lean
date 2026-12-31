/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PeakMarkedChart.PeriodCircle
import Mathlib.Topology.Covering.AddCircle
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.G4TorusSidesLocalCircleArc

open Set Metric Topology

private def parameter (s r : ℝ) (t : unitInterval) : ℝ :=
  s - r + (2 * r) * (t : ℝ)

private theorem parameter_mem {s r : ℝ} (hr : 0 < r) (t : unitInterval) :
    parameter s r t ∈ Icc (s - r) (s + r) := by
  have hp : 0 < 2 * r := by linarith
  have h₀ := mul_nonneg hp.le t.property.1
  have h₁ := mul_le_mul_of_nonneg_left t.property.2 hp.le
  change s - r ≤ s - r + (2 * r) * (t : ℝ) ∧ s - r + (2 * r) * (t : ℝ) ≤ s + r
  exact ⟨by linarith, by linarith⟩

private theorem parameter_hits {s r v : ℝ} (hr : 0 < r) (hv : v ∈ Icc (s - r) (s + r)) :
    ∃ t : unitInterval, parameter s r t = v := by
  have hp : 0 < 2 * r := by linarith
  let t : unitInterval := ⟨(v - (s - r)) / (2 * r), div_nonneg (sub_nonneg.mpr hv.1) hp.le,
    (div_le_one hp).mpr (by linarith [hv.2])⟩
  refine ⟨t, ?_⟩
  change s - r + (2 * r) * ((v - (s - r)) / (2 * r)) = v
  rw [mul_comm (2 * r), div_mul_cancel₀ _ hp.ne']
  linarith

private theorem parameter_injective {s r : ℝ} (hr : 0 < r) (hw : 2 * r < 1) :
    Function.Injective (fun t : unitInterval => (parameter s r t : UnitAddCircle)) := by
  intro t u h
  have hm (v : unitInterval) : parameter s r v ∈ Ico (s - r) (s - r + 1) :=
    ⟨(parameter_mem hr v).1, (parameter_mem hr v).2.trans_lt (by linarith)⟩
  have he := (AddCircle.coe_eq_coe_iff_of_mem_Ico (p := (1 : ℝ)) (hm t) (hm u)).mp h
  have hn : 2 * r ≠ 0 := by linarith
  apply Subtype.ext
  exact mul_left_cancel₀ hn (add_left_cancel (show
    s - r + (2 * r) * (t : ℝ) = s - r + (2 * r) * (u : ℝ) from he))

/-- A small embedded arc in the chart contains every point of the trace
in some ambient open neighborhood of the selected trace point. -/
theorem exists_local_trace_path {Y : Type*} [MetricSpace Y] (g : C(UnitAddCircle, Y))
    (hg : Function.Injective g) (θ : UnitAddCircle) {U : Set Y} (hU : IsOpen U) (hθ : g θ ∈ U) :
    ∃ (a b : Y) (p : Path a b) (u : unitInterval) (V : Set Y),
      u ∈ Ioo (0 : unitInterval) 1 ∧ p u = g θ ∧ Function.Injective p ∧
      range p ⊆ U ∧ range p ⊆ range g ∧ IsOpen V ∧ g θ ∈ V ∧
      V ∩ range g ⊆ range p := by
  obtain ⟨s, rfl⟩ := QuotientAddGroup.mk_surjective θ
  let k : ℝ → UnitAddCircle := fun v => (v : UnitAddCircle)
  have hk : Continuous k := AddCircle.continuous_mk' 1
  have hop : IsOpen ((g ∘ k) ⁻¹' U) := hU.preimage (g.continuous.comp hk)
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (hop.mem_nhds (show s ∈ (g ∘ k) ⁻¹' U from hθ))
  let r := min (1 / 4 : ℝ) (δ / 2)
  have hr : 0 < r := lt_min (by norm_num) (half_pos hδ)
  have hrδ : r < δ := (min_le_right _ _).trans_lt (half_lt_self hδ)
  have hrw : 2 * r < 1 := by linarith [min_le_left (1 / 4 : ℝ) (δ / 2)]
  let f : unitInterval → Y := fun t => g (k (parameter s r t))
  have hparam : Continuous (parameter s r) :=
    continuous_const.add (continuous_const.mul continuous_subtypeVal)
  let p : Path (f 0) (f 1) := {
    toFun := f
    continuous_toFun := g.continuous.comp (hk.comp hparam)
    source' := rfl
    target' := rfl }
  let u : unitInterval := ⟨1 / 2, by constructor <;> norm_num⟩
  have hu : u ∈ Ioo (0 : unitInterval) 1 := by
    change (0 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) < 1
    norm_num
  have hpu : p u = g (k s) := by
    change g (k (s - r + (2 * r) * (1 / 2))) = g (k s)
    exact congrArg (g ∘ k) (by ring)
  have hsU : range p ⊆ U := by
    rintro _ ⟨t, rfl⟩
    change parameter s r t ∈ (g ∘ k) ⁻¹' U
    apply hball
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    have ht := parameter_mem (s := s) hr t
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  let J : Set UnitAddCircle := k '' Ioo (s - r) (s + r)
  have hJ : IsOpen J := (AddCircle.isCoveringMap_coe (1 : ℝ)).isOpenMap _ isOpen_Ioo
  have hc : k s ∈ J := ⟨s, ⟨by linarith, by linarith⟩, rfl⟩
  letI positiveCirclePeriod : Fact (0 < (1 : ℝ)) := ⟨one_pos⟩
  let V := (g '' Jᶜ)ᶜ
  have hV : IsOpen V := (hJ.isClosed_compl.isCompact.image g.continuous).isClosed.isOpen_compl
  have hv₀ : g (k s) ∈ V := by
    rintro ⟨v, hv, he⟩
    exact hv ((hg he).symm ▸ hc)
  refine ⟨f 0, f 1, p, u, V, hu, hpu, hg.comp (parameter_injective hr hrw), hsU,
    ?_, hV, hv₀, ?_⟩
  · rintro _ ⟨t, rfl⟩
    exact mem_range_self (k (parameter s r t))
  · rintro z ⟨hz, ⟨v, rfl⟩⟩
    have hv : v ∈ J := by
      by_contra h
      exact hz (mem_image_of_mem g (show v ∈ Jᶜ from h))
    obtain ⟨w, hw, rfl⟩ := hv
    obtain ⟨t, ht⟩ := parameter_hits hr ⟨hw.1.le, hw.2.le⟩
    exact ⟨t, congrArg (g ∘ k) ht⟩

end Bolza.G4TorusSidesLocalCircleArc
