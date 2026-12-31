/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.G4AmbientCoverCapTraceChart
public import Bolza.G4AmbientCoverCapChartAvoid
import all Bolza.G4AnnulusTransverseGerm
import all Bolza.G4AnnulusFiniteCrosscut
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.G4AmbientCoverCapLocalAccess

open Set Metric Topology PaperSkeleton.Model
open G4AmbientCoverCapAccess (Joined)
open G4AmbientCoverCapTraceChart (exists_cap_trace_chart)
open G4AmbientCoverCapChartAvoid (joined_off_trace_in_chart_ball)
open G4AnnulusFiniteCrosscut (height height_right height_segment)
open G4AnnulusTransverseGerm (normal_height scaled_normal_in_ball)

private theorem chord_height {a b w : ℂ} (hab : a ≠ b)
    (hw : w ∈ range (Path.segment a b)) : height a b w = height a b a := by
  obtain ⟨t, rfl⟩ := hw
  rw [height_segment, height_right hab, sub_self, mul_zero, add_zero]

private theorem has_off_line_point {a b : ℂ} (hab : a ≠ b) (z : ℂ)
    {r : ℝ} (hr : 0 < r) :
    ∃ w ∈ ball z r, height a b w ≠ height a b z := by
  let n := (b - a) * Complex.I
  let k := r / (‖n‖ + 1)
  let w := z + (k * ((1 : unitInterval).val - 1 / 2)) • n
  have hk : 0 < k := div_pos hr (add_pos_of_nonneg_of_pos (norm_nonneg _) zero_lt_one)
  refine ⟨w, scaled_normal_in_ball z n hr 1, ?_⟩
  change height a b (z + (k * (1 - 1 / 2)) • n) ≠ height a b z
  rw [map_add, map_smul, show height a b n = 1 from normal_height hab, smul_eq_mul, mul_one]
  have h : 0 < k * (1 - 1 / 2) := mul_pos hk (by norm_num)
  exact (lt_add_of_pos_right _ h).ne'

/-- Every allowed moving-trace point has an open neighborhood in
which it can be joined to every off-trace point, with no further
moving-trace contact. The neighborhood is inside the cap band. -/
theorem exists_local_cap_access {X : Surface} {x : X.carrier}
    (p : Path x x) (hp : InjOn p {t : unitInterval | (t : ℝ) < 1})
    {O W : Set ℂ} (hO : IsOpen O) (F : O → X.carrier) (hF : IsOpenEmbedding F)
    (hW : IsOpen W) {z : O} (hzW : z.val ∈ W) (hzP : F z ∈ range p) :
    let M := (Subtype.val : O → ℂ) '' (F ⁻¹' range p)
    ∃ N : Set ℂ, IsOpen N ∧ z.val ∈ N ∧ N ⊆ W ∧
      ∀ y ∈ N, y ∉ M → Joined ((W \ M) ∪ {z.val}) z.val y := by
  let M := (Subtype.val : O → ℂ) '' (F ⁻¹' range p)
  obtain ⟨U, g, a, b, hU, hzU, hUW, hg, hab, htrace⟩ :=
    exists_cap_trace_chart p hp hO F hF hW hzW hzP
  let zU : U := ⟨z.val, hzU⟩
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hg.isOpen_range (g zU) (mem_range_self zU)
  let D := g ⁻¹' ball (g zU) r
  let N := (Subtype.val : U → ℂ) '' D
  have hN : IsOpen N := hU.isOpenEmbedding_subtypeVal.isOpenMap _
    (isOpen_ball.preimage hg.continuous)
  have hzN : z.val ∈ N := ⟨zU, mem_ball_self hr, rfl⟩
  have hNW : N ⊆ W := by
    rintro _ ⟨u, _, rfl⟩
    exact hUW u.property
  have hzM : z.val ∈ M := ⟨z, hzP, rfl⟩
  have hzheight := chord_height hab ((htrace zU).mp hzM)
  refine ⟨N, hN, hzN, hNW, ?_⟩
  rintro _ ⟨y, hy, rfl⟩ hyM
  exact joined_off_trace_in_chart_ball hUW g hg hball (mem_ball_self hr) hy (height a b)
    (fun u hu => (chord_height hab ((htrace u).mp hu)).trans hzheight.symm)
    (has_off_line_point hab (g zU) hr) hyM

/-- The moving trace has no relative interior in a cap band. At its
points a straightening chart provides off-trace points in every
prescribed open neighborhood. -/
theorem cap_complement_dense_in_band {X : Surface} {x : X.carrier}
    (p : Path x x) (hp : InjOn p {t : unitInterval | (t : ℝ) < 1})
    {O W : Set ℂ} (hO : IsOpen O) (F : O → X.carrier) (hF : IsOpenEmbedding F)
    (hW : IsOpen W) :
    W ⊆ closure (W \ (Subtype.val : O → ℂ) '' (F ⁻¹' range p)) := by
  let M := (Subtype.val : O → ℂ) '' (F ⁻¹' range p)
  intro z hzW
  by_cases hzM : z ∈ M
  · obtain ⟨u, hu, rfl⟩ := hzM
    apply _root_.mem_closure_iff.mpr
    intro V hV huV
    obtain ⟨U, g, a, b, _, huU, hsub, hg, hab, htrace⟩ :=
      exists_cap_trace_chart p hp hO F hF (hW.inter hV) ⟨hzW, huV⟩ hu
    let uU : U := ⟨u.val, huU⟩
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hg.isOpen_range (g uU) (mem_range_self uU)
    obtain ⟨v, hv, hvh⟩ := has_off_line_point hab (g uU) hr
    obtain ⟨w, hw⟩ := hball hv
    refine ⟨w.val, (hsub w.property).2, (hsub w.property).1, ?_⟩
    intro hwM
    have huM : uU.val ∈ M := ⟨u, hu, rfl⟩
    exact hvh ((congrArg (height a b) hw).symm.trans
      ((chord_height hab ((htrace w).mp hwM)).trans
        (chord_height hab ((htrace uU).mp huM)).symm))
  · exact subset_closure ⟨hzW, hzM⟩

end Bolza.G4AmbientCoverCapLocalAccess
