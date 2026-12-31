/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.CutMeshPlanarNormalCircleLift
import Mathlib.Tactic.Tauto

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.CutMeshPlanarNormalCircleOrder

open Set Topology
open PaperSkeleton.BersDraft.CutMeshEqualityPantsCircleInterval
open CutMeshPlanarNormalCircleLift

private theorem same_color_on_arc {W U V : Set UnitAddCircle} {s : Set ℝ}
    (hs : IsPreconnected s) (hsW : circlePoint '' s ⊆ W)
    (hU : IsClosed U) (hV : IsClosed V) (hcover : W ⊆ U ∪ V)
    (hdis : ∀ z ∈ W, z ∈ U → z ∉ V) {x y : UnitAddCircle}
    (hx : x ∈ circlePoint '' s) (hy : y ∈ circlePoint '' s) : x ∈ U ↔ y ∈ U := by
  have hpre := hs.image circlePoint (AddCircle.continuous_mk' (1 : ℝ)).continuousOn
  have hi : circlePoint '' s ∩ (U ∩ V) = ∅ := by
    apply eq_empty_of_forall_notMem
    rintro z ⟨hz, hu, hv⟩
    exact hdis z (hsW hz) hu hv
  rcases isPreconnected_iff_subset_of_disjoint_closed.mp hpre U V hU hV
    (hsW.trans hcover) hi with h | h
  · exact ⟨fun _ => h hy, fun _ => h hx⟩
  · exact ⟨fun hxU => (hdis x (hsW hx) hxU (h hx)).elim,
      fun hyU => (hdis y (hsW hy) hyU (h hy)).elim⟩

/-- Membership in a closed part of the separation is constant on each open arc. -/
theorem same_color_of_lift {a t : ℝ} (hat : a < t) (hta : t < a + 1)
    {U V : Set UnitAddCircle} (hU : IsClosed U) (hV : IsClosed V)
    (hcover : ({circlePoint a, circlePoint t} : Set UnitAddCircle)ᶜ ⊆ U ∪ V)
    (hdis : ∀ z ∈ ({circlePoint a, circlePoint t} : Set UnitAddCircle)ᶜ, z ∈ U → z ∉ V)
    {x y : UnitAddCircle}
    (hx : x ∈ ({circlePoint a, circlePoint t} : Set UnitAddCircle)ᶜ)
    (hy : y ∈ ({circlePoint a, circlePoint t} : Set UnitAddCircle)ᶜ)
    (he : circleLift a x < t ↔ circleLift a y < t) : x ∈ U ↔ y ∈ U := by
  by_cases h : circleLift a x < t
  · exact same_color_on_arc (s := Ioo a t) isPreconnected_Ioo
      (circle_arc_subset_punctured hat hta (fun _ hz => Or.inl hz)) hU hV hcover hdis
      ⟨circleLift a x, ⟨circleLift_gt (fun e => hx (mem_insert_iff.mpr (Or.inl e))), h⟩,
        circlePoint_lift a x⟩
      ⟨circleLift a y, ⟨circleLift_gt (fun e => hy (mem_insert_iff.mpr (Or.inl e))), he.mp h⟩,
        circlePoint_lift a y⟩
  · have hl (z : UnitAddCircle)
        (hz : z ∈ ({circlePoint a, circlePoint t} : Set UnitAddCircle)ᶜ)
        (hn : ¬ circleLift a z < t) : z ∈ circlePoint '' Ioo t (a + 1) := by
      refine ⟨circleLift a z, ⟨lt_of_le_of_ne (le_of_not_gt hn) ?_, (circleLift_mem a z).2⟩,
        circlePoint_lift a z⟩
      intro H
      exact hz (mem_insert_iff.mpr (Or.inr (mem_singleton_iff.mpr
        ((circlePoint_lift a z).symm.trans (congrArg circlePoint H.symm)))))
    exact same_color_on_arc (s := Ioo t (a + 1)) isPreconnected_Ioo
      (circle_arc_subset_punctured hat hta (fun _ hz => Or.inr hz)) hU hV hcover hdis
      (hl x hx h) (hl y hy (fun H => h (he.mpr H)))

/-- A nonempty two-part separation of a twice-punctured circle agrees
with the two complementary angular arcs, up to interchanging the parts. -/
theorem same_arc_iff_same_color {a t : ℝ} (hat : a < t) (hta : t < a + 1)
    {U V : Set UnitAddCircle} (hU : IsClosed U) (hV : IsClosed V)
    (hcover : ({circlePoint a, circlePoint t} : Set UnitAddCircle)ᶜ ⊆ U ∪ V)
    (hdis : ∀ z ∈ ({circlePoint a, circlePoint t} : Set UnitAddCircle)ᶜ, z ∈ U → z ∉ V)
    (h₀ : (({circlePoint a, circlePoint t} : Set UnitAddCircle)ᶜ ∩ U).Nonempty)
    (h₁ : (({circlePoint a, circlePoint t} : Set UnitAddCircle)ᶜ ∩ V).Nonempty)
    {x y : UnitAddCircle}
    (hx : x ∈ ({circlePoint a, circlePoint t} : Set UnitAddCircle)ᶜ)
    (hy : y ∈ ({circlePoint a, circlePoint t} : Set UnitAddCircle)ᶜ) :
    (circleLift a x < t ↔ circleLift a y < t) ↔ (x ∈ U ↔ y ∈ U) := by
  refine ⟨same_color_of_lift hat hta hU hV hcover hdis hx hy, ?_⟩
  intro hxy
  by_contra hn
  have hall (z : UnitAddCircle)
      (hz : z ∈ ({circlePoint a, circlePoint t} : Set UnitAddCircle)ᶜ) : z ∈ U ↔ x ∈ U := by
    by_cases he : circleLift a z < t ↔ circleLift a x < t
    · exact same_color_of_lift hat hta hU hV hcover hdis hz hx he
    · have hzy : circleLift a z < t ↔ circleLift a y < t := by tauto
      exact (same_color_of_lift hat hta hU hV hcover hdis hz hy hzy).trans hxy.symm
  obtain ⟨u, hu, huU⟩ := h₀
  obtain ⟨w, hw, hwV⟩ := h₁
  exact hdis w hw ((hall w hw).mpr ((hall u hu).mp huU)) hwV

end Bolza.CutMeshPlanarNormalCircleOrder
