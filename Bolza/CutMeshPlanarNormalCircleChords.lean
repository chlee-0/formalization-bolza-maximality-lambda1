/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.CutMeshPlanarNormalCircleOrder
public import Bolza.CutMeshPlanarNormalChordLine
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.CutMeshPlanarNormalCircleChords

open Set Topology
open PaperSkeleton.BersDraft.CutMeshEqualityPantsCircleInterval
open CutMeshPlanarNormalCircleLift CutMeshPlanarNormalCircleOrder CutMeshPlanarNormalChordLine

/-- Realize the angular circle as the Euclidean unit circle in the complex plane. -/
def roundPoint (z : UnitAddCircle) : ℂ :=
  ↑((AddCircle.homeomorphCircle (one_ne_zero : (1 : ℝ) ≠ 0)) z)

theorem roundPoint_injective : Function.Injective roundPoint :=
  Circle.coe_injective.comp (AddCircle.homeomorphCircle (one_ne_zero : (1 : ℝ) ≠ 0)).injective

theorem roundPoint_continuous : Continuous roundPoint :=
  continuous_subtypeVal.comp (AddCircle.homeomorphCircle (one_ne_zero : (1 : ℝ) ≠ 0)).continuous

theorem roundPoint_norm (z : UnitAddCircle) : ‖roundPoint z‖ = 1 :=
  Circle.norm_coe ((AddCircle.homeomorphCircle (one_ne_zero : (1 : ℝ) ≠ 0)) z)

private theorem chordSide_ne_of_off_pair {p q z : UnitAddCircle} (hpq : p ≠ q)
    (hz : z ∈ ({p, q} : Set UnitAddCircle)ᶜ) :
    chordSide (roundPoint p) (roundPoint q) (roundPoint z) ≠ 0 := by
  intro h
  rcases (chordSide_zero_iff (roundPoint_norm p) (roundPoint_norm q) (roundPoint_norm z)
    (fun e => hpq (roundPoint_injective e))).mp h with he | he
  · exact hz (mem_insert_iff.mpr (Or.inl (roundPoint_injective he)))
  · exact hz (mem_insert_iff.mpr (Or.inr (mem_singleton_iff.mpr (roundPoint_injective he))))

/-- If both endpoints of the second chord lie on the same open circular
arc between the first endpoints, the two closed straight chords are disjoint. -/
theorem disjoint_chords_of_same_arc {a t : ℝ} (hat : a < t) (hta : t < a + 1)
    {r s : UnitAddCircle}
    (hr : r ∈ ({circlePoint a, circlePoint t} : Set UnitAddCircle)ᶜ)
    (hs : s ∈ ({circlePoint a, circlePoint t} : Set UnitAddCircle)ᶜ)
    (horder : circleLift a r < t ↔ circleLift a s < t) :
    Disjoint (segment ℝ (roundPoint (circlePoint a)) (roundPoint (circlePoint t)))
      (segment ℝ (roundPoint r) (roundPoint s)) := by
  let p := circlePoint a
  let q := circlePoint t
  have hpq : p ≠ q := by
    intro h
    exact hat.ne ((AddCircle.coe_eq_coe_iff_of_mem_Ico (p := (1 : ℝ)) (a := a)
      ⟨le_rfl, hat.trans hta⟩ ⟨hat.le, hta⟩).mp h)
  let side := chordSide (roundPoint p) (roundPoint q) ∘ roundPoint
  let U : Set UnitAddCircle := {z | 0 ≤ side z}
  let V : Set UnitAddCircle := {z | side z ≤ 0}
  have hc : Continuous side := (chordSide_continuous _ _).comp roundPoint_continuous
  have hU : IsClosed U := isClosed_le continuous_const hc
  have hV : IsClosed V := isClosed_le hc continuous_const
  have hcover : ({p, q} : Set UnitAddCircle)ᶜ ⊆ U ∪ V :=
    fun z _ => le_total 0 (side z)
  have hdis : ∀ z ∈ ({p, q} : Set UnitAddCircle)ᶜ, z ∈ U → z ∉ V := by
    intro z hz h₀ h₁
    exact chordSide_ne_of_off_pair hpq hz (le_antisymm h₁ h₀)
  exact disjoint_chords_of_same_side (fun e => hpq (roundPoint_injective e))
    (chordSide_ne_of_off_pair hpq hr) (chordSide_ne_of_off_pair hpq hs)
    (same_color_of_lift hat hta hU hV hcover hdis hr hs horder)

end Bolza.CutMeshPlanarNormalCircleChords
