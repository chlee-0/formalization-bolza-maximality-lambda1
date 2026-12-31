/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.MetricPants.LiftedPieceConvex

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.MetricPants.RelativeSeamHomotopy

open Set Topology Model Theta HyperbolicPolygons.Lines HyperbolicPolygons.Hexagon
open MetricPants.ActualCollars MetricPants.BoundaryOrbits MetricPants.LiftedSides
open MetricPants.LorentzCuffLine MetricPants.LiftedPieceConvex
open ThinPartNativeHalfspaces ThinPartCellRadial
open scoped UpperHalfPlane

variable {X : GenusTwo} {l : Lengths} {D : PantsDecomposition X l}
variable {A : Collars D} {b : Bool} {z : ℍ}

private theorem segment_on_axis (U : BoundaryLift A b z) {p q : ℍ}
    (hp : p ∈ U.axis) (hq : q ∈ U.axis) (t : unitInterval) : pathPoint p q t ∈ U.axis := by
  obtain ⟨L, hL⟩ := incident_axis_lorentz_line U
  rw [← hL] at hp hq ⊢
  have h₀ : affineScore L (coordinates p) = 0 := (carrier_iff_equation L p).mp hp
  have h₁ : affineScore L (coordinates q) = 0 := (carrier_iff_equation L q).mp hq
  apply (carrier_iff_equation L _).mpr
  change affineScore L (coordinates (pathPoint p q t)) = 0
  rw [coordinates_pathPoint, score_affine_two, h₀, h₁, mul_zero, mul_zero, add_zero]

private theorem continuous_interpolated_paths (α β : C(unitInterval, ℍ)) :
    Continuous (fun w : unitInterval × unitInterval => pathPoint (α w.2) (β w.2) w.1) := by
  let H : unitInterval × unitInterval → ℍ := fun w => pathPoint (α w.2) (β w.2) w.1
  have hs : Continuous (fun w : unitInterval × unitInterval => (w.1 : ℝ)) :=
    continuous_subtypeVal.comp continuous_fst
  have hα := coordinates_continuous.comp (α.continuous.comp
    (continuous_snd : Continuous (fun w : unitInterval × unitInterval => w.2)))
  have hβ := coordinates_continuous.comp (β.continuous.comp
    (continuous_snd : Continuous (fun w : unitInterval × unitInterval => w.2)))
  have h : Continuous (fun w => coordinates (H w)) := by
    simp only [H, coordinates_pathPoint]
    exact ((continuous_const.sub hs).smul hα).add (hs.smul hβ)
  have hH : Continuous (fun w => coordinateHomeomorph (H w)) := h.subtype_mk _
  have hc := coordinateHomeomorph.symm.continuous.comp hH
  exact hc.congr (fun w => coordinateHomeomorph.symm_apply_apply (H w))

/-- A proper lifted arc and the segment between the new seam feet are
homotopic through arcs with endpoints sliding on the specified lifts. -/
theorem lifted_seam_homotopy (U V : BoundaryLift A b z)
    (hz : X.val.projection z ∈ D.side b) (hUV : U.axis ≠ V.axis)
    (α : C(unitInterval, ℍ)) (hα₀ : α 0 ∈ U.axis) (hα₁ : α 1 ∈ V.axis)
    (hα : ∀ t : unitInterval, 0 < (t : ℝ) → (t : ℝ) < 1 → α t ∈ piece X.val (D.side b) z)
    {p q : ℍ} (hp : p ∈ U.axis) (hq : q ∈ V.axis) :
    ∃ H : C(unitInterval × unitInterval, ℍ),
      (∀ t, H (0, t) = α t) ∧ (∀ t, H (1, t) = pathPoint p q t) ∧
      (∀ s, H (s, 0) ∈ U.axis ∧ H (s, 1) ∈ V.axis) ∧
      ∀ s (t : unitInterval), 0 < (t : ℝ) → (t : ℝ) < 1 → H (s, t) ∈ piece X.val (D.side b) z := by
  let β : C(unitInterval, ℍ) := ⟨pathPoint p q, pathPoint_continuous p q⟩
  let H : C(unitInterval × unitInterval, ℍ) :=
    ⟨fun w => pathPoint (α w.2) (β w.2) w.1, continuous_interpolated_paths α β⟩
  have hp₀ : β 0 = p := pathPoint_start p q
  have hq₁ : β 1 = q := pathPoint_end p q
  refine ⟨H, fun t => pathPoint_start (α t) (β t), fun t => pathPoint_end (α t) (β t), ?_, ?_⟩
  · intro s
    exact ⟨segment_on_axis U hα₀ (hp₀.symm ▸ hp) s, segment_on_axis V hα₁ (hq₁.symm ▸ hq) s⟩
  · intro s t ht ht'
    exact pathPoint_mem_piece A b z hz (hα t ht ht')
      (open_segment_of_distinct_axes U V hz hUV hp hq t ht ht') s

end Bolza.PaperSkeleton.MetricPants.RelativeSeamHomotopy
