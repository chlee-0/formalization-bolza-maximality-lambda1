/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.SurfaceTheta.DoubleTrial.Integrals.CuffVolume

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.SurfaceTheta.DoubleTrial.Integrals.Volume

open Set MeasureTheory HyperbolicPolygons.Hexagon HyperbolicPants.Gluing HyperbolicPants.Area
open PaperSkeleton.Theta (Lengths Triple)
open ThetaFamily.Double ThetaFamily.DoubleTopology ThetaFamily.DoubleAtlasBall
open ThetaFamily.OrbitSurface.ConcreteAtlas ThetaFamily.OrbitSurface.ClosedDouble
open ThetaFamily.OrbitSurface.DoubleArea ThetaFamily.OrbitSurface.DoubleNativeVolume
open ThetaFamily.OrbitSurface.DoubleVolumeData

/-- Include one pants in the actual native surface. -/
def half (l : Lengths) (t : Triple) (b : Bool) (p : Pants (thetaHexagon l)) :
    (closedDoubleSurface l t).carrier :=
  (closedDoubleHomeomorph l t).symm (incl (thetaHexagon l) t b p)

theorem half_continuous (l : Lengths) (t : Triple) (b : Bool) : Continuous (half l t b) :=
  (closedDoubleHomeomorph l t).symm.continuous.comp (incl_continuous (thetaHexagon l) t b)

set_option profiler true in
set_option trace.profiler true in
set_option trace.profiler.threshold 500 in
theorem volume_eq_halves (l : Lengths) (t : Triple) :
    PaperSkeleton.Model.volume (closedDoubleSurface l t) =
      (pantsArea (thetaHexagon l)).map (half l t false) +
        (pantsArea (thetaHexagon l)).map (half l t true) := by
  let e := closedDoubleHomeomorph l t
  have h := congrArg (Measure.map e.symm) (closedDouble_volume_transport l t)
  change Measure.map e.symm (Measure.map e _) = Measure.map e.symm (sewnVolume _ _) at h
  rw [Measure.map_map e.symm.continuous.measurable e.continuous.measurable,
    show (e.symm : _ → _) ∘ e = id from funext e.symm_apply_apply, Measure.map_id,
    sewnVolume, Measure.map_add _ _ e.symm.continuous.measurable,
    Measure.map_map e.symm.continuous.measurable (incl_continuous _ _ false).measurable,
    Measure.map_map e.symm.continuous.measurable (incl_continuous _ _ true).measurable] at h
  exact h

/-- The overlap of the two pushed-forward pants carries zero area. -/
theorem cuff_traces_null (l : Lengths) (t : Triple) :
    PaperSkeleton.Model.volume (closedDoubleSurface l t)
      (closedDoubleHomeomorph l t ⁻¹'
        ThetaFamily.DoubleDecomposition.SewnSides.sewnCuffs (thetaHexagon l) t) = 0 :=
  CuffVolume.cuff_traces_null l t

set_option profiler true in
set_option trace.profiler true in
set_option trace.profiler.threshold 500 in
/-- Restrict an integral to two pushforwards and pull each summand back. -/
theorem integral_map_add {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {i j : α → β} (hi : Measurable i) (hj : Measurable j)
    {g : β → ℝ} (hg : Integrable g (μ.map i + μ.map j)) :
    (∫ y, g y ∂(μ.map i + μ.map j)) = (∫ p, g (i p) ∂μ) + ∫ p, g (j p) ∂μ := by
  have h₀ := hg.left_of_add_measure
  have h₁ := hg.right_of_add_measure
  rw [integral_add_measure h₀ h₁, integral_map hi.aemeasurable h₀.aestronglyMeasurable,
    integral_map hj.aemeasurable h₁.aestronglyMeasurable]

set_option profiler true in
set_option trace.profiler true in
set_option trace.profiler.threshold 500 in
theorem integral_halves (l : Lengths) (t : Triple) (g : (closedDoubleSurface l t).carrier → ℝ)
    (hg : Integrable g (PaperSkeleton.Model.volume (closedDoubleSurface l t))) :
    (∫ x, g x ∂PaperSkeleton.Model.volume (closedDoubleSurface l t)) =
      (∫ p, g (half l t false p) ∂pantsArea (thetaHexagon l)) +
        ∫ p, g (half l t true p) ∂pantsArea (thetaHexagon l) := by
  rw [volume_eq_halves] at hg ⊢
  exact integral_map_add (half_continuous l t false).measurable
    (half_continuous l t true).measurable hg

end Bolza.PaperSkeleton.SurfaceTheta.DoubleTrial.Integrals.Volume
