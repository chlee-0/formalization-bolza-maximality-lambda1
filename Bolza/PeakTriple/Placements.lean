/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientThetaMarkedSide
import Bolza.ThetaFamily.DoubleAtlasCuffArclength
import Mathlib.Tactic.Ring

noncomputable section
set_option autoImplicit false

namespace Bolza.PeakTriple.Placements

open scoped UpperHalfPlane
open Bolza.PaperSkeleton.Model Bolza.PaperSkeleton.Theta
open Bolza.PaperSkeleton.MetricPants.ActualCollars
open Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientThetaMarkedSide
open Bolza.HyperbolicPolygons.Hexagon Bolza.HyperbolicPants.Gluing Bolza.HyperbolicPants.CuffPath
open Bolza.ThetaFamily.CuffCircle
open Bolza.ThetaFamily.DoubleAtlasBall (pieceInclusion)
open Bolza.ThetaFamily.DoubleAtlasCuffArclength (cuffParam_left_half cuffParam_right_half)
open Bolza.ThetaFamily.Dumbbell.RealizeMarkedCuts (angularSign)
open Bolza.ThetaFamily.Dumbbell.RealizeNativeCuff (axisValue)
open Bolza.ThetaFamily.OrbitSurface.ConcreteAtlas (thetaHexagon)

variable {X : GenusTwo} {l : Lengths} {P : PantsDecomposition X l}
variable {A : Collars P} {b : Bool}

/-- A physical signed arclength in the ordered model cuff gives a point on
the specified native axis through the marked side map. -/
def cuffPoint (M : MarkedSide A b) (i : Fin 3) (s : ℝ) : X.val.carrier :=
  M.map (cuffParam (thetaHexagon l) i (s : AddCircle (period (thetaHexagon l) i)))

theorem cuffPoint_native (M : MarkedSide A b) (i : Fin 3) (s : ℝ) :
    cuffPoint M i s = axisValue A i (M.offset i + angularSign (M.bank i) * (s / l.val i)) :=
  M.cuff_coord i s

/-- The two developed hexagons of one marked pant put opposite arclength
parameters on opposite banks of the model cuff circle. -/
theorem opposite_cuff_placements (M : MarkedSide A b) (i : Fin 3) (t : unitInterval) :
    let H := thetaHexagon l
    let d := H.length (cuffIndex i)
    cuffPoint M i (d * (t : ℝ)) = X.val.projection (M.motion false (half H i t).val) ∧
    cuffPoint M i (d * (t : ℝ) + d) =
      X.val.projection (M.motion true (half H i (unitInterval.symm t)).val) := by
  let H := thetaHexagon l
  let d := H.length (cuffIndex i)
  have h : d * (t : ℝ) + d = period H i - d * (unitInterval.symm t : ℝ) := by
    rw [unitInterval.coe_symm_eq, period]
    change d * (t : ℝ) + d = 2 * d - d * (1 - (t : ℝ))
    ring
  constructor
  · unfold cuffPoint
    rw [cuffParam_left_half]
    exact M.map_piece false (half H i t)
  · change cuffPoint M i (d * (t : ℝ) + d) = _
    rw [h]
    unfold cuffPoint
    rw [cuffParam_right_half]
    exact M.map_piece true (half H i (unitInterval.symm t))

private theorem dist_to_seam_foot (M : MarkedSide A b) (i : Fin 3) (t : unitInterval) :
    let H := thetaHexagon l
    dist (M.motion false (half H i t).val) (M.motion false (finish H i).val) =
      H.length (cuffIndex i) * (1 - (t : ℝ)) := by
  let H := thetaHexagon l
  change dist (M.motion false (half H i t).val) (M.motion false (finish H i).val) = _
  rw [(M.motion false).dist_eq]
  change dist (half H i t) (finish H i) = _
  calc
    dist (half H i t) (finish H i) = dist (half H i t) (half H i 1) :=
      congrArg (fun p => dist (half H i t) p) (half H i).target.symm
    _ = H.length (cuffIndex i) * (1 - (t : ℝ)) := by
      rw [half_dist]
      change H.length (cuffIndex i) * |(t : ℝ) - 1| = _
      rw [abs_of_nonpos (sub_nonpos.mpr t.property.2), neg_sub]

/-- The Fig. 18 short cuff leg, with positive offset pointing away from
the selected seam foot and measured from the side midpoint. -/
theorem short_leg_of_placement (M : MarkedSide A b) (t : unitInterval)
    {y dy : ℝ} (hy : (thetaHexagon l).length 2 = y) (hdy : dy = y * (1 / 2 - (t : ℝ))) :
    dist (M.motion false (half (thetaHexagon l) 1 t).val)
      (M.motion false (finish (thetaHexagon l) 1).val) = y / 2 + dy := by
  have h := dist_to_seam_foot M 1 t
  change _ = (thetaHexagon l).length 2 * (1 - (t : ℝ)) at h
  rw [h, hy, hdy]
  ring

/-- The Fig. 18 long cuff leg, measured from the opposite seam foot.
The chosen point is written in the actual developing motion. -/
theorem long_leg_of_placement (M : MarkedSide A b) (t : unitInterval)
    {x dx : ℝ} (hx : (thetaHexagon l).length 4 = 2 * x)
    (hdx : dx = 2 * x * (t : ℝ)) :
    dist (M.motion false (half (thetaHexagon l) 2 t).val)
      (M.motion false (finish (thetaHexagon l) 2).val) = 2 * x - dx := by
  have h := dist_to_seam_foot M 2 t
  change _ = (thetaHexagon l).length 4 * (1 - (t : ℝ)) at h
  rw [h, hx, hdx]
  ring

end Bolza.PeakTriple.Placements
