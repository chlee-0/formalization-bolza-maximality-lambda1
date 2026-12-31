/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PeakTriple.Placements
import Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientCuffAxis
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

noncomputable section
set_option autoImplicit false

namespace Bolza.PeakTriple.CuffPhase

open scoped UpperHalfPlane
open Bolza.PaperSkeleton.Model Bolza.PaperSkeleton.Theta Bolza.PaperSkeleton.ClosedGeodesics
open Bolza.PaperSkeleton.ClosedGeodesicsAxis
open Bolza.PaperSkeleton.MetricPants.ActualCollars Bolza.PaperSkeleton.MetricPants.FermiStrips
open Bolza.PaperSkeleton.BersDraft.Hyperelliptic
open Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientBasic
open Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientBranchChart
open Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientBranchContinuation
open Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientThetaMarkedSide
open Bolza.ThetaFamily.Dumbbell.RealizeNativeCuff (axisValue)
open Bolza.ThetaFamily.Dumbbell.RealizeMarkedCuts (angularSign)
open Bolza.ThetaFamily.OrbitSurface.ConcreteAtlas (thetaHexagon)
open Bolza.ThetaFamily.CuffCircle
open Bolza.PeakTriple.Placements

variable {X : GenusTwo} {l : Lengths} {P : PantsDecomposition X l}
variable {A : Collars P} {b : Bool}

/-- Reflect the actual native cuff axis about the chosen fixed point.
The origin is in this collar's own period-one coordinate. -/
theorem axisValue_reflect (h : Hyperelliptic X) (A : Collars P) (i : Fin 3)
    (o : ℝ) (ho : axisValue A i o ∈ fixedPoints h) (t : ℝ) :
    h.ι (axisValue A i (o + t)) = axisValue A i (o - t) := by
  let a := A.axis i
  let L := translationLength X.val (A.deck.element i)
  have hL : 0 < L := a.positive
  let G (s : ℝ) : ℍ := axisLift a (o + s / L)
  have hG : Isometry G := Isometry.of_dist_eq (fun s u => by
    change dist (axisLift a (o + s / L)) (axisLift a (o + u / L)) = dist s u
    rw [axisLift_dist, Real.dist_eq]
    change L * |(o + s / L) - (o + u / L)| = |s - u|
    calc
      L * |(o + s / L) - (o + u / L)| = |L * ((o + s / L) - (o + u / L))| := by
        rw [abs_mul, abs_of_pos hL]
      _ = |s - u| := by
        congr 1
        field_simp [hL.ne'] <;> ring)
  have hp (r : ℝ) : X.val.projection (G (L * r)) = axisValue A i (o + r) := by
    change X.val.projection (axisLift a (o + L * r / L)) =
      X.val.projection (chart a (0, o + r))
    rw [chart_axis, show L * r / L = r by field_simp [hL.ne']]
  have hz : X.val.projection (G 0) = axisValue A i o := by
    simpa only [mul_zero, add_zero] using hp 0
  obtain ⟨B⟩ := exists_branch_chart h (G 0) (by
    rw [hz]
    exact ho)
  rw [← hp t, ← B.projects_turn, turn_line_reverse B G hG rfl, ← mul_neg, hp, sub_eq_add_neg]

/-- The native reflection in physical arclength on the same marked cuff. -/
theorem cuffPoint_reflect (h : Hyperelliptic X) (M : MarkedSide A b) (i : Fin 3)
    (p t : ℝ) (hp : cuffPoint M i p ∈ fixedPoints h) :
    h.ι (cuffPoint M i (p + t)) = cuffPoint M i (p - t) := by
  let o := M.offset i + angularSign (M.bank i) * (p / l.val i)
  let r := angularSign (M.bank i) * (t / l.val i)
  have ho : axisValue A i o ∈ fixedPoints h := by
    rwa [cuffPoint_native] at hp
  have hplus : M.offset i + angularSign (M.bank i) * ((p + t) / l.val i) = o + r := by
    dsimp only [o, r]
    rw [add_div, mul_add]
    ring
  have hminus : M.offset i + angularSign (M.bank i) * ((p - t) / l.val i) = o - r := by
    dsimp only [o, r]
    rw [sub_div, mul_sub]
    ring
  rw [cuffPoint_native, cuffPoint_native, hplus, hminus]
  exact axisValue_reflect h A i o ho r

/-- The other point at half a period on the marked cuff is also fixed. -/
theorem cuffPoint_opposite_fixed (h : Hyperelliptic X) (M : MarkedSide A b)
    (i : Fin 3) (p : ℝ) (hp : cuffPoint M i p ∈ fixedPoints h) :
    cuffPoint M i (p + l.val i / 2) ∈ fixedPoints h := by
  have he : cuffPoint M i (p - l.val i / 2) = cuffPoint M i (p + l.val i / 2) := by
    unfold cuffPoint
    have hperiod : period (thetaHexagon l) i = l.val i :=
      period_eq l.val l.property i
    let L := period (thetaHexagon l) i
    have hl : p + l.val i / 2 = (p - l.val i / 2) + L := by
      dsimp only [L]
      rw [hperiod]
      ring
    rw [hl, AddCircle.coe_add, AddCircle.coe_period, add_zero]
  exact (cuffPoint_reflect h M i p (l.val i / 2) hp).trans he

/-- In the selected lift of the physical cuff coordinate, the image of
a foot at s under reflection in the fixed point p has displacement
twice the signed offset p - s. This is the Fig. 18 distance-twist
identity once the two radius feet are identified with this pair. -/
theorem reflected_foot_distance (h : Hyperelliptic X) (M : MarkedSide A b)
    (i : Fin 3) (p s : ℝ) (hp : cuffPoint M i p ∈ fixedPoints h) :
    ∃ r : ℝ, h.ι (cuffPoint M i s) = cuffPoint M i r ∧ r - s = 2 * (p - s) := by
  refine ⟨p - (s - p), ?_, by ring⟩
  have hr := cuffPoint_reflect h M i p (s - p) hp
  rw [show p + (s - p) = s by ring] at hr
  exact hr

end Bolza.PeakTriple.CuffPhase
