/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientSingleCuff
public import Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientBranchContinuation
import Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientBasic
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientCuffSideExchange

open Model Geodesics ClosedGeodesicsAxis ClosedGeodesics
open Set Metric Hyperelliptic HyperellipticQuotientBasic
open HyperellipticQuotientSingleCuff HyperellipticQuotientBranchChart
open HyperellipticQuotientBranchContinuation MetricPants.FermiStrips Straightening.Carriers
open ThinPartFermi ThinPartUniformizingAction ThinPartHyperbolicDistance
open scoped UpperHalfPlane

private theorem normal_line_isometry {X : Surface} {g : X.group} (a : AxisData X g) (t : ℝ) :
    Isometry (fun s : ℝ => chart a (s, t)) := Isometry.of_dist_eq fun s u => by
  let e := nativeSL2 a.matrix
  change dist (e (lift (translationLength X g) (s, t))) (e (lift (translationLength X g) (u, t))) =
    dist s u
  have he (v : ℝ) :
      lift (translationLength X g) (v, t) = lift 1 (v, translationLength X g * t) := by
    apply UpperHalfPlane.ext_re_im
    · simp only [lift_re, ThinPartFermi.x, scale, one_mul]
    · simp only [lift_im, ThinPartFermi.y, scale, one_mul]
  rw [e.dist_eq, he s, he u, radial_dist, Real.dist_eq]

/-- At a fixed point of the cuff the normal line reverses, carrying a
point of the positive half-strip to the negative half-strip. -/
theorem exists_exchanged_strip_point {X : GenusTwo} (h : Hyperelliptic X)
    (c : SimpleGeodesic X.val) (A : CuffStrip c)
    (hp : (fixedPoints h ∩ range c.path).Nonempty) :
    ∃ x ∈ stripSide A true, h.ι x ∈ stripSide A false := by
  obtain ⟨p, hpf, hpc⟩ := hp
  rw [← A.axis_trace] at hpc
  obtain ⟨z, hz, hzproj⟩ := hpc
  rw [← axisCarrier_eq_carrier A.axis] at hz
  obtain ⟨t, rfl⟩ := hz
  have hzfix : h.ι (X.val.projection (chart A.axis (0, t))) =
      X.val.projection (chart A.axis (0, t)) := by
    rw [chart_axis, hzproj]
    exact hpf
  obtain ⟨B⟩ := exists_branch_chart h (chart A.axis (0, t)) hzfix
  let s := A.radius / 2
  have hs : 0 < s := half_pos A.positive
  have hsr : s < A.radius := half_lt_self A.positive
  have hrev := turn_line_reverse B (fun u => chart A.axis (u, t))
    (normal_line_isometry A.axis t) rfl s
  refine ⟨X.val.projection (chart A.axis (s, t)), ?_, ?_⟩
  · exact ⟨_, ⟨(s, t), ⟨⟨hs, hsr⟩, mem_univ _⟩, rfl⟩, rfl⟩
  · rw [← B.projects_turn, hrev]
    exact ⟨_, ⟨(-s, t), ⟨⟨neg_lt_neg hsr, neg_lt_zero.mpr hs⟩, mem_univ _⟩, rfl⟩, rfl⟩

end Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientCuffSideExchange
