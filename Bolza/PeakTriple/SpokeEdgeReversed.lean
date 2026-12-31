/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PeakTriple.SpokeDevelop
public import Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientG4ConstructContact
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PeakTriple.SpokeEdgeReversed

open scoped UpperHalfPlane
open Bolza.PaperSkeleton.Model
open Bolza.PaperSkeleton.BersDraft.Hyperelliptic
open Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientBasic
open Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientBranchArc
open Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientBranchProjection
open Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientG4ConstructContact (reverseBranchArc)
open Bolza.PeakTriple.SpokeDevelop (Edge)

variable {X : GenusTwo} {h : Hyperelliptic X}

/-- Reverse the arclength coordinate on the same developed line.
The incoming spokes of the second triangle can now be based at its apex. -/
def reverse_edge {u v : Space h} {a : BranchArc h u v} {p q : ℍ}
    (E : Edge a p q) : Edge (reverseBranchArc a) q p where
  line t := E.line (a.length - t)
  unit_speed := Isometry.of_dist_eq (fun t s => by
    change dist (E.line (a.length - t)) (E.line (a.length - s)) = dist t s
    rw [E.unit_speed.dist_eq, Real.dist_eq, Real.dist_eq,
      show a.length - t - (a.length - s) = s - t by ring, abs_sub_comm])
  start := (congrArg E.line (sub_zero a.length)).trans E.finish
  finish := (congrArg E.line (sub_self a.length)).trans E.start
  projects t := by
    change projectCover h (E.line (a.length - a.length * (t : ℝ))) =
      a.path (unitInterval.symm t)
    have he := E.projects (unitInterval.symm t)
    rw [unitInterval.coe_symm_eq] at he
    rwa [show a.length * (1 - (t : ℝ)) = a.length - a.length * (t : ℝ) by ring] at he

end Bolza.PeakTriple.SpokeEdgeReversed
