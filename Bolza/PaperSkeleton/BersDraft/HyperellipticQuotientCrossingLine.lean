/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientSegment
public import Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientLiftedContinuation
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientCrossingLine

open PaperSkeleton.Model Hyperelliptic HyperellipticQuotientMetric HyperellipticQuotientSegment
open HyperellipticQuotientLiftedContinuation
open scoped UpperHalfPlane ENNReal

private theorem native_of_extended_splice (X : Surface) (x p y : X.carrier)
    (he : intrinsicEDist X x y = intrinsicEDist X x p + intrinsicEDist X p y) :
    letI := intrinsicFiniteMetric X
    dist x y = dist x p + dist p y := by
  change (intrinsicEDist X x y).toReal =
    (intrinsicEDist X x p).toReal + (intrinsicEDist X p y).toReal
  rw [he, ENNReal.toReal_add (intrinsicEDist_ne_top X x p) (intrinsicEDist_ne_top X p y)]

private theorem lifted_leg_distance {X : Surface} {a b : X.carrier}
    (S : MinimizingSegment X a b) (t : unitInterval) {G : ℝ → ℍ} (hG : Isometry G) :
    letI := intrinsicFiniteMetric X
    ∀ u v : unitInterval, dist (S.path u) (S.path v) =
      dist (G (dist a b * ((u : ℝ) - t))) (G (dist a b * ((v : ℝ) - t))) := by
  letI := intrinsicFiniteMetric X
  intro u v
  rw [S.distance u v, hG.dist_eq, Real.dist_eq,
    show dist a b * ((u : ℝ) - t) - dist a b * ((v : ℝ) - t) =
      dist a b * ((u : ℝ) - v) by ring, abs_mul, abs_of_nonneg dist_nonneg]

/-- A minimizing splice of subsegments of two centered developments
identifies the two lines up to reversal. -/
theorem centered_splice_forces_line {X : Surface} {a b c e : X.carrier}
    (S : MinimizingSegment X a b) (T : MinimizingSegment X c e)
    {G H : ℝ → ℍ} (hG : Isometry G) (hH : Isometry H) (h0 : G 0 = H 0)
    (hab : a ≠ b) (hce : c ≠ e) {s t u v : unitInterval} (hu : u ≠ s) (hv : v ≠ t) :
    letI := intrinsicFiniteMetric X
    (∀ w : unitInterval, S.path w = X.projection (G (dist a b * ((w : ℝ) - s)))) →
    (∀ w : unitInterval, T.path w = X.projection (H (dist c e * ((w : ℝ) - t)))) →
    intrinsicEDist X (S.path u) (T.path v) =
      intrinsicEDist X (S.path u) (S.path s) + intrinsicEDist X (S.path s) (T.path v) →
    G = H ∨ G = fun w => H (-w) := by
  letI := intrinsicFiniteMetric X
  intro hS hT hsplice
  let p := dist a b * ((u : ℝ) - s)
  let q := dist c e * ((v : ℝ) - t)
  have hp : p ≠ 0 := mul_ne_zero (dist_pos.mpr hab).ne'
    (sub_ne_zero.mpr (fun he => hu (Subtype.ext he)))
  have hq : q ≠ 0 := mul_ne_zero (dist_pos.mpr hce).ne'
    (sub_ne_zero.mpr (fun he => hv (Subtype.ext he)))
  have hS₀ : S.path s = X.projection (G 0) := by
    simpa only [sub_self, mul_zero] using hS s
  have hT₀ : T.path t = X.projection (H 0) := by
    simpa only [sub_self, mul_zero] using hT t
  have hleft := lifted_leg_distance S s hG u s
  have hright := lifted_leg_distance T t hH t v
  have hsp := native_of_extended_splice X _ _ _ hsplice
  rw [hS u, hS₀, sub_self, mul_zero] at hleft
  rw [hT v, hT₀, sub_self, mul_zero, ← h0] at hright
  rw [hS u, hS₀, hT v] at hsp
  exact lifted_splice_forces_continuation X hG hH h0 hp hq hleft hright hsp

end Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientCrossingLine
