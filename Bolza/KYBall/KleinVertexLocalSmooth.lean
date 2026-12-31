/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.KleinVertexWeakExtension
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-! The vertex weak equation needs C¹ regularity only near the chosen disk. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.KYBall.KleinVertexLocalSmooth

open Filter MeasureTheory Metric Set
open scoped ContDiff Topology
open EuclideanRadialPair (pairing)

/-- Fill the puncture inside a disk whose closure lies in the conformal chart. -/
theorem weak_of_punctured {r R : ℝ} (hr : 0 < r) (hR : r < R)
    (f η load : ℂ → ℝ) (hf : ContDiffOn ℝ 1 f (ball (0 : ℂ) R))
    (hη : ContDiff ℝ ∞ η)
    (hL : IntegrableOn (fun p => load p * η p) (ball (0 : ℂ) r))
    (hweak : ∀ t : ℂ → ℝ, ContDiff ℝ ∞ t →
      t =ᶠ[𝓝 (0 : ℂ)] (fun _ => 0) → tsupport t ⊆ tsupport η →
      (∫ p in ball (0 : ℂ) r, pairing f t p) = ∫ p in ball (0 : ℂ) r, load p * t p) :
    (∫ p in ball (0 : ℂ) r, pairing f η p) = ∫ p in ball (0 : ℂ) r, load p * η p := by
  let b : ContDiffBump (0 : ℂ) :=
    ⟨r, (r + R) / 2, hr, by linarith⟩
  let g (p : ℂ) : ℝ := b p * f p
  have hg : ContDiff ℝ 1 g := contDiff_iff_contDiffAt.mpr fun p => by
    by_cases hp : p ∈ closedBall (0 : ℂ) b.rOut
    · have hp' : p ∈ ball (0 : ℂ) R :=
        mem_ball.mpr ((mem_closedBall.mp hp).trans_lt (by dsimp [b]; linarith))
      exact b.contDiffAt.mul (hf.contDiffAt (isOpen_ball.mem_nhds hp'))
    · have he : g =ᶠ[𝓝 p] (fun _ => 0) := by
        filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hp] with q hq
        have hbq : b q = 0 := by
          by_contra hn
          exact hq (b.tsupport_eq ▸ subset_tsupport b (show q ∈ Function.support b from hn))
        simp [g, hbq]
      exact contDiffAt_const.congr_of_eventuallyEq he
  have hpair (t : ℂ → ℝ) :
      (∫ p in ball (0 : ℂ) r, pairing f t p) =
        ∫ p in ball (0 : ℂ) r, pairing g t p := by
    apply setIntegral_congr_fun measurableSet_ball
    intro p hp
    have he : g =ᶠ[𝓝 p] f := by
      filter_upwards [b.eventuallyEq_one_of_mem_ball hp] with q hq
      change b q = 1 at hq
      simp [g, hq]
    unfold pairing
    rw [he.fderiv_eq]
  rw [hpair]
  apply KleinVertexWeakExtension.weak_on_ball_of_punctured hr _ _ _ hg hη hL
  intro t ht hz hs
  rw [← hpair]
  exact hweak t ht hz hs

end Bolza.KYBall.KleinVertexLocalSmooth

#print axioms Bolza.KYBall.KleinVertexLocalSmooth.weak_of_punctured
