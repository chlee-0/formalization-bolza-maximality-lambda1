/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.SurfaceTheta.DoubleTrial.Integrals.ChartMotion
public import Bolza.ThinPartAmbientSmoothScalar

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Bolza.PaperSkeleton.SurfaceTheta.DoubleTrial.Integrals.ChartGradient

open scoped UpperHalfPlane
open Integrals.ChartMotion
open ThinPartFermi ThinPartSourceLiftSymmetry
open ThinPartAmbientSmoothScalar (planarGradient planarGradient_pair)

set_option profiler true in
set_option trace.profiler true in
set_option trace.profiler.threshold 500 in
/-- The ordinary chart gradient transforms under a hyperbolic motion.
The identity also holds at points where the library derivative is zero
by its nondifferentiability convention. -/
theorem planarGradient_motion (a : ℍ ≃ᵢ ℍ) (g : Plane → ℝ) (p : Plane) :
    planarGradient g (fermiMap a p) =
      fderiv ℝ (fermiMap a) p (planarGradient (g ∘ fermiMap a) p) := by
  let q := fermiMap a p
  let D := fderiv ℝ (fermiMap a) p
  let A := planarGradient g q
  let B := D (planarGradient (g ∘ fermiMap a) p)
  have hpair (v : Plane) : ThinPartCollarCylinder.metric 1 q.1 A v =
      ThinPartCollarCylinder.metric 1 q.1 B v := by
    obtain ⟨w, rfl⟩ := fermiMap_tangent_surjective a p v
    change ThinPartCollarCylinder.metric 1 q.1 (planarGradient g q) (D w) =
      ThinPartCollarCylinder.metric 1 q.1 (D (planarGradient (g ∘ fermiMap a) p)) (D w)
    rw [fermiMap_metric a p, planarGradient_pair, planarGradient_pair]
    exact (derivative_comp_motion a g p w).symm
  change A = B
  by_contra hne
  have hz : ThinPartCollarCylinder.metric 1 q.1 (A - B) (A - B) = 0 := by
    calc
      _ = ThinPartCollarCylinder.metric 1 q.1 A (A - B) -
          ThinPartCollarCylinder.metric 1 q.1 B (A - B) := by
        simp only [ThinPartCollarCylinder.metric, Prod.fst_sub, Prod.snd_sub]
        ring
      _ = 0 := sub_eq_zero.mpr (hpair (A - B))
  exact (ThinPartCollarCylinder.metric_positive 1 q.1 zero_lt_one _ (sub_ne_zero.mpr hne)).ne' hz

set_option profiler true in
set_option trace.profiler true in
set_option trace.profiler.threshold 500 in
/-- The squared hyperbolic norm of the chart gradient is invariant under
the same coordinate change. -/
theorem planarEnergy_motion (a : ℍ ≃ᵢ ℍ) (g : Plane → ℝ) (p : Plane) :
    ThinPartCollarCylinder.metric 1 (fermiMap a p).1
      (planarGradient g (fermiMap a p)) (planarGradient g (fermiMap a p)) =
    ThinPartCollarCylinder.metric 1 p.1
      (planarGradient (g ∘ fermiMap a) p) (planarGradient (g ∘ fermiMap a) p) := by
  rw [planarGradient_motion]
  exact fermiMap_metric a p _ _

end Bolza.PaperSkeleton.SurfaceTheta.DoubleTrial.Integrals.ChartGradient
