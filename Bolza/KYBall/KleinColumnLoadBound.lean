/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.KleinOctagonLoad
import Mathlib.Topology.MetricSpace.ProperSpace

/-! Continuity and compact bounds for the actual three Klein branch loads. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Bolza.KYBall.KleinColumnLoadBound

open Filter Set
open scoped ContDiff Topology
open ThinPartFermi (Plane)
open ThinPartConformalLaplacian (flatLaplacian)
open KleinTrialLaplacian (laplacian laplacian_eq euler)
open PaperSkeleton.SurfaceTheta.DoubleTrial.KleinDensity (d)
open OctagonTrialColumns (column column_contDiffAt)

private theorem laplacian_continuousAt {f : Plane → ℝ} {p : Plane}
    (hp : 0 < d p) (hf : ContDiffAt ℝ 2 f p) : ContinuousAt (laplacian f) p := by
  have hdf : ContDiffAt ℝ 1 (fderiv ℝ f) p := hf.fderiv_right (by norm_num)
  have hE : ContDiffAt ℝ 1 (euler f) p := hdf.clm_apply contDiffAt_id
  have hE₂ : ContinuousAt (euler (euler f)) p :=
    (hE.fderiv_right (m := 0) (by norm_num)).continuousAt.clm_apply continuousAt_id
  have hpartial (v : Plane) : ContDiffAt ℝ 1 (fun z => fderiv ℝ f z v) p :=
    hdf.clm_apply contDiffAt_const
  have hsecond (v : Plane) : ContinuousAt (fun z => fderiv ℝ (fun w => fderiv ℝ f w v) z v) p :=
    ((hpartial v).fderiv_right (m := 0) (by norm_num)).continuousAt.clm_apply continuousAt_const
  have hFlat : ContinuousAt (flatLaplacian f) p :=
    ((hsecond (1, 0)).add (hsecond (0, 1))).neg
  have hd : Continuous d := by unfold d; fun_prop
  have hformula : laplacian f =ᶠ[𝓝 p]
      fun z => d z * (euler (euler f) z + euler f z + flatLaplacian f z) := by
    filter_upwards [hd.continuousAt.eventually (eventually_gt_nhds hp),
      hf.eventually (by norm_num)] with z hz hzf
    exact laplacian_eq hz hzf
  exact (hd.continuousAt.mul ((hE₂.add hE.continuousAt).add hFlat)).congr_of_eventuallyEq
    hformula

/-- Each literal trial column has a continuous interior load for the
native Klein metric. -/
theorem column_load_continuousOn (i : Fin 3) :
    ContinuousOn (laplacian (fun p => column p i)) {p | 0 < d p} :=
  fun _ hp => (laplacian_continuousAt hp (column_contDiffAt hp i)).continuousWithinAt

/-- A closed integration piece contained in the disk yields a bounded
load, including its boundary values. -/
theorem column_load_boundedOn (s : Set Plane) (hs : IsCompact s)
    (hd : s ⊆ {p | 0 < d p}) (i : Fin 3) :
    ∃ B : ℝ, ∀ p ∈ s, |laplacian (fun q => column q i) p| ≤ B := by
  simpa only [Real.norm_eq_abs] using
    hs.exists_bound_of_continuousOn ((column_load_continuousOn i).mono hd)

end Bolza.KYBall.KleinColumnLoadBound

#print axioms Bolza.KYBall.KleinColumnLoadBound.column_load_continuousOn
#print axioms Bolza.KYBall.KleinColumnLoadBound.column_load_boundedOn
