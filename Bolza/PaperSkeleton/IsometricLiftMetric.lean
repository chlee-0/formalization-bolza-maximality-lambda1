/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.ClosedGeodesicsLoops
public import Bolza.ThinPartDeckMetric

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Bolza.PaperSkeleton.IsometricLiftMetric

open Model ClosedGeodesicsLoops Filter Topology
open scoped UpperHalfPlane ENNReal

/-- The commuting square and the two projection distance laws give the
radial distance law near each point of the cover. -/
private theorem lift_local_distance (X Y : Surface) (F : X.carrier ≃ₜ Y.carrier)
    (hF : @Isometry X.carrier Y.carrier (intrinsicPseudoMetric X) (intrinsicPseudoMetric Y) F)
    (g : ℍ ≃ₜ ℍ) (hg : ∀ z, Y.projection (g z) = F (X.projection z)) (z : ℍ) :
    ∀ᶠ w in 𝓝 z, dist (g z) (g w) = dist z w := by
  let dX := @edist X.carrier (intrinsicPseudoMetric X).toEDist
  let dY := @edist Y.carrier (intrinsicPseudoMetric Y).toEDist
  obtain ⟨rX, hrX, hdX⟩ := projection_local_distance X z
  obtain ⟨rY, hrY, hdY⟩ := projection_local_distance Y (g z)
  have hnear : ∀ᶠ w in 𝓝 z, g w ∈ Metric.ball (g z) rY :=
    g.continuous.continuousAt.tendsto.eventually (Metric.ball_mem_nhds (g z) hrY)
  filter_upwards [Metric.ball_mem_nhds z hrX, hnear] with w hw hgw
  have hdist : edist (g z) (g w) = edist z w := calc
    _ = dY (Y.projection (g z)) (Y.projection (g w)) :=
      (hdY (g z) (Metric.mem_ball_self hrY) (g w) hgw).symm
    _ = dY (F (X.projection z)) (F (X.projection w)) := congrArg₂ dY (hg z) (hg w)
    _ = dX (X.projection z) (X.projection w) := hF (X.projection z) (X.projection w)
    _ = edist z w := hdX z (Metric.mem_ball_self hrX) w hw
  simpa only [edist_dist, ENNReal.toReal_ofReal dist_nonneg] using
    congrArg ENNReal.toReal hdist

/-- Nonexpansion of both lifts makes the paired half-plane homeomorphism a
native isometry. -/
theorem lift_isometry (X Y : Surface) (F : X.carrier ≃ₜ Y.carrier)
    (hF : @Isometry X.carrier Y.carrier (intrinsicPseudoMetric X) (intrinsicPseudoMetric Y) F)
    (g : ℍ ≃ₜ ℍ)
    (hg : ∀ z, Y.projection (g z) = F (X.projection z))
    (hk : ∀ z, X.projection (g.symm z) = F.symm (Y.projection z)) : Isometry g := by
  have hFi : @Isometry Y.carrier X.carrier (intrinsicPseudoMetric Y)
      (intrinsicPseudoMetric X) F.symm := by
    intro x y
    simpa only [F.apply_symm_apply] using (hF (F.symm x) (F.symm y)).symm
  apply Isometry.of_dist_eq
  intro z w
  apply le_antisymm
  · exact ThinPartDeckMetric.nonexpanding g g.continuous (lift_local_distance X Y F hF g hg) z w
  · have hle := ThinPartDeckMetric.nonexpanding g.symm g.symm.continuous
      (lift_local_distance Y X F.symm hFi g.symm hk) (g z) (g w)
    simpa only [g.symm_apply_apply] using hle

end Bolza.PaperSkeleton.IsometricLiftMetric
