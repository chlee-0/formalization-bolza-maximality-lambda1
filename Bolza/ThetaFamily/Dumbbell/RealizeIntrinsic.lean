/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.IsometricLift
public import Bolza.ThetaFamily.OrbitSurface.NativeTransport
import Bolza.PaperSkeleton.Straightening.Simplicity
import Bolza.ThinPartDeckMetric

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.ThetaFamily.Dumbbell.RealizeIntrinsic

open scoped UpperHalfPlane ENNReal
open Filter Metric Topology
open PaperSkeleton.Model
open PaperSkeleton.ClosedGeodesicsLoops (projection_local_distance projection_invariant)
open PaperSkeleton.IsometricLift (exists_liftHomeomorph)
open PaperSkeleton.Straightening.Simplicity (projection_eq_iff_deck)
open ThetaFamily.OrbitSurface.NativeTransport (projection_intrinsic_edist)

private theorem lift_local_distance (X Y : Surface) (F : X.carrier ≃ₜ Y.carrier)
    (hF : ∀ x, ∀ᶠ y in 𝓝 x,
      @edist _ (intrinsicPseudoMetric Y).toEDist (F x) (F y) =
        @edist _ (intrinsicPseudoMetric X).toEDist x y)
    (g : ℍ ≃ₜ ℍ) (hg : ∀ z, Y.projection (g z) = F (X.projection z)) (z : ℍ) :
    ∀ᶠ w in 𝓝 z, dist (g z) (g w) = dist z w := by
  obtain ⟨rX, hrX, hX⟩ := projection_local_distance X z
  obtain ⟨rY, hrY, hY⟩ := projection_local_distance Y (g z)
  have hnear := g.continuous.continuousAt.tendsto.eventually (ball_mem_nhds (g z) hrY)
  have hlocal := ((PaperSkeleton.ClosedGeodesicsLoops.projection_continuous X).continuousAt
    (x := z)).tendsto.eventually (hF (X.projection z))
  filter_upwards [ball_mem_nhds z hrX, hnear, hlocal] with w hw hgw hl
  have he : edist (g z) (g w) = edist z w := by
    rw [← hY (g z) (mem_ball_self hrY) (g w) hgw, hg z, hg w, hl,
      hX z (mem_ball_self hrX) w hw]
  simpa only [edist_dist, ENNReal.toReal_ofReal dist_nonneg] using
    congrArg ENNReal.toReal he

private theorem lift_isometry_of_local_distance (g : ℍ ≃ₜ ℍ)
    (hg : ∀ z, ∀ᶠ w in 𝓝 z, dist (g z) (g w) = dist z w) : Isometry g := by
  have hi (z : ℍ) : ∀ᶠ w in 𝓝 z, dist (g.symm z) (g.symm w) = dist z w := by
    have he := g.symm.continuous.continuousAt.tendsto.eventually (hg (g.symm z))
    filter_upwards [he] with w hw
    simpa only [g.apply_symm_apply] using hw.symm
  apply Isometry.of_dist_eq
  intro z w
  apply le_antisymm
  · exact ThinPartDeckMetric.nonexpanding g g.continuous hg z w
  · simpa only [g.symm_apply_apply] using
      ThinPartDeckMetric.nonexpanding g.symm g.symm.continuous hi (g z) (g w)

private theorem projected_edist_le (X Y : Surface) (F : X.carrier ≃ₜ Y.carrier)
    (g : ℍ → ℍ) (hg : Isometry g) (hproj : ∀ z, Y.projection (g z) = F (X.projection z))
    (z w : ℍ) :
    @edist _ (intrinsicPseudoMetric Y).toEDist (F (X.projection z)) (F (X.projection w)) ≤
      @edist _ (intrinsicPseudoMetric X).toEDist (X.projection z) (X.projection w) := by
  rw [← hproj z, ← hproj w, projection_intrinsic_edist, projection_intrinsic_edist]
  apply le_iInf
  intro k
  have hk : Y.projection (g w) = Y.projection (g ((k : ℍ ≃ᵢ ℍ) w)) := by
    rw [hproj, hproj, projection_invariant]
  obtain ⟨m, hm⟩ := (projection_eq_iff_deck Y _ _).mp hk
  calc
    _ ≤ edist (g z) ((m : ℍ ≃ᵢ ℍ) (g w)) := iInf_le _ m
    _ = edist z ((k : ℍ ≃ᵢ ℍ) w) := by rw [hm, hg.edist_eq]

/-- Local intrinsic distance preservation by a homeomorphism of supplied
surfaces implies global intrinsic distance preservation. The native lift
preserves distance and identifies the two orbit fibers. -/
theorem isometric_of_local_distance (X Y : Surface) (F : X.carrier ≃ₜ Y.carrier)
    (hF : ∀ x, ∀ᶠ y in 𝓝 x,
      @edist _ (intrinsicPseudoMetric Y).toEDist (F x) (F y) =
        @edist _ (intrinsicPseudoMetric X).toEDist x y) : Isometric X Y := by
  let a := UpperHalfPlane.I
  obtain ⟨b, hb⟩ := projection_surjective Y (F (X.projection a))
  obtain ⟨g, _, hg, hk⟩ := exists_liftHomeomorph X Y F a b hb.symm
  have hgi := lift_isometry_of_local_distance g (lift_local_distance X Y F hF g hg)
  have hginv : Isometry g.symm := by
    intro z w
    simpa only [g.apply_symm_apply] using (hgi.edist_eq (g.symm z) (g.symm w)).symm
  refine ⟨@IsometryEquiv.mk _ _ (intrinsicPseudoMetric X) (intrinsicPseudoMetric Y)
    F.toEquiv (fun x y => ?_)⟩
  obtain ⟨z, rfl⟩ := projection_surjective X x
  obtain ⟨w, rfl⟩ := projection_surjective X y
  apply le_antisymm (projected_edist_le X Y F g hgi hg z w)
  simpa only [hg, F.symm_apply_apply] using
    projected_edist_le Y X F.symm g.symm hginv hk (g z) (g w)

end Bolza.ThetaFamily.Dumbbell.RealizeIntrinsic
