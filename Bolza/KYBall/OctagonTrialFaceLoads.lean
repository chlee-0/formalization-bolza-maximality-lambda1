/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.OctagonTrialFaceJets
import Bolza.KYBall.KleinHomogeneousLoad
import Batteries.Tactic.OpenPrivate

/-! Transport the literal native load across the three marked reference faces. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Bolza.KYBall.OctagonTrialFaceLoads

open scoped ContDiff
open ThinPartFermi (Plane)
open ThinPartCoordinateChambers (V Label motion motion_apply sign)
open OctagonTrialFaceJets (columns)
open OctagonTrialColumns (column column_contDiffAt swapZX swapXY swapXY_defect)
open OctagonTrialBoundary (axisReflection)
open KleinTrialLaplacian (laplacian)
open KleinHomogeneousLoad (laplacian_axisReflection laplacian_swapZX laplacian_swapXY laplacian_neg)
open PaperSkeleton.SurfaceTheta.DoubleTrial.KleinDensity (d)

open private swapZX_preserves_disk from Bolza.KYBall.KleinHomogeneousLoad
open private swapZX_contDiffAt from Bolza.KYBall.OctagonTrialColumns

def load (p : Plane) : V := fun j => laplacian (fun q => columns q j) p

private theorem laplacian_sign {p : Plane} {g : Plane → ℝ} (hp : 0 < d p)
    (hg : ContDiffAt ℝ 2 g p) (b : Bool) :
    laplacian (fun q => sign b * g q) p = sign b * laplacian g p := by
  cases b
  · simp [sign]
  · simpa only [sign, if_true, neg_one_mul] using laplacian_neg hp hg

/-- The scalar load obeys the identical signed readout as the branch value. -/
theorem laplacian_motion {p : Plane} (hp : 0 < d p) (l : Label) (i : Fin 3) :
    laplacian (fun q => motion l (columns q) i) p = motion l (load p) i := by
  simpa only [motion_apply, columns, load] using
    laplacian_sign hp (column_contDiffAt hp (l.1 i + 2)) (l.2 i)

private theorem laplacian_motion_of_reflection {T : Plane → Plane} {p : Plane}
    (hp : 0 < d p) (hp' : 0 < d (T p)) (hT : ContDiffAt ℝ 2 T p)
    (hCov : ∀ g : Plane → ℝ, ContDiffAt ℝ 2 g (T p) →
      laplacian (g ∘ T) p = laplacian g (T p)) (l : Label) (i : Fin 3) :
    laplacian (fun q => motion l (columns (T q)) i) p = motion l (load (T p)) i := by
  let g : Plane → ℝ := fun q => column q (l.1 i + 2)
  have hG : ContDiffAt ℝ 2 g (T p) := column_contDiffAt hp' (l.1 i + 2)
  change laplacian (fun q => sign (l.2 i) * (g ∘ T) q) p =
    sign (l.2 i) * laplacian g (T p)
  rw [laplacian_sign hp (hG.comp p hT), hCov g hG]

theorem laplacian_axis_motion {p : Plane} (hp : 0 < d p) (l : Label) (i : Fin 3) :
    laplacian (fun q => motion l (columns (axisReflection q)) i) p =
      motion l (load (axisReflection p)) i := by
  have hp' : 0 < d (axisReflection p) := by simpa [d, axisReflection] using hp
  have hT : ContDiffAt ℝ 2 axisReflection p := by unfold axisReflection; fun_prop
  exact laplacian_motion_of_reflection hp hp' hT (fun _ => laplacian_axisReflection hp) l i

theorem laplacian_circle_motion {p : Plane} (hp : 0 < d p) (l : Label) (i : Fin 3) :
    laplacian (fun q => motion l (columns (swapZX q)) i) p =
      motion l (load (swapZX p)) i :=
  laplacian_motion_of_reflection hp (swapZX_preserves_disk hp) (swapZX_contDiffAt hp)
    (fun _ => laplacian_swapZX hp) l i

theorem laplacian_oblique_motion {p : Plane} (hp : 0 < d p) (l : Label) (i : Fin 3) :
    laplacian (fun q => motion l (columns (swapXY q)) i) p =
      motion l (load (swapXY p)) i := by
  have hp' : 0 < d (swapXY p) := by rwa [swapXY_defect]
  have hT : ContDiffAt ℝ 2 swapXY p := by unfold swapXY; fun_prop
  exact laplacian_motion_of_reflection hp hp' hT (fun _ => laplacian_swapXY hp) l i

end Bolza.KYBall.OctagonTrialFaceLoads

#print axioms Bolza.KYBall.OctagonTrialFaceLoads.laplacian_motion
#print axioms Bolza.KYBall.OctagonTrialFaceLoads.laplacian_axis_motion
#print axioms Bolza.KYBall.OctagonTrialFaceLoads.laplacian_circle_motion
#print axioms Bolza.KYBall.OctagonTrialFaceLoads.laplacian_oblique_motion
