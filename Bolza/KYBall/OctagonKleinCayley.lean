/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.KleinDiskCoframe
import Bolza.KYBall.KleinOctagonMirrorBijection
import Bolza.R2EOctagonBelyiSide.SectorReflection
import Bolza.ThinPartCayleySchwarz

/-! The reflected arithmetic Klein coordinates have the
Cayley disk coordinate used in the quadrature, with the first axis pointing toward the midpoint. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.KYBall.OctagonKleinCayley

open Set Complex
open scoped UpperHalfPlane ComplexConjugate
open PaperSkeleton.SurfaceTheta.DoubleTrial.KleinDensity (d lift lift_re lift_im project_lift)
open R2EOctagonBelyiSide.SectorReflection (mirror mirror_re mirror_im)
open ThinPartCayleySchwarz (toDisk)
open ThinPartFermi (Plane)
open KleinOctagonSquare (triangle)

private theorem swapped_defect (p : Plane) : d (p.2, p.1) = d p := by
  unfold d
  ring

/-- The inverse of the aligned Klein coordinates, followed by the
imaginary-axis reflection. -/
def reflectedLift (p : Plane) (hp : 0 < d p) : ℍ :=
  mirror (lift (p.2, p.1) (by rwa [swapped_defect]))

theorem coordinates_reflectedLift (p : Plane) (hp : 0 < d p) :
    KleinOctagonMirrors.coordinates (mirror (reflectedLift p hp)) = p := by
  unfold reflectedLift
  rw [R2EOctagonBelyiSide.SectorReflection.mirror_mirror]
  unfold KleinOctagonMirrors.coordinates
  rw [project_lift] <;> rfl

theorem cayley_reflectedLift (p : Plane) (hp : 0 < d p) :
    toDisk UpperHalfPlane.I (reflectedLift p hp) = KleinDiskCoframe.diskPoint p := by
  let s := Real.sqrt (d p)
  have hs : 0 < s := Real.sqrt_pos.mpr hp
  have hs2 : s ^ 2 = 1 - p.1 ^ 2 - p.2 ^ 2 := by
    rw [Real.sq_sqrt hp.le]
    unfold d
    ring
  have hd : 0 < 1 - p.1 :=
    PaperSkeleton.SurfaceTheta.DoubleTrial.KleinDensity.denominator_pos
      (p.2, p.1) (by rwa [swapped_defect])
  have hz : ((reflectedLift p hp : ℍ) : ℂ) =
      Complex.mk (-p.2 / (1 - p.1)) (s / (1 - p.1)) := by
    unfold reflectedLift
    apply Complex.ext
    · rw [UpperHalfPlane.coe_re, mirror_re, lift_re]
      change -(p.2 / (1 - p.1)) = _
      rw [neg_div] <;> rfl
    · rw [UpperHalfPlane.coe_im, mirror_im, lift_im]
      change Real.sqrt (d (p.2, p.1)) / (1 - p.1) = _
      rw [swapped_defect] <;> rfl
  have hI : (UpperHalfPlane.I : ℂ) = I := rfl
  have hn : ((reflectedLift p hp : ℍ) : ℂ) + I ≠ 0 := by
    intro h
    have hi := congrArg Complex.im h
    change (reflectedLift p hp).im + 1 = 0 at hi
    linarith [(reflectedLift p hp).im_pos]
  unfold toDisk KleinDiskCoframe.diskPoint
  rw [hI, Complex.conj_I, sub_neg_eq_add]
  apply (div_eq_div_iff hn (by exact_mod_cast (show (1 : ℝ) + s ≠ 0 by positivity))).mpr
  rw [hz]
  apply Complex.ext
  · simp only [Complex.sub_re, Complex.add_re, Complex.add_im, Complex.mul_re,
       Complex.ofReal_re, Complex.ofReal_im, Complex.sub_im, I_re, I_im]
    field_simp [hd.ne'] <;> ring
  · simp only [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
      Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, I_re, I_im]
    field_simp [hd.ne']
    linear_combination hs2

end Bolza.KYBall.OctagonKleinCayley

#print axioms Bolza.KYBall.OctagonKleinCayley.coordinates_reflectedLift
#print axioms Bolza.KYBall.OctagonKleinCayley.cayley_reflectedLift
