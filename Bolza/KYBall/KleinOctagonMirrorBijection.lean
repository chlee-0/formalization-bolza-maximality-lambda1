/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.KleinOctagonMirrors

/-! The aligned Klein coordinates give a bijection between the open
mirror region and the triangle used by the octagon quadrature. -/

noncomputable section
set_option autoImplicit false
open scoped UpperHalfPlane

namespace Bolza.KYBall.KleinOctagonMirrorBijection

open KleinOctagonSquare (chi triangle)
open KleinOctagonMirrors (coordinates region mem_region_iff)
open PaperSkeleton.SurfaceTheta.DoubleTrial.KleinDensity (d project lift project_d_pos)

/-- The whole quadrature triangle lies in the open Klein disk. -/
theorem triangle_d_pos {p : ThinPartFermi.Plane} (hp : p ∈ triangle) : 0 < d p := by
  change 0 < p.1 ∧ p.1 < Real.sqrt chi ∧ 0 < p.2 ∧ p.2 < chi * p.1 at hp
  obtain ⟨hx, hx_bnd, hy, hy_bnd⟩ := hp
  have hchi : 0 < chi := Real.sqrt_pos.mp (hx.trans hx_bnd)
  have hchi_half : chi < 1 / 2 := by
    have hroot : Real.sqrt 2 < (3 : ℝ) / 2 :=
      (sq_lt_sq₀ (Real.sqrt_nonneg 2) (by norm_num)).mp (by
        rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
        norm_num)
    unfold chi
    linarith only [hroot]
  have hx_sq : p.1 ^ 2 < chi := by
    rw [← Real.sq_sqrt hchi.le]
    exact (sq_lt_sq₀ hx.le (Real.sqrt_nonneg chi)).mpr hx_bnd
  have hyx : p.2 < p.1 :=
    hy_bnd.trans (by simpa only [one_mul] using
      mul_lt_mul_of_pos_right (show chi < 1 by linarith only [hchi_half]) hx)
  have hy_sq : p.2 ^ 2 < p.1 ^ 2 := (sq_lt_sq₀ hy.le hx.le).mpr hyx
  unfold d
  nlinarith only [hx_sq, hy_sq, hchi_half]

private theorem project_injective : Function.Injective project := by
  intro z w hzw
  let inverse : {p : ThinPartFermi.Plane // 0 < d p} → ℍ :=
    fun p => lift p.val p.property
  have he : (⟨project z, project_d_pos z⟩ : {p : ThinPartFermi.Plane // 0 < d p}) =
      ⟨project w, project_d_pos w⟩ := Subtype.ext hzw
  have h := congrArg inverse he
  change lift (project z) (project_d_pos z) = lift (project w) (project_d_pos w) at h
  simpa only [PaperSkeleton.SurfaceTheta.DoubleTrial.KleinDensity.lift_project] using h

/-- The inverse is the existing Klein lift with the two axes exchanged. -/
theorem coordinates_bijOn : Set.BijOn coordinates region triangle := by
  refine ⟨fun z hz => (mem_region_iff z).mp hz, ?_, ?_⟩
  · intro z _ w _ hzw
    apply project_injective
    exact Prod.ext (congrArg Prod.snd hzw) (congrArg Prod.fst hzw)
  · intro p hp
    have hpos : 0 < d (p.2, p.1) := by
      have h := triangle_d_pos hp
      unfold d at h
      change 0 < 1 - p.2 * p.2 - p.1 * p.1
      linarith only [h]
    let z := lift (p.2, p.1) hpos
    have hz : coordinates z = p := by
      unfold coordinates z
      rw [PaperSkeleton.SurfaceTheta.DoubleTrial.KleinDensity.project_lift]
    refine ⟨z, (mem_region_iff z).mpr ?_, hz⟩
    rwa [hz]

end Bolza.KYBall.KleinOctagonMirrorBijection

#print axioms Bolza.KYBall.KleinOctagonMirrorBijection.triangle_d_pos
#print axioms Bolza.KYBall.KleinOctagonMirrorBijection.coordinates_bijOn
