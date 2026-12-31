/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThinPartAutomorphismLift
public import Mathlib.Analysis.Complex.Schwarz
public import Mathlib.Analysis.SpecialFunctions.Artanh

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Bolza.ThinPartCayleySchwarz
open Topology Set Filter Metric
open scoped UpperHalfPlane ComplexConjugate ContDiff Manifold
local notation "C" => 𝓘(ℂ,ℂ)

/-- Literal Cayley coordinate centered at the actual upper-half-plane point. -/
def toDisk (z : ℍ) (w : ℂ) : ℂ := (w-(z:ℂ))/(w-conj (z:ℂ))

/-- Its literal rational inverse before restricting to the open unit disk. -/
def inverseExpr (z : ℍ) (u : ℂ) : ℂ := ((z:ℂ)-u*conj (z:ℂ))/(1-u)

theorem denominator_ne (z w : ℍ) : (w:ℂ)-conj (z:ℂ)≠0 := by
  intro he
  have hh := congrArg Complex.im he
  simp only [Complex.sub_im,Complex.conj_im,Complex.zero_im,UpperHalfPlane.coe_im] at hh
  linarith [z.im_pos,w.im_pos]

theorem toDisk_norm (z w : ℍ) : ‖toDisk z w‖=Real.tanh (dist w z/2) := by
  rw [toDisk,norm_div,← dist_eq_norm,← dist_eq_norm]
  exact (UpperHalfPlane.tanh_half_dist w z).symm

theorem toDisk_lt (z w : ℍ) : ‖toDisk z w‖<1 := by
  rw [toDisk_norm]
  exact Real.tanh_lt_one _

theorem one_sub_ne (u : ℂ) (hu : ‖u‖<1) : 1-u≠0 := by
  intro he
  have he' : u=1 := (sub_eq_zero.mp he).symm
  rw [he',norm_one] at hu
  exact (lt_irrefl 1) hu

theorem inverseExpr_im (z : ℍ) (u : ℂ) :
    (inverseExpr z u).im=z.im*(1-Complex.normSq u)/Complex.normSq (1-u) := by
  rw [inverseExpr,Complex.div_im]
  simp only [Complex.sub_re,Complex.sub_im,Complex.mul_re,Complex.mul_im,
    Complex.conj_re,Complex.conj_im,Complex.one_re,Complex.one_im,Complex.normSq_apply,UpperHalfPlane.coe_im,UpperHalfPlane.coe_re]
  congr 1
  ring

theorem inverseExpr_pos (z : ℍ) (u : ℂ) (hu : ‖u‖<1) : 0<(inverseExpr z u).im := by
  rw [inverseExpr_im]
  have hs : Complex.normSq u<1 := by rw [Complex.normSq_eq_norm_sq]; nlinarith [norm_nonneg u]
  exact div_pos (mul_pos z.im_pos (sub_pos.mpr hs)) (Complex.normSq_pos.mpr (one_sub_ne u hu))

def fromDisk (z : ℍ) (u : ℂ) : ℍ :=
  if hu : ‖u‖<1 then ⟨inverseExpr z u,inverseExpr_pos z u hu⟩ else z

theorem fromDisk_coe (z : ℍ) (u : ℂ) (hu : ‖u‖<1) :
    (fromDisk z u:ℂ)=inverseExpr z u := by simp [fromDisk,hu]

theorem fromDisk_zero (z : ℍ) : fromDisk z 0=z := by
  apply UpperHalfPlane.ext
  rw [fromDisk_coe z 0 (by norm_num)]
  simp [inverseExpr]

theorem fromDisk_toDisk (z w : ℍ) : fromDisk z (toDisk z w)=w := by
  apply UpperHalfPlane.ext
  rw [fromDisk_coe z _ (toDisk_lt z w)]
  unfold inverseExpr
  apply (div_eq_iff (one_sub_ne _ (toDisk_lt z w))).mpr
  unfold toDisk
  field_simp [denominator_ne z w]
  <;> ring

theorem inverseExpr_analyticAt (z : ℍ) (u : ℂ) (hu : ‖u‖<1) :
    ContDiffAt ℂ ω (inverseExpr z) u := by
  exact (contDiffAt_const.sub (contDiffAt_id.mul contDiffAt_const)).div
    (contDiffAt_const.sub contDiffAt_id) (one_sub_ne u hu)

theorem fromDisk_ofComplex (z : ℍ) (u : ℂ) (hu : ‖u‖<1) :
    fromDisk z u=UpperHalfPlane.ofComplex (inverseExpr z u) := by
  apply UpperHalfPlane.ext
  rw [fromDisk_coe z u hu,UpperHalfPlane.ofComplex_apply_of_im_pos (inverseExpr_pos z u hu)]

theorem fromDisk_analyticAt (z : ℍ) (u : ℂ) (hu : ‖u‖<1) :
    ContMDiffAt C C ω (fromDisk z) u := by
  have he : fromDisk z =ᶠ[𝓝 u] UpperHalfPlane.ofComplex ∘ inverseExpr z := by
    filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hu] with v hv
    exact fromDisk_ofComplex z v hv
  have hh := (UpperHalfPlane.contMDiffAt_ofComplex (n := ω) (inverseExpr_pos z u hu)).comp u
    (inverseExpr_analyticAt z u hu).contMDiffAt
  exact hh.congr_of_eventuallyEq he

theorem toDisk_analytic (z : ℍ) : ContMDiff C C ω (fun w : ℍ => toDisk z w) := by
  intro w
  have hh : ContDiffAt ℂ ω (toDisk z) (w:ℂ) :=
    (contDiffAt_id.sub contDiffAt_const).div (contDiffAt_id.sub contDiffAt_const) (denominator_ne z w)
  exact hh.contMDiffAt.comp w (UpperHalfPlane.contMDiff_coe w)

/-- The actual holomorphic map conjugated by its literal centered Cayley coordinates. -/
def normalized (F : ℍ → ℍ) (z : ℍ) (u : ℂ) : ℂ := toDisk (F z) (F (fromDisk z u))

theorem normalized_differentiable (F : ℍ → ℍ) (hF : ContMDiff C C ω F) (z : ℍ) :
    DifferentiableOn ℂ (normalized F z) (ball 0 1) := by
  intro u hu
  have hu' : ‖u‖<1 := by simpa only [mem_ball,dist_zero_right] using hu
  have hh := (toDisk_analytic (F z) (F (fromDisk z u))).comp u
    ((hF (fromDisk z u)).comp u (fromDisk_analyticAt z u hu'))
  exact ((contMDiffAt_iff_contDiffAt.mp hh).differentiableAt (by simp)).differentiableWithinAt

theorem normalized_maps (F : ℍ → ℍ) (z : ℍ) :
    MapsTo (normalized F z) (ball 0 1) (closedBall 0 1) := by
  intro u hu
  exact mem_closedBall_zero_iff.mpr (toDisk_lt (F z) (F (fromDisk z u))).le

theorem normalized_zero (F : ℍ → ℍ) (z : ℍ) : normalized F z 0=0 := by
  simp [normalized,fromDisk_zero,toDisk]

/-- Schwarz contraction is proved for the actual Cayley-conjugated map. -/
theorem norm_toDisk_le (F : ℍ → ℍ) (hF : ContMDiff C C ω F) (z w : ℍ) :
    ‖toDisk (F z) (F w)‖≤‖toDisk z w‖ := by
  have hh := Complex.norm_le_norm_of_mapsTo_ball (normalized_differentiable F hF z)
    (normalized_maps F z) (normalized_zero F z) (toDisk_lt z w)
  simpa only [normalized,fromDisk_toDisk] using hh

/-- Applying Schwarz to the actual inverse gives equality, without a supplied
hyperbolic metric law or a Möbius representation. -/
theorem norm_toDisk_eq (F : Diffeomorph C C ℍ ℍ ω) (z w : ℍ) :
    ‖toDisk (F z) (F w)‖=‖toDisk z w‖ := by
  apply le_antisymm (norm_toDisk_le F F.contMDiff z w)
  simpa only [F.symm_apply_apply] using norm_toDisk_le F.symm F.symm.contMDiff (F z) (F w)

/-- The actual biholomorphic upper-half-plane automorphism preserves the original
hyperbolic distance. Both directions of holomorphicity are used. -/
theorem isometry (F : Diffeomorph C C ℍ ℍ ω) : Isometry F := by
  apply isometry_iff_dist_eq.mpr
  intro z w
  have hh := norm_toDisk_eq F z w
  rw [toDisk_norm,toDisk_norm] at hh
  have he := Real.tanh_injective hh
  linarith [dist_comm z w,dist_comm (F z) (F w)]

/-- Native hyperbolic isometry with exactly the given actual biholomorphic point map. -/
def nativeIsometry (F : Diffeomorph C C ℍ ℍ ω) : ℍ ≃ᵢ ℍ :=
  { F.toEquiv with isometry_toFun := isometry F }

theorem nativeIsometry_apply (F : Diffeomorph C C ℍ ℍ ω) (z : ℍ) : nativeIsometry F z=F z := rfl

section SourceLift
variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold C ω M]
    (pr : ℍ → M) (cov : IsCoveringMap pr) (sm : IsLocalDiffeomorph C C ω pr)

/-- The actual prescribed biholomorphic source lift is now a constructed native
hyperbolic isometry, not an assumed lift or supplied metric law. -/
def nativeLift (F : Diffeomorph C C M M ω) (a b : ℍ) (hab : F (pr a)=pr b) : ℍ ≃ᵢ ℍ :=
  nativeIsometry (ThinPartAutomorphismLift.holomorphicDiffeomorph pr cov sm F a b hab)

theorem nativeLift_projection (F : Diffeomorph C C M M ω) (a b : ℍ) (hab : F (pr a)=pr b) (z : ℍ) :
    pr (nativeLift pr cov sm F a b hab z)=F (pr z) :=
  ThinPartAutomorphismLift.homeomorph_projection pr cov F.toHomeomorph a b hab z

include cov sm in
/-- Actual surjective complex analytic H-cover data construct a native lift of
every actual biholomorphic source automorphism. -/
theorem exists_nativeLift (surj : Function.Surjective pr) (F : Diffeomorph C C M M ω) :
    ∃ g : ℍ ≃ᵢ ℍ,∀ z,pr (g z)=F (pr z) := by
  obtain ⟨b,hb⟩ := surj (F (pr UpperHalfPlane.I))
  exact ⟨nativeLift pr cov sm F UpperHalfPlane.I b hb.symm,
    nativeLift_projection pr cov sm F UpperHalfPlane.I b hb.symm⟩
end SourceLift

open scoped MatrixGroups in
/-- The literal SL2 action is complex analytic by its rational formula. -/
theorem sl2_holomorphic (p : SL(2,ℝ)) :
    ContMDiff C C ω (ThinPartUniformizingAction.nativeSL2 p) := by
  change ContMDiff C C ω (fun z : ℍ => p • z)
  exact UpperHalfPlane.contMDiff_smul
    (g := Matrix.SpecialLinearGroup.mapGL ℝ p) (by simp)

open scoped MatrixGroups in
def sl2Diffeomorph (p : SL(2,ℝ)) : Diffeomorph C C ℍ ℍ ω where
  toEquiv := (ThinPartUniformizingAction.nativeSL2 p).toEquiv
  contMDiff_toFun := sl2_holomorphic p
  contMDiff_invFun := sl2_holomorphic p⁻¹

/-- A genuine nonidentity biholomorphic instance is checked through the new
Schwarz rigidity construction, with actual unit hyperbolic displacement. -/
theorem nonidentity_model : ∃ F : Diffeomorph C C ℍ ℍ ω,
    dist UpperHalfPlane.I (nativeIsometry F UpperHalfPlane.I)=1 ∧
    nativeIsometry F UpperHalfPlane.I≠UpperHalfPlane.I := by
  let F := sl2Diffeomorph (ThinPartUniformizingAction.periodMatrix 1)
  have hd : dist UpperHalfPlane.I (nativeIsometry F UpperHalfPlane.I)=1 :=
    ThinPartUniformizingAction.periodMatrix_displacement 1 (by norm_num)
  refine ⟨F,hd,?_⟩
  intro he
  rw [he,dist_self] at hd
  norm_num at hd

/-- The actual imaginary-axis reflection as a native distance isometry. -/
def reflection : ℍ ≃ᵢ ℍ := by
  have him (u : ℍ) : (UpperHalfPlane.J • u).im=u.im := by
    change Complex.im ((UpperHalfPlane.J • u : ℍ):ℂ)=_
    rw [UpperHalfPlane.coe_J_smul]
    simp
  have hi : Isometry (fun u : ℍ => UpperHalfPlane.J • u) := by
    apply Isometry.of_dist_eq
    intro a b
    rw [UpperHalfPlane.dist_eq,UpperHalfPlane.dist_eq,him,him]
    have hd : dist ((UpperHalfPlane.J • a : ℍ):ℂ) ((UpperHalfPlane.J • b : ℍ):ℂ)=dist (a:ℂ) (b:ℂ) := by
      rw [UpperHalfPlane.coe_J_smul,UpperHalfPlane.coe_J_smul]
      simp
    rw [hd]
  exact { toEquiv := MulAction.toPerm UpperHalfPlane.J,isometry_toFun := hi }

theorem reflection_involutive (z : ℍ) : reflection (reflection z)=z := by
  apply UpperHalfPlane.ext
  change ((UpperHalfPlane.J • (UpperHalfPlane.J • z) : ℍ):ℂ)=(z:ℂ)
  rw [UpperHalfPlane.coe_J_smul,UpperHalfPlane.coe_J_smul]
  simp

/-- Actual complex analyticity after the literal native reflection gives the
orientation-reversing metric law, without treating reflection as holomorphic. -/
theorem reflected_isometry (L : ℍ ≃ₜ ℍ)
    (hf : ContMDiff C C ω (fun z => L (reflection z)))
    (hb : ContMDiff C C ω (fun z => reflection (L.symm z))) : Isometry L := by
  let F : Diffeomorph C C ℍ ℍ ω :=
    { toEquiv := {
        toFun := fun z => L (reflection z)
        invFun := fun z => reflection (L.symm z)
        left_inv := by
          intro z
          change reflection (L.symm (L (reflection z)))=z
          rw [L.symm_apply_apply,reflection_involutive]
        right_inv := by
          intro z
          change L (reflection (reflection (L.symm z)))=z
          rw [reflection_involutive,L.apply_symm_apply] }
      contMDiff_toFun := hf
      contMDiff_invFun := hb }
  have hi := (isometry F).comp reflection.isometry
  have he : (fun z => F (reflection z))=(L : ℍ → ℍ) := by
    funext z
    change L (reflection (reflection z))=L z
    rw [reflection_involutive]
  exact he ▸ hi

end Bolza.ThinPartCayleySchwarz
