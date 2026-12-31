/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThinPartSourceOrientation

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Bolza.ThinPartNativeClassification
open Topology Set Filter
open scoped UpperHalfPlane ContDiff Manifold MatrixGroups Bundle
open ThinPartFermi ThinPartIsometryAnalytic ThinPartUniformizingAction

/-- The literal reflection in the imaginary axis. -/
def reflect (z : ℍ) : ℍ := ⟨⟨-z.re,z.im⟩,z.im_pos⟩

theorem reflect_coordinates (z : ℍ) : (reflect z).re = -z.re ∧ (reflect z).im = z.im :=
  ⟨rfl,rfl⟩

theorem reflect_involutive (z : ℍ) : reflect (reflect z) = z := by
  apply UpperHalfPlane.ext
  apply Complex.ext <;> simp [reflect]

/-- Fixing the two imaginary anchors determines height everywhere. -/
theorem fixed_height (g : ℍ ≃ᵢ ℍ) (hI : g UpperHalfPlane.I = UpperHalfPlane.I)
    (hH : g highAnchor = highAnchor) (z : ℍ) : (g z).im = z.im := by
  have hi : g.symm UpperHalfPlane.I = UpperHalfPlane.I := by
    exact (congrArg g.symm hI).symm.trans (g.symm_apply_apply _)
  have hh : g.symm highAnchor = highAnchor := by exact (congrArg g.symm hH).symm.trans (g.symm_apply_apply _)
  calc
    (g z).im = height g (z : ℂ) := (height_eq g z).symm
    _ = height (IsometryEquiv.refl ℍ) (z : ℂ) := by simp only [height,denominator,hi,hh]; rfl
    _ = z.im := height_eq (IsometryEquiv.refl ℍ) z

/-- The same two anchors determine the square of the horizontal coordinate. -/
theorem fixed_horizontal_sq (g : ℍ ≃ᵢ ℍ) (hI : g UpperHalfPlane.I = UpperHalfPlane.I)
    (hH : g highAnchor = highAnchor) (z : ℍ) : (g z).re^2 = z.re^2 := by
  have hi : g.symm UpperHalfPlane.I = UpperHalfPlane.I := by exact (congrArg g.symm hI).symm.trans (g.symm_apply_apply _)
  have hp := pull_probe g UpperHalfPlane.I z
  rw [hi] at hp
  have hy := fixed_height g hI hH z
  change ((z.re-0)^2+z.im^2+1^2)/(2*z.im*1) =
    (((g z).re-0)^2+(g z).im^2+1^2)/(2*(g z).im*1) at hp
  rw [hy] at hp
  field_simp [z.im_ne_zero] at hp
  nlinarith

/-- Two fixed imaginary anchors leave exactly identity or imaginary-axis reflection.
The third distance probe makes the alternative global, without choosing pointwise signs. -/
theorem two_anchor_rigidity (g : ℍ ≃ᵢ ℍ) (hI : g UpperHalfPlane.I = UpperHalfPlane.I)
    (hH : g highAnchor = highAnchor) :
    (∀ z, g z = z) ∨ (∀ z, g z = reflect z) := by
  have hy := fixed_height g hI hH
  have hx := fixed_horizontal_sq g hI hH
  have hs : (g sideAnchor).re = 1 ∨ (g sideAnchor).re = -1 := by
    have hh := hx sideAnchor
    change (g sideAnchor).re^2 = (1:ℝ)^2 at hh
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hh with h | h
    · exact Or.inl h
    · exact Or.inr h
  rcases hs with hs | hs
  · left
    intro z
    have he : g sideAnchor = sideAnchor := by
      apply UpperHalfPlane.ext
      apply Complex.ext
      · exact hs
      · exact hy sideAnchor
    have hi : g.symm UpperHalfPlane.I = UpperHalfPlane.I := by exact (congrArg g.symm hI).symm.trans (g.symm_apply_apply _)
    have hh : g.symm sideAnchor = sideAnchor := by exact (congrArg g.symm he).symm.trans (g.symm_apply_apply _)
    apply UpperHalfPlane.ext
    apply Complex.ext
    · calc
        (g z).re = horizontal g (z : ℂ) := (horizontal_eq g z).symm
        _ = horizontal (IsometryEquiv.refl ℍ) (z : ℂ) := by
          simp only [horizontal,height_eq,hi,hh,hy]; rfl
        _ = z.re := horizontal_eq (IsometryEquiv.refl ℍ) z
    · exact hy z
  · right
    intro z
    have hd := congrArg Real.cosh (g.dist_eq z sideAnchor)
    rw [← probe_coe,← probe_coe] at hd
    change (((g z).re-(g sideAnchor).re)^2+(g z).im^2+(g sideAnchor).im^2)/
        (2*(g z).im*(g sideAnchor).im) =
      ((z.re-1)^2+z.im^2+1^2)/(2*z.im*1) at hd
    rw [hs,hy z,hy sideAnchor] at hd
    change (((g z).re-(-1))^2+z.im^2+1^2)/(2*z.im*1) =
      ((z.re-1)^2+z.im^2+1^2)/(2*z.im*1) at hd
    field_simp [z.im_ne_zero] at hd
    apply UpperHalfPlane.ext
    apply Complex.ext
    · change (g z).re = -z.re
      nlinarith [hx z]
    · exact hy z

/-- An actual rotation matrix in SL2, with explicit normalization. -/
def rotation (a b : ℝ) (hab : a^2+b^2=1) : SL(2,ℝ) :=
  ⟨!![a,b;-b,a],by simp [Matrix.det_fin_two]; nlinarith⟩

/-- Literal real and imaginary equations suffice for the actual fractional action. -/
theorem rotation_sends (a b : ℝ) (hab : a^2+b^2=1) (z w : ℍ)
    (hr : a*z.re+b = w.re*(-b*z.re+a)-w.im*(-b*z.im))
    (hi : a*z.im = w.re*(-b*z.im)+w.im*(-b*z.re+a)) :
    nativeSL2 (rotation a b hab) z = w := by
  apply UpperHalfPlane.ext
  change ((rotation a b hab) • z : ℍ).coe = w.coe
  rw [UpperHalfPlane.coe_specialLinearGroup_apply]
  apply (div_eq_iff (UpperHalfPlane.denom_ne_zero
    (Matrix.SpecialLinearGroup.mapGL ℝ (rotation a b hab)) z)).mpr
  apply Complex.ext
  · simpa [rotation,UpperHalfPlane.denom,Complex.mul_re,Complex.mul_im] using hr
  · simpa [rotation,UpperHalfPlane.denom,Complex.mul_re,Complex.mul_im] using hi

theorem rotation_fixes_I (a b : ℝ) (hab : a^2+b^2=1) :
    nativeSL2 (rotation a b hab) UpperHalfPlane.I = UpperHalfPlane.I := by
  apply rotation_sends <;> simp

/-- The exact distance circle through 2i, in literal Cartesian coordinates. -/
theorem anchor_circle (z : ℍ) (hd : dist z UpperHalfPlane.I = dist highAnchor UpperHalfPlane.I) :
    2*(z.re^2+z.im^2+1)=5*z.im := by
  have hh := congrArg Real.cosh hd
  rw [← probe_coe,← probe_coe] at hh
  change ((z.re-0)^2+z.im^2+1^2)/(2*z.im*1)=((0-0)^2+(2:ℝ)^2+1^2)/(2*2*1) at hh
  field_simp [z.im_ne_zero] at hh
  nlinarith

/-- The stabilizer of i acts transitively on the entire distance circle of 2i.
The point i/2 is handled separately when both unnormalized coefficients vanish. -/
theorem rotation_to_anchor (z : ℍ)
    (hz : 2*(z.re^2+z.im^2+1)=5*z.im) :
    ∃ p : SL(2,ℝ), nativeSL2 p UpperHalfPlane.I = UpperHalfPlane.I ∧
      nativeSL2 p highAnchor = z := by
  by_cases hzero : (2*z.im-1)^2+(-z.re)^2=0
  · have hx : z.re=0 := by nlinarith [sq_nonneg (2*z.im-1),sq_nonneg (-z.re)]
    have hy : z.im=1/2 := by nlinarith [sq_nonneg (2*z.im-1),sq_nonneg (-z.re)]
    refine ⟨rotation 0 1 (by norm_num),rotation_fixes_I _ _ _,?_⟩
    apply rotation_sends <;> simp [highAnchor,hx,hy]
  · let r := Real.sqrt ((2*z.im-1)^2+(-z.re)^2)
    have hr : 0<r := Real.sqrt_pos.2 (lt_of_le_of_ne (by positivity) (Ne.symm hzero))
    have hrn : r≠0 := ne_of_gt hr
    have hrr : r^2=(2*z.im-1)^2+(-z.re)^2 := Real.sq_sqrt (by positivity)
    have hab : ((2*z.im-1)/r)^2+(-z.re/r)^2=1 := by
      field_simp [hrn]
      nlinarith
    refine ⟨rotation ((2*z.im-1)/r) (-z.re/r) hab,rotation_fixes_I _ _ _,?_⟩
    apply rotation_sends
    · simp only [highAnchor]
      change (2*z.im-1)/r*0+(-z.re/r) =
        z.re*(-(-z.re/r)*0+(2*z.im-1)/r)-z.im*(-(-z.re/r)*2)
      field_simp [hrn]
      ring
    · change (2*z.im-1)/r*2 =
        z.re*(-(-z.re/r)*2)+z.im*(-(-z.re/r)*0+(2*z.im-1)/r)
      field_simp [hrn]
      nlinarith

/-- Every native isometry is an actual SL2 action, possibly followed at the input
by literal imaginary-axis reflection. This is elementwise classification, not a group lift. -/
theorem classification (g : ℍ ≃ᵢ ℍ) :
    ∃ a : SL(2,ℝ), (∀ z, g z = nativeSL2 a z) ∨
      (∀ z, g z = nativeSL2 a (reflect z)) := by
  let a := (g UpperHalfPlane.I).toSL2R
  have ha : nativeSL2 a UpperHalfPlane.I = g UpperHalfPlane.I :=
    UpperHalfPlane.toSL2R_smul_I _
  let h := (nativeSL2 a)⁻¹*g
  have hi : h UpperHalfPlane.I = UpperHalfPlane.I := by
    change (nativeSL2 a).symm (g UpperHalfPlane.I) = UpperHalfPlane.I
    rw [← ha]
    exact (nativeSL2 a).symm_apply_apply _
  have hd : dist (h highAnchor) UpperHalfPlane.I = dist highAnchor UpperHalfPlane.I := by
    simpa only [hi] using h.dist_eq highAnchor UpperHalfPlane.I
  obtain ⟨p,hpI,hpH⟩ := rotation_to_anchor (h highAnchor) (anchor_circle _ hd)
  let k := (nativeSL2 p)⁻¹*h
  have ki : k UpperHalfPlane.I = UpperHalfPlane.I := by
    change (nativeSL2 p).symm (h UpperHalfPlane.I) = UpperHalfPlane.I
    rw [hi]
    exact (congrArg (nativeSL2 p).symm hpI).symm.trans ((nativeSL2 p).symm_apply_apply _)
  have kh : k highAnchor = highAnchor := by
    change (nativeSL2 p).symm (h highAnchor) = highAnchor
    rw [← hpH]
    exact (nativeSL2 p).symm_apply_apply _
  have reconstruct (z : ℍ) : g z = nativeSL2 (a*p) (k z) := by
    rw [map_mul]
    change g z = nativeSL2 a (nativeSL2 p ((nativeSL2 p).symm ((nativeSL2 a).symm (g z))))
    simp
  refine ⟨a*p,?_⟩
  rcases two_anchor_rigidity k ki kh with hk | hk
  · exact Or.inl (fun z => (reconstruct z).trans (congrArg (nativeSL2 (a*p)) (hk z)))
  · exact Or.inr (fun z => (reconstruct z).trans (congrArg (nativeSL2 (a*p)) (hk z)))

/-- A reflection actually moves the third anchor, so the two rigid alternatives differ. -/
theorem genuine_reflection : reflect sideAnchor ≠ sideAnchor ∧ reflect highAnchor = highAnchor := by
  constructor
  · intro he
    have hh := congrArg UpperHalfPlane.re he
    change (-1:ℝ)=1 at hh
    norm_num at hh
  · apply UpperHalfPlane.ext
    apply Complex.ext <;> norm_num [reflect,highAnchor]

/-- The literal Fermi conjugate of any native isometry. -/
def fermiMap (g : ℍ ≃ᵢ ℍ) (p : Plane) : Plane := inverse 1 (g (lift 1 p))

theorem fermiMap_analytic (g : ℍ ≃ᵢ ℍ) : ContDiff ℝ ω (fermiMap g) := by
  exact contMDiff_iff_contDiff.mp
    ((ThinPartFermiCovering.inverse_analytic 1).comp
      ((isometry_analytic g).comp (ThinPartFermiCovering.lift_analytic 1)))

/-- Signed area under an actual real linear map is its derivative-column determinant. -/
theorem linear_cross (L : Plane →L[ℝ] Plane) (v w : Plane) :
    ThinPartSourceOrientation.cross (L v) (L w) =
      ThinPartSourceOrientation.cross (L (1,0)) (L (0,1))*ThinPartSourceOrientation.cross v w := by
  have hh := ThinPartSourceOrientation.alternating_formula
    (ThinPartSourceOrientation.areaBilin.compl₁₂ L.toLinearMap L.toLinearMap)
    (by intro u; change ThinPartSourceOrientation.cross (L u) (L u)=0
        unfold ThinPartSourceOrientation.cross; ring) v w
  change ThinPartSourceOrientation.cross (L v) (L w) =
    ThinPartSourceOrientation.cross v w *
      ThinPartSourceOrientation.cross (L (1,0)) (L (0,1)) at hh
  exact hh.trans (mul_comm _ _)

/-- A complex multiplier preserves signed real area with its positive norm-square factor. -/
theorem complex_cross (c v w : ℂ) :
    ThinPartSourceOrientation.cross (Complex.equivRealProdCLM (c*v))
      (Complex.equivRealProdCLM (c*w)) =
    Complex.normSq c*ThinPartSourceOrientation.cross (Complex.equivRealProdCLM v)
      (Complex.equivRealProdCLM w) := by
  simp [ThinPartSourceOrientation.cross,Complex.mul_re,Complex.mul_im,Complex.normSq_apply]
  ring

/-- The actual Fermi forward differential has a strictly positive signed area. -/
theorem fermi_cross (p : Plane) :
    0 < ThinPartSourceOrientation.cross (differential 1 p (1,0)) (differential 1 p (0,1)) := by
  have hh := cosh_identity p.1
  have hy := y_positive 1 p
  have hc := Real.cosh_pos p.1
  simp only [differential_apply,ThinPartSourceOrientation.cross]
  simp only [Prod.fst,Prod.snd,mul_one,mul_zero,zero_add,add_zero,one_mul]
  have he : y 1 p / Real.cosh p.1 * y 1 p -
      (-y 1 p * Real.tanh p.1) * (y 1 p * Real.sinh p.1) = y 1 p^2*Real.cosh p.1 := by
    calc
      _ = y 1 p^2*(1/Real.cosh p.1+Real.sinh p.1*Real.tanh p.1) := by ring
      _ = _ := by rw [hh]
  rw [he]
  positivity

def complexDifferential (p : Plane) : Plane →L[ℝ] ℂ :=
  Complex.equivRealProdCLM.symm.toContinuousLinearMap.comp (differential 1 p)

theorem complex_lift_derivative (p : Plane) :
    HasFDerivAt (fun q : Plane => (lift 1 q : ℂ)) (complexDifferential p) p := by
  have hh := Complex.equivRealProdCLM.symm.hasFDerivAt.comp p (coordinates_hasFDerivAt 1 p)
  have he : (fun q : Plane => (lift 1 q : ℂ)) =
      Complex.equivRealProdCLM.symm ∘ coordinates 1 := by
    funext q
    simp [lift,coordinates,Complex.equivRealProdCLM_symm_apply,Function.comp_def]
  rw [he]
  exact hh

/-- The actual holomorphic derivative and the positive Fermi forward determinants
force a positive literal Fermi Jacobian for every SL2 action. -/
theorem nativeSL2_jacobian_pos (a : SL(2,ℝ)) (p : Plane) :
    0 < ThinPartSourceOrientation.jacobian (fermiMap (nativeSL2 a)) p := by
  let d := fermiMap (nativeSL2 a)
  let m := Matrix.SpecialLinearGroup.mapGL ℝ a
  let c : ℂ := m.val.det / UpperHalfPlane.denom m (lift 1 p)^2
  have hm : 0<m.val.det := by simp [m]
  have cn : c≠0 := div_ne_zero (by exact_mod_cast ne_of_gt hm)
    (pow_ne_zero _ (UpperHalfPlane.denom_ne_zero m (lift 1 p)))
  have hc := ((UpperHalfPlane.hasStrictDerivAt_smul hm (lift 1 p)).hasDerivAt.hasFDerivAt.restrictScalars ℝ).comp p
    (complex_lift_derivative p)
  have hd := (complex_lift_derivative (d p)).comp p ((fermiMap_analytic (nativeSL2 a)).differentiable (by simp) p).hasFDerivAt
  have he : (fun q : Plane => ((m • UpperHalfPlane.ofComplex (lift 1 q : ℂ) : ℍ) : ℂ)) =
      (fun q : Plane => (lift 1 (d q) : ℂ)) := by
    funext q
    simp only [UpperHalfPlane.ofComplex_apply]
    change ((a • lift 1 q : ℍ) : ℂ) = (lift 1 (inverse 1 (nativeSL2 a (lift 1 q))) : ℂ)
    rw [inverse_right 1 one_ne_zero]
    rfl
  simp only [Function.comp_def] at hc hd
  rw [he] at hc
  have hf := hc.unique hd
  have hv (v : Plane) : complexDifferential (d p) (fderiv ℝ d p v) = c*complexDifferential p v := by
    have hh := congrArg (fun L : Plane →L[ℝ] ℂ => L v) hf
    simpa [d,c,smul_eq_mul,mul_comm] using hh.symm
  have harea := complex_cross c (complexDifferential p (1,0)) (complexDifferential p (0,1))
  rw [← hv (1,0),← hv (0,1)] at harea
  have hpull (q v : Plane) : Complex.equivRealProdCLM (complexDifferential q v) = differential 1 q v := by
    exact Complex.equivRealProdCLM.apply_symm_apply _
  simp only [hpull] at harea
  rw [linear_cross] at harea
  have hleft := fermi_cross (d p)
  have hright : 0<Complex.normSq c*ThinPartSourceOrientation.cross
      (differential 1 p (1,0)) (differential 1 p (0,1)) :=
    mul_pos (Complex.normSq_pos.mpr cn) (fermi_cross p)
  change 0<ThinPartSourceOrientation.cross (fderiv ℝ d p (1,0)) (fderiv ℝ d p (0,1))
  rw [← harea] at hright
  exact (mul_pos_iff_of_pos_left hleft).mp hright

/-- Literal reflection in Fermi coordinates reverses just the first coordinate. -/
theorem reflect_lift (p : Plane) : reflect (lift 1 p) = lift 1 (-p.1,p.2) := by
  apply UpperHalfPlane.ext
  apply Complex.ext
  · simp [reflect,lift,x,scale,Real.tanh_neg]
  · simp [reflect,lift,y,scale,Real.cosh_neg]

/-- The reflected SL2 alternative has a strictly negative actual Fermi Jacobian. -/
theorem reflected_jacobian_neg (a : SL(2,ℝ)) (p : Plane) :
    ThinPartSourceOrientation.jacobian
      (fun q => inverse 1 (nativeSL2 a (reflect (lift 1 q)))) p < 0 := by
  let r : Plane →L[ℝ] Plane :=
    (-ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)
  have hr (q : Plane) : r q=(-q.1,q.2) := rfl
  have he : (fun q => inverse 1 (nativeSL2 a (reflect (lift 1 q)))) = fermiMap (nativeSL2 a) ∘ r := by
    funext q
    rw [reflect_lift]
    rfl
  rw [he]
  have hd := ((fermiMap_analytic (nativeSL2 a)).differentiable (by simp) (r p)).hasFDerivAt.comp p r.hasFDerivAt
  unfold ThinPartSourceOrientation.jacobian
  rw [hd.fderiv]
  change ThinPartSourceOrientation.cross
    (fderiv ℝ (fermiMap (nativeSL2 a)) (r p) (r (1,0)))
    (fderiv ℝ (fermiMap (nativeSL2 a)) (r p) (r (0,1))) < 0
  rw [linear_cross]
  have hp := nativeSL2_jacobian_pos a (r p)
  change 0<ThinPartSourceOrientation.cross
    (fderiv ℝ (fermiMap (nativeSL2 a)) (r p) (1,0))
    (fderiv ℝ (fermiMap (nativeSL2 a)) (r p) (0,1)) at hp
  simpa [r,ThinPartSourceOrientation.cross] using neg_neg_of_pos hp

/-- A positive actual Fermi Jacobian at one point selects an actual SL2 representative.
This constructs no coherent section of the central sign quotient. -/
theorem positive_classification (g : ℍ ≃ᵢ ℍ) (p : Plane)
    (hp : 0<ThinPartSourceOrientation.jacobian (fermiMap g) p) :
    ∃ a : SL(2,ℝ), nativeSL2 a = g := by
  obtain ⟨a,ha|ha⟩ := classification g
  · exact ⟨a,IsometryEquiv.ext (fun z => (ha z).symm)⟩
  · have he : fermiMap g = fun q => inverse 1 (nativeSL2 a (reflect (lift 1 q))) := by
      funext q
      exact congrArg (inverse 1) (ha (lift 1 q))
    rw [he] at hp
    exact False.elim (not_lt_of_ge (reflected_jacobian_neg a p).le hp)

section Source
open ThinPartFermiCovering ThinPartSourceOrientation
local notation "P" => 𝓘(ℝ, Plane)
local notation "C" => 𝓘(ℝ, ℂ)
variable {M : Type*} [PseudoEMetricSpace M] [ChartedSpace Plane M] [IsManifold P ω M]
variable [Bundle.RiemannianBundle (fun y : M => TangentSpace P y)]
variable (pr : ℍ → M) (sm : IsLocalDiffeomorph C P ω pr)
variable (hm : ∀ (z : ℍ) (v u : TangentSpace C z),
  @inner ℝ (TangentSpace P (pr z)) _ (mfderiv C P pr z v) (mfderiv C P pr z u) =
    upperMetric z (realTangent z v) (realTangent z u))

/-- Every element of the entire native deck image of an oriented analytic metric source
has an actual SL2 representative. No coherent choice or multiplicativity is asserted. -/
theorem source_elementwise_SL2
    (Ω : ∀ x : M, TangentSpace P x →ₗ[ℝ] TangentSpace P x →ₗ[ℝ] ℝ)
    (hc : Continuous (formEvaluation Ω)) (ha : ∀ x v, Ω x v v = 0) (hn : ∀ x, Ω x ≠ 0)
    (g : ThinPartAnalyticDeck.nativeGroup pr sm hm) :
    ∃ a : SL(2,ℝ), nativeSL2 a = (g : ℍ ≃ᵢ ℍ) :=
  positive_classification (g : ℍ ≃ᵢ ℍ) (0,0)
    (native_jacobian_pos pr sm hm Ω hc ha hn g (0,0))

end Source

/-- A genuine nonidentity native action has a strictly positive actual Jacobian and
is recovered by the positive classification theorem. -/
theorem genuine_positive : ∃ g : ℍ ≃ᵢ ℍ, g≠1 ∧
    (∀ p, 0<ThinPartSourceOrientation.jacobian (fermiMap g) p) ∧
    ∃ a : SL(2,ℝ), nativeSL2 a = g := by
  refine ⟨nativeSL2 (ThinPartUniformizingAction.periodMatrix 1),?_,?_,?_⟩
  · exact ThinPartCoherentLift.genuine_period.1
  · exact nativeSL2_jacobian_pos _
  · exact positive_classification _ (0,0) (nativeSL2_jacobian_pos _ _)

end Bolza.ThinPartNativeClassification
