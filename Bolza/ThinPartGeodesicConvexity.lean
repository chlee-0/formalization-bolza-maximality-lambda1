/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThinPartBisectorGeodesics

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Bolza.ThinPartGeodesicConvexity
open Topology Set
open scoped UpperHalfPlane ContDiff Manifold
open ThinPartFermiPaths ThinPartFermi ThinPartHyperbolicDistance ThinPartNativeHalfspaces ThinPartBisectorGeodesics
open ThinPartEmbeddedCollar
local notation "R" => 𝓘(ℝ, ℝ)
local notation "C" => 𝓘(ℝ, ℂ)

/-- Monotonicity follows from the actual positive exponential denominators. -/
theorem tanh_monotone : Monotone Real.tanh := by
  intro s t hst
  have he := mul_le_mul (Real.exp_le_exp.mpr hst)
    (Real.exp_le_exp.mpr (neg_le_neg hst)) (Real.exp_pos (-t)).le (Real.exp_pos t).le
  rw [Real.tanh_eq,Real.tanh_eq,
    div_le_div_iff₀ (add_pos (Real.exp_pos _) (Real.exp_pos _))
      (add_pos (Real.exp_pos _) (Real.exp_pos _))]
  nlinarith

theorem exp_square_monotone : Monotone (fun t : ℝ => (Real.exp t)^2) := by
  intro s t hst
  have he := Real.exp_le_exp.mpr hst
  have hp := mul_nonneg (sub_nonneg.mpr he)
    (add_nonneg (Real.exp_pos t).le (Real.exp_pos s).le)
  nlinarith

theorem affine_nonpos_between (A B a b c : ℝ) (hab : a≤b) (hbc : b≤c)
    (ha : A*a+B≤0) (hc : A*c+B≤0) : A*b+B≤0 := by
  by_cases hA : 0≤A
  · have hh := mul_nonneg hA (sub_nonneg.mpr hbc)
    nlinarith
  · have hh := mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hA) (sub_nonneg.mpr hab)
    nlinarith

/-- A monotone coordinate suffices; no affine parametrization of that coordinate is assumed. -/
theorem affine_nonpos_monotone (f : ℝ → ℝ) (hf : Monotone f) (A B s t u : ℝ)
    (hu : 0≤u) (hu' : u≤1) (hs : A*f s+B≤0) (ht : A*f t+B≤0) :
    A*f ((1-u)*s+u*t)+B≤0 := by
  by_cases hst : s≤t
  · have hl : s≤(1-u)*s+u*t := by nlinarith [mul_nonneg hu (sub_nonneg.mpr hst)]
    have hr : (1-u)*s+u*t≤t := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hu') (sub_nonneg.mpr hst)]
    exact affine_nonpos_between A B (f s) _ (f t) (hf hl) (hf hr) hs ht
  · have hts := le_of_not_ge hst
    have hl : t≤(1-u)*s+u*t := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hu') (sub_nonneg.mpr hts)]
    have hr : (1-u)*s+u*t≤s := by nlinarith [mul_nonneg hu (sub_nonneg.mpr hts)]
    exact affine_nonpos_between A B (f t) _ (f s) (hf hl) (hf hr) ht hs

/-- Literal coordinates of the full vertical Fermi line. -/
theorem coordinates_verticalLine (a t : ℝ) :
    ThinPartNativeHalfspaces.coordinates (verticalLine a t) = (a,a^2+(Real.exp t)^2) := by
  simp only [ThinPartNativeHalfspaces.coordinates,verticalLine,UpperHalfPlane.vadd_re,
    UpperHalfPlane.vadd_im,lift_re,lift_im,ThinPartFermi.x,ThinPartFermi.y,scale]
  simp only [Real.tanh_zero,Real.cosh_zero,mul_zero,div_one,one_mul,add_zero]

/-- Literal coordinates of the full radial Fermi line. -/
theorem coordinates_radialLine (a theta r : ℝ) :
    ThinPartNativeHalfspaces.coordinates (radialLine a theta r) =
      (a+Real.exp theta*Real.tanh r,
        a^2+2*a*Real.exp theta*Real.tanh r+(Real.exp theta)^2) := by
  have hx : (lift 1 (r,theta)).re=Real.exp theta*Real.tanh r := by
    simp [lift_re,ThinPartFermi.x,scale]
  have hc := lift_circle r theta
  apply Prod.ext
  · change (a +ᵥ lift 1 (r,theta)).re=a+Real.exp theta*Real.tanh r
    rw [UpperHalfPlane.vadd_re,hx]
  · change (a +ᵥ lift 1 (r,theta)).re^2+(a +ᵥ lift 1 (r,theta)).im^2=_
    rw [UpperHalfPlane.vadd_re,UpperHalfPlane.vadd_im,hx]
    rw [hx] at hc
    nlinarith [hc]

/-- Every actual distance cut on a vertical line is affine in its squared height. -/
theorem cut_verticalLine (x y : ℍ) (a t : ℝ) :
    cut x y (ThinPartNativeHalfspaces.coordinates (verticalLine a t)) =
      (y.im-x.im)*(Real.exp t)^2+cut x y (a,a^2) := by
  rw [coordinates_verticalLine]
  dsimp only [cut]
  ring

/-- Every actual distance cut on a fixed circle is affine in its radial tanh coordinate. -/
theorem cut_radialLine (x y : ℍ) (a theta r : ℝ) :
    cut x y (ThinPartNativeHalfspaces.coordinates (radialLine a theta r)) =
      (2*Real.exp theta*((y.im-x.im)*a-y.im*x.re+x.im*y.re))*Real.tanh r+
        cut x y (a,a^2+(Real.exp theta)^2) := by
  rw [coordinates_radialLine]
  dsimp only [cut]
  ring

theorem vertical_halfspace_segment (x y : ℍ) (a s t u : ℝ)
    (hs : dist (verticalLine a s) x≤dist (verticalLine a s) y)
    (ht : dist (verticalLine a t) x≤dist (verticalLine a t) y)
    (hu : 0≤u) (hu' : u≤1) :
    dist (verticalLine a ((1-u)*s+u*t)) x≤dist (verticalLine a ((1-u)*s+u*t)) y := by
  rw [distance_le_iff_cut,cut_verticalLine]
  exact affine_nonpos_monotone _ exp_square_monotone _ _ s t u hu hu'
    (by simpa only [distance_le_iff_cut,cut_verticalLine] using hs)
    (by simpa only [distance_le_iff_cut,cut_verticalLine] using ht)

theorem radial_halfspace_segment (x y : ℍ) (a theta s t u : ℝ)
    (hs : dist (radialLine a theta s) x≤dist (radialLine a theta s) y)
    (ht : dist (radialLine a theta t) x≤dist (radialLine a theta t) y)
    (hu : 0≤u) (hu' : u≤1) :
    dist (radialLine a theta ((1-u)*s+u*t)) x≤dist (radialLine a theta ((1-u)*s+u*t)) y := by
  rw [distance_le_iff_cut,cut_radialLine]
  exact affine_nonpos_monotone _ tanh_monotone _ _ s t u hu hu'
    (by simpa only [distance_le_iff_cut,cut_radialLine] using hs)
    (by simpa only [distance_le_iff_cut,cut_radialLine] using ht)

/-- The existing literal minimizing Fermi path remains in each endpoint half-space. -/
theorem fermiPath_halfspace (x y : ℍ) (a : ℝ) (p q : Plane)
    (hline : (p.1=0 ∧ q.1=0) ∨ p.2=q.2)
    (hp : dist (a +ᵥ lift 1 p) x≤dist (a +ᵥ lift 1 p) y)
    (hq : dist (a +ᵥ lift 1 q) x≤dist (a +ᵥ lift 1 q) y)
    (u : ℝ) (hu : 0≤u) (hu' : u≤1) :
    dist (fermiPath a p (q-p) u) x≤dist (fermiPath a p (q-p) u) y := by
  rcases p with ⟨r,theta⟩
  rcases q with ⟨s,phi⟩
  rcases hline with ⟨hr,hs⟩ | htheta
  · change r=0 at hr
    change s=0 at hs
    subst r
    subst s
    have he : fermiPath a (0,theta) ((0,phi)-(0,theta)) u=
        verticalLine a ((1-u)*theta+u*phi) := by
      dsimp only [fermiPath,verticalLine]
      apply congrArg (fun p : Plane => a +ᵥ lift 1 p)
      apply Prod.ext <;> dsimp <;> ring
    rw [he]
    exact vertical_halfspace_segment x y a theta phi u hp hq hu hu'
  · change theta=phi at htheta
    subst phi
    have he : fermiPath a (r,theta) ((s,theta)-(r,theta)) u=
        radialLine a theta ((1-u)*r+u*s) := by
      dsimp only [fermiPath,radialLine]
      apply congrArg (fun p : Plane => a +ᵥ lift 1 p)
      apply Prod.ext <;> dsimp <;> ring
    rw [he]
    exact radial_halfspace_segment x y a theta r s u hp hq hu hu'

/-- All original group inequalities are retained along the same minimizing path. -/
theorem fermiPath_cell (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (x : ℍ) (a : ℝ) (p q : Plane)
    (hline : (p.1=0 ∧ q.1=0) ∨ p.2=q.2)
    (hp : a +ᵥ lift 1 p ∈ ThinPartNativeDirichlet.cell Γ x)
    (hq : a +ᵥ lift 1 q ∈ ThinPartNativeDirichlet.cell Γ x)
    (u : ℝ) (hu : 0≤u) (hu' : u≤1) :
    fermiPath a p (q-p) u ∈ ThinPartNativeDirichlet.cell Γ x := by
  intro g
  exact fermiPath_halfspace x ((g : ℍ ≃ᵢ ℍ) x) a p q hline (hp g) (hq g) u hu hu'

/-- Actual analytic conformal minimizers between arbitrary points of a literal distance half-space. -/
theorem exists_minimizing_halfspace_path (x y z w : ℍ)
    (hz : dist z x≤dist z y) (hw : dist w x≤dist w y) :
    ∃ G : ℝ → ℍ, ContMDiff R C ω G ∧ G 0=z ∧ G 1=w ∧
      conformalPathLength G=edist z w ∧ ∀ u∈Set.Icc (0:ℝ) 1, dist (G u) x≤dist (G u) y := by
  obtain ⟨a,p,q,hp,hq,hl⟩ := exists_fermi_line z w
  refine ⟨fermiPath a p (q-p),fermiPath_analytic a p (q-p),?_,?_,?_,?_⟩
  · simpa only [fermiPath,zero_smul,add_zero] using hp
  · simpa [fermiPath] using hq
  · simpa only [hp,hq] using fermi_line_length a p q hl
  · intro u hu
    exact fermiPath_halfspace x y a p q hl (by simpa only [hp] using hz)
      (by simpa only [hq] using hw) u hu.1 hu.2

/-- The actual cell is joined by analytic minimizing paths, without a compactness premise. -/
theorem exists_minimizing_cell_path (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (x z w : ℍ)
    (hz : z∈ThinPartNativeDirichlet.cell Γ x) (hw : w∈ThinPartNativeDirichlet.cell Γ x) :
    ∃ G : ℝ → ℍ, ContMDiff R C ω G ∧ G 0=z ∧ G 1=w ∧
      conformalPathLength G=edist z w ∧ ∀ u∈Set.Icc (0:ℝ) 1, G u∈ThinPartNativeDirichlet.cell Γ x := by
  obtain ⟨a,p,q,hp,hq,hl⟩ := exists_fermi_line z w
  refine ⟨fermiPath a p (q-p),fermiPath_analytic a p (q-p),?_,?_,?_,?_⟩
  · simpa only [fermiPath,zero_smul,add_zero] using hp
  · simpa [fermiPath] using hq
  · simpa only [hp,hq] using fermi_line_length a p q hl
  · intro u hu
    exact fermiPath_cell Γ x a p q hl (by simpa only [hp] using hz)
      (by simpa only [hq] using hw) u hu.1 hu.2

/-- Parameters of the actual cell on a vertical minimizing line form a convex real set. -/
theorem vertical_cell_parameters_convex (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (x : ℍ) (a : ℝ) :
    Convex ℝ {s : ℝ | verticalLine a s∈ThinPartNativeDirichlet.cell Γ x} := by
  rintro s hs t ht b c hb hc hbc
  have hc' : c≤1 := by linarith
  have he : b=1-c := by linarith
  intro g
  change dist (verticalLine a (b*s+c*t)) x≤dist (verticalLine a (b*s+c*t)) ((g : ℍ ≃ᵢ ℍ) x)
  rw [he]
  exact vertical_halfspace_segment x ((g : ℍ ≃ᵢ ℍ) x) a s t c (hs g) (ht g) hc hc'

/-- Parameters of the actual cell on a radial minimizing line form a convex real set. -/
theorem radial_cell_parameters_convex (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (x : ℍ) (a theta : ℝ) :
    Convex ℝ {s : ℝ | radialLine a theta s∈ThinPartNativeDirichlet.cell Γ x} := by
  rintro s hs t ht b c hb hc hbc
  have hc' : c≤1 := by linarith
  have he : b=1-c := by linarith
  intro g
  change dist (radialLine a theta (b*s+c*t)) x≤dist (radialLine a theta (b*s+c*t)) ((g : ℍ ≃ᵢ ℍ) x)
  rw [he]
  exact radial_halfspace_segment x ((g : ℍ ≃ᵢ ℍ) x) a theta s t c (hs g) (ht g) hc hc'

/-- A nonconstant minimizing path in a genuine cyclic cell; the cylinder is not assumed compact. -/
theorem cyclic_nonconstant_minimizer :
    ∃ (w : ℍ) (G : ℝ → ℍ), w≠UpperHalfPlane.I ∧ ContMDiff R C ω G ∧
      G 0=UpperHalfPlane.I ∧ G 1=w ∧ conformalPathLength G=edist UpperHalfPlane.I w ∧
      ∀ u∈Set.Icc (0:ℝ) 1,
        G u∈ThinPartNativeDirichlet.cell (periodGroup 1) UpperHalfPlane.I := by
  obtain ⟨r,hr,hb,_⟩ := ThinPartNativeDirichlet.cyclic_cell_instance
  let w := verticalLine 0 (r/2)
  have hI : verticalLine 0 0=UpperHalfPlane.I := by
    apply UpperHalfPlane.ext_re_im <;>
      norm_num [verticalLine,UpperHalfPlane.vadd_re,UpperHalfPlane.vadd_im,lift_re,lift_im,
        ThinPartFermi.x,ThinPartFermi.y,scale]
  have hd : dist w UpperHalfPlane.I=r/2 := by
    rw [← hI]
    change dist (verticalLine 0 (r/2)) (verticalLine 0 0)=r/2
    rw [(verticalLine_laws 0).1.dist_eq,Real.dist_eq,sub_zero,abs_of_pos (half_pos hr)]
  have hw : w∈ThinPartNativeDirichlet.cell (periodGroup 1) UpperHalfPlane.I := by
    apply hb
    change dist w UpperHalfPlane.I<r
    rw [hd]
    linarith
  obtain ⟨G,hG,h0,h1,hlen,hcell⟩ := exists_minimizing_cell_path (periodGroup 1)
    UpperHalfPlane.I UpperHalfPlane.I w (ThinPartNativeDirichlet.center_mem _ _) hw
  refine ⟨w,G,?_,hG,h0,h1,hlen,hcell⟩
  intro he
  rw [he,dist_self] at hd
  linarith

end Bolza.ThinPartGeodesicConvexity
