/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThinPartNativeDirichlet

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Bolza.ThinPartNativeHalfspaces
open Topology Set Metric
open scoped UpperHalfPlane
open ThinPartFermi ThinPartEmbeddedCollar ThinPartAmbientCharts

/-- Literal coordinates in which circles centered on the real axis become straight lines. -/
def coordinates (z : ℍ) : Plane := (z.re,z.re^2+z.im^2)

/-- The actual distance comparison, after clearing only positive hyperbolic denominators. -/
def cut (x y : ℍ) (p : Plane) : ℝ :=
  y.im*(p.2-2*x.re*p.1+x.re^2+x.im^2) -
    x.im*(p.2-2*y.re*p.1+y.re^2+y.im^2)

theorem distance_le_iff_cut (z x y : ℍ) :
    dist z x ≤ dist z y ↔ cut x y (coordinates z) ≤ 0 := by
  rw [← Real.cosh_strictMonoOn.le_iff_le dist_nonneg dist_nonneg,
    UpperHalfPlane.cosh_dist',UpperHalfPlane.cosh_dist',
    div_le_div_iff₀ (by positivity) (by positivity)]
  have he : ((z.re-x.re)^2+z.im^2+x.im^2)*(2*z.im*y.im) -
      ((z.re-y.re)^2+z.im^2+y.im^2)*(2*z.im*x.im) =
        cut x y (coordinates z)*(2*z.im) := by
    dsimp [cut,coordinates]
    ring
  rw [← sub_nonpos,he]
  constructor
  · intro h
    by_contra hn
    have hp := mul_pos (lt_of_not_ge hn) (show 0<2*z.im by positivity)
    linarith
  · intro h
    exact mul_nonpos_of_nonpos_of_nonneg h (by positivity)

theorem cut_reverse (x y : ℍ) (p : Plane) : cut y x p = -cut x y p := by
  dsimp [cut]
  ring

/-- The actual hyperbolic bisector is this affine zero set, retaining coincident anchors. -/
theorem distance_eq_iff_cut (z x y : ℍ) :
    dist z x = dist z y ↔ cut x y (coordinates z) = 0 := by
  constructor
  · intro h
    have h₁ := (distance_le_iff_cut z x y).mp h.le
    have h₂ := (distance_le_iff_cut z y x).mp h.ge
    rw [cut_reverse] at h₂
    linarith
  · intro h
    apply le_antisymm
    · rw [distance_le_iff_cut,h]
    · rw [distance_le_iff_cut,cut_reverse,h]
      simp

theorem cut_segment (x y : ℍ) (p q : Plane) (t : ℝ) :
    cut x y ((1-t) • p+t • q) = (1-t)*cut x y p+t*cut x y q := by
  dsimp [cut]
  ring

/-- Actual real-axis center of a bisector when the two heights differ. -/
def circleCenter (x y : ℍ) : ℝ := (y.im*x.re-x.im*y.re)/(y.im-x.im)

/-- Actual squared radius of that bisector, positive when the two heights differ. -/
def circleRadiusSq (x y : ℍ) : ℝ :=
  x.im*y.im*((x.re-y.re)^2+(x.im-y.im)^2)/(y.im-x.im)^2

theorem circle_radius_positive (x y : ℍ) (h : y.im ≠ x.im) : 0<circleRadiusSq x y := by
  have hd : 0<(y.im-x.im)^2 := sq_pos_of_ne_zero (sub_ne_zero.mpr h)
  have hs : 0<(x.re-y.re)^2+(x.im-y.im)^2 := by nlinarith [sq_nonneg (x.re-y.re)]
  exact div_pos (mul_pos (mul_pos x.im_pos y.im_pos) hs) hd

theorem circle_factor (z x y : ℍ) (h : y.im ≠ x.im) :
    cut x y (coordinates z) = (y.im-x.im)*
      ((z.re-circleCenter x y)^2+z.im^2-circleRadiusSq x y) := by
  dsimp [cut,coordinates,circleCenter,circleRadiusSq]
  field_simp [sub_ne_zero.mpr h]
  <;> ring

/-- The full actual bisector is a positive-radius circle centered on the real axis. -/
theorem bisector_circle (z x y : ℍ) (h : y.im ≠ x.im) :
    dist z x = dist z y ↔ (z.re-circleCenter x y)^2+z.im^2=circleRadiusSq x y := by
  rw [distance_eq_iff_cut,circle_factor z x y h]
  simp only [mul_eq_zero,sub_eq_zero,h,false_or]

theorem vertical_factor (z x y : ℍ) (h : y.im=x.im) :
    cut x y (coordinates z) = 2*x.im*(y.re-x.re)*(z.re-(x.re+y.re)/2) := by
  dsimp [cut,coordinates]
  rw [h]
  ring

/-- Equal-height distinct points have the literal vertical bisector at their horizontal midpoint. -/
theorem bisector_vertical (z x y : ℍ) (h : y.im=x.im) (hr : y.re ≠ x.re) :
    dist z x = dist z y ↔ z.re=(x.re+y.re)/2 := by
  have hn : 2*x.im*(y.re-x.re) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) x.im_ne_zero) (sub_ne_zero.mpr hr)
  rw [distance_eq_iff_cut,vertical_factor z x y h]
  simp only [mul_eq_zero,hn,false_or,sub_eq_zero]

theorem coordinates_domain (z : ℍ) : (coordinates z).1^2 < (coordinates z).2 := by
  dsimp [coordinates]
  nlinarith [sq_pos_of_pos z.im_pos]

/-- The literal inverse on the full open region above the parabola. -/
def fromCoordinates (p : Plane) (hp : p.1^2 < p.2) : ℍ :=
  ⟨⟨p.1,Real.sqrt (p.2-p.1^2)⟩,Real.sqrt_pos.mpr (sub_pos.mpr hp)⟩

theorem coordinates_from (p : Plane) (hp : p.1^2 < p.2) :
    coordinates (fromCoordinates p hp) = p := by
  apply Prod.ext
  · rfl
  · change p.1^2+(Real.sqrt (p.2-p.1^2))^2=p.2
    rw [Real.sq_sqrt (sub_nonneg.mpr hp.le)]
    ring

theorem coordinates_injective : Function.Injective coordinates := by
  intro z w h
  have hx := congrArg Prod.fst h
  have hy := congrArg Prod.snd h
  change z.re=w.re at hx
  change z.re^2+z.im^2=w.re^2+w.im^2 at hy
  apply UpperHalfPlane.ext
  apply Complex.ext
  · exact hx
  · change z.im=w.im
    have hs : z.im^2=w.im^2 := by
      rw [hx] at hy
      exact add_left_cancel hy
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs with he | he
    · exact he
    · have hz := z.im_pos
      have hw := w.im_pos
      linarith

theorem from_coordinates (z : ℍ) :
    fromCoordinates (coordinates z) (coordinates_domain z) = z :=
  coordinates_injective (coordinates_from _ _)

/-- Every affine segment between actual upstairs points stays in the actual coordinate domain. -/
theorem interpolation_admission (z w : ℍ) (t : ℝ) (ht : 0≤t) (ht' : t≤1) :
    ((1-t) • coordinates z+t • coordinates w).1^2 <
      ((1-t) • coordinates z+t • coordinates w).2 := by
  change ((1-t)*z.re+t*w.re)^2 < (1-t)*(z.re^2+z.im^2)+t*(w.re^2+w.im^2)
  have hb : 0<(1-t)*z.im^2+t*w.im^2 := by
    by_cases h : t=1
    · subst t
      simpa using sq_pos_of_pos w.im_pos
    · have hpos : 0<1-t := sub_pos.mpr (lt_of_le_of_ne ht' h)
      exact add_pos_of_pos_of_nonneg (mul_pos hpos (sq_pos_of_pos z.im_pos))
        (mul_nonneg ht (sq_nonneg _))
  have hc : 0≤t*(1-t)*(z.re-w.re)^2 :=
    mul_nonneg (mul_nonneg ht (sub_nonneg.mpr ht')) (sq_nonneg _)
  have he : (1-t)*(z.re^2+z.im^2)+t*(w.re^2+w.im^2)-((1-t)*z.re+t*w.re)^2 =
      (1-t)*z.im^2+t*w.im^2+t*(1-t)*(z.re-w.re)^2 := by ring
  linarith

/-- Genuine upstairs interpolation points obtained by inverting the admitted affine segment. -/
def interpolate (z w : ℍ) (t : ℝ) (ht : 0≤t) (ht' : t≤1) : ℍ :=
  fromCoordinates ((1-t) • coordinates z+t • coordinates w) (interpolation_admission z w t ht ht')

theorem coordinates_interpolate (z w : ℍ) (t : ℝ) (ht : 0≤t) (ht' : t≤1) :
    coordinates (interpolate z w t ht ht') = (1-t) • coordinates z+t • coordinates w :=
  coordinates_from _ _

/-- All actual nearest-point half-spaces contain the whole admitted interpolation between their points. -/
theorem halfspace_interpolation (x y z w : ℍ) (hz : dist z x ≤ dist z y)
    (hw : dist w x ≤ dist w y) (t : ℝ) (ht : 0≤t) (ht' : t≤1) :
    dist (interpolate z w t ht ht') x ≤ dist (interpolate z w t ht ht') y := by
  rw [distance_le_iff_cut,coordinates_interpolate,cut_segment]
  exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ht')
    ((distance_le_iff_cut z x y).mp hz))
    (mul_nonpos_of_nonneg_of_nonpos ht ((distance_le_iff_cut w x y).mp hw))

/-- The literal native Dirichlet cell contains the full interpolation, with every group inequality retained. -/
theorem cell_interpolation (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (x z w : ℍ)
    (hz : z ∈ ThinPartNativeDirichlet.cell Γ x) (hw : w ∈ ThinPartNativeDirichlet.cell Γ x)
    (t : ℝ) (ht : 0≤t) (ht' : t≤1) :
    interpolate z w t ht ht' ∈ ThinPartNativeDirichlet.cell Γ x := by
  intro g
  exact halfspace_interpolation x ((g : ℍ ≃ᵢ ℍ) x) z w (hz g) (hw g) t ht ht'

/-- The entire actual cell has a convex image in the original explicit coordinate plane. -/
theorem cell_image_convex (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (x : ℍ) :
    Convex ℝ (coordinates '' ThinPartNativeDirichlet.cell Γ x) := by
  rintro p ⟨z,hz,rfl⟩ q ⟨w,hw,rfl⟩ a b ha hb hab
  have hb' : b≤1 := by linarith
  refine ⟨interpolate z w b hb hb',cell_interpolation Γ x z w hz hw b hb hb',?_⟩
  rw [coordinates_interpolate,show 1-b=a by linarith]

/-- The coordinate locus for a native cell is the literal intersection of its actual affine inequalities. -/
theorem cell_image (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (x : ℍ) :
    coordinates '' ThinPartNativeDirichlet.cell Γ x =
      {p : Plane | p.1^2<p.2 ∧ ∀ g : Γ, cut x ((g : ℍ ≃ᵢ ℍ) x) p ≤ 0} := by
  ext p
  constructor
  · rintro ⟨z,hz,rfl⟩
    exact ⟨coordinates_domain z,fun g => (distance_le_iff_cut z x _).mp (hz g)⟩
  · rintro ⟨hp,hcut⟩
    refine ⟨fromCoordinates p hp,?_,coordinates_from p hp⟩
    intro g
    rw [distance_le_iff_cut,coordinates_from]
    exact hcut g

/-- A genuine cyclic cell has its proved convex image and contains the image of its actual center. -/
theorem cyclic_convex_instance :
    Convex ℝ (coordinates '' ThinPartNativeDirichlet.cell (periodGroup 1) UpperHalfPlane.I) ∧
      (0,1) ∈ coordinates '' ThinPartNativeDirichlet.cell (periodGroup 1) UpperHalfPlane.I := by
  refine ⟨cell_image_convex _ _,UpperHalfPlane.I,ThinPartNativeDirichlet.center_mem _ _,?_⟩
  norm_num [coordinates]

/-- The coordinate map uses the original hyperbolic topology. -/
theorem coordinates_continuous : Continuous coordinates :=
  UpperHalfPlane.continuous_re.prodMk
    ((UpperHalfPlane.continuous_re.pow 2).add (UpperHalfPlane.continuous_im.pow 2))

/-- Actual interpolation on the whole closed unit interval. -/
def pathPoint (z w : ℍ) (t : Set.Icc (0:ℝ) 1) : ℍ :=
  interpolate z w t t.property.1 t.property.2

theorem coordinates_pathPoint (z w : ℍ) (t : Set.Icc (0:ℝ) 1) :
    coordinates (pathPoint z w t) = (1-(t:ℝ)) • coordinates z+(t:ℝ) • coordinates w :=
  coordinates_interpolate _ _ _ _ _

/-- The actual upstairs interpolation is continuous, without a supplied path/convexity premise. -/
theorem pathPoint_continuous (z w : ℍ) : Continuous (pathPoint z w) := by
  have hc : Continuous (fun t : Set.Icc (0:ℝ) 1 =>
      (1-(t:ℝ)) • coordinates z+(t:ℝ) • coordinates w) :=
    ((continuous_const.sub continuous_subtypeVal).smul continuous_const).add
      (continuous_subtypeVal.smul continuous_const)
  have hh := Complex.equivRealProdCLM.symm.continuous.comp
    (hc.fst.prodMk (Real.continuous_sqrt.comp (hc.snd.sub (hc.fst.pow 2))))
  exact UpperHalfPlane.isEmbedding_coe.continuous_iff.mpr hh

theorem pathPoint_start (z w : ℍ) : pathPoint z w ⟨0,by constructor <;> norm_num⟩ = z := by
  apply coordinates_injective
  rw [coordinates_pathPoint]
  simp

theorem pathPoint_end (z w : ℍ) : pathPoint z w ⟨1,by constructor <;> norm_num⟩ = w := by
  apply coordinates_injective
  rw [coordinates_pathPoint]
  simp

/-- The constructed actual path reaches every intermediate native distance from its start. -/
theorem pathPoint_reaches (x z : ℍ) (R : ℝ) (hR : 0≤R) (hz : R≤dist z x) :
    ∃ t : Set.Icc (0:ℝ) 1, dist (pathPoint x z t) x = R := by
  let a : Set.Icc (0:ℝ) 1 := ⟨0,by constructor <;> norm_num⟩
  let b : Set.Icc (0:ℝ) 1 := ⟨1,by constructor <;> norm_num⟩
  letI : PreconnectedSpace (Set.Icc (0:ℝ) 1) :=
    Subtype.preconnectedSpace (isPreconnected_Icc : IsPreconnected (Set.Icc (0:ℝ) 1))
  have hf : Continuous (fun t : Set.Icc (0:ℝ) 1 => dist (pathPoint x z t) x) :=
    (pathPoint_continuous x z).dist continuous_const
  apply intermediate_value_univ a b hf
  change dist (pathPoint x z a) x ≤ R ∧ R ≤ dist (pathPoint x z b) x
  rw [show pathPoint x z a=x from pathPoint_start x z,
    show pathPoint x z b=z from pathPoint_end x z,dist_self]
  exact ⟨hR,hz⟩

/-- Compact actual cells are globally defined by finitely many genuine native half-spaces.
Continuity and affine interpolation remove the former auxiliary containing ball. -/
theorem whole_finite_constraints (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ)
    [CompactSpace (Ambient Γ)] (x : ℍ) :
    ∃ R>0, (ThinPartNativeDirichlet.neighbors Γ x R).Finite ∧
      ThinPartNativeDirichlet.cell Γ x =
        {z | ∀ g ∈ ThinPartNativeDirichlet.neighbors Γ x R,
          dist z x ≤ dist z ((g : ℍ ≃ᵢ ℍ) x)} := by
  obtain ⟨R₀,hR₀,hbound⟩ := ThinPartNativeDirichlet.cell_bound Γ x
  let R := R₀+1
  have hR : 0<R := by dsimp [R]; linarith
  have hb : ThinPartNativeDirichlet.cell Γ x ⊆ closedBall x R := by
    intro z hz
    have he : dist z x ≤ R₀ := hbound hz
    change dist z x ≤ R
    dsimp [R]
    linarith
  refine ⟨R,hR,ThinPartNativeDirichlet.neighbors_finite Γ h x R,?_⟩
  ext z
  constructor
  · intro hz g _
    exact hz g
  · intro hz
    have hs := ThinPartNativeDirichlet.finite_constraints Γ x R hb
    by_cases hzR : dist z x ≤ R
    · rw [hs]
      exact ⟨hzR,hz⟩
    · obtain ⟨t,ht⟩ := pathPoint_reaches x z R hR.le (le_of_not_ge hzR)
      have hq : pathPoint x z t ∈ ThinPartNativeDirichlet.cell Γ x := by
        rw [hs]
        refine ⟨ht.le,?_⟩
        intro g hg
        exact halfspace_interpolation x ((g : ℍ ≃ᵢ ℍ) x) x z
          (by simpa only [dist_self] using dist_nonneg (x := x) (y := (g : ℍ ≃ᵢ ℍ) x))
          (hz g hg) t t.property.1 t.property.2
      have he : dist (pathPoint x z t) x ≤ R₀ := hbound hq
      rw [ht] at he
      dsimp [R] at he
      linarith

end Bolza.ThinPartNativeHalfspaces
