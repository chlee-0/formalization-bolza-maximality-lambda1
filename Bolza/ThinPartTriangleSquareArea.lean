/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThinPartTriangleSquare

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Bolza.ThinPartTriangleSquareArea
open Topology Set MeasureTheory
open scoped UpperHalfPlane ENNReal NNReal
open ThinPartFermi (Plane)
open ThinPartNativeHalfspaces ThinPartFanTriangles ThinPartTriangleSquare
open ThinPartFermiVolume (realCoordinates)
open ThinPartEmbeddedCollar ThinPartAmbientCharts ThinPartCellSides

/-- The coordinate square map is literally the actual real/imaginary point map. -/
theorem realMap_point (x p q : ℍ) (t : square) :
    realMap x p q t=realCoordinates (point x p q t) := by rfl

theorem realMap_zero (x p q : ℍ) (s : ℝ) : realMap x p q (0,s)=realCoordinates x := by
  change ((chart x p q (0,s)).1,Real.sqrt ((chart x p q (0,s)).2-(chart x p q (0,s)).1^2))=_
  rw [(chart_edges x p q 0 s).1]
  change (x.re,Real.sqrt ((x.re^2+x.im^2)-x.re^2))=(x.re,x.im)
  rw [add_sub_cancel_left,Real.sqrt_sq_eq_abs,abs_of_pos x.im_pos]

theorem realMap_image (x p q : ℍ) :
    realMap x p q '' square=realCoordinates '' triangle x p q := by
  ext z
  constructor
  · rintro ⟨t,ht,rfl⟩
    have hh : point x p q ⟨t,ht⟩∈range (point x p q) := ⟨⟨t,ht⟩,rfl⟩
    rw [point_range] at hh
    exact ⟨point x p q ⟨t,ht⟩,hh,(realMap_point x p q ⟨t,ht⟩).symm⟩
  · rintro ⟨z,hz,rfl⟩
    obtain ⟨t,rfl⟩ := (point_range x p q).symm ▸ hz
    exact ⟨t,t.property,realMap_point x p q t⟩

/-- Removing the collapsed source edge removes at most the actual center from the image. -/
theorem realMap_image_union (x p q : ℍ) :
    realCoordinates '' triangle x p q=insert (realCoordinates x) (realMap x p q '' puncturedSquare) := by
  rw [← realMap_image]
  ext z
  constructor
  · rintro ⟨t,ht,rfl⟩
    by_cases hr : t.1=0
    · have he : t=(0,t.2) := Prod.ext hr rfl
      rw [he,realMap_zero]
      exact mem_insert _ _
    · exact mem_insert_of_mem _ ⟨t,⟨⟨lt_of_le_of_ne ht.1.1 (Ne.symm hr),ht.2.1⟩,⟨ht.1.2,ht.2.2⟩⟩,rfl⟩
  · intro hz
    rcases mem_insert_iff.mp hz with rfl | hz
    · exact ⟨(0,0),by constructor <;> constructor <;> norm_num,realMap_zero x p q 0⟩
    · obtain ⟨t,ht,rfl⟩ := hz
      exact ⟨t,punctured_subset_square ht,rfl⟩

/-- The source edge is null for actual product Lebesgue measure, without a domain admission assumption. -/
theorem square_ae_punctured : square =ᵐ[(volume : Measure Plane)] puncturedSquare := by
  have hz : (volume : Measure Plane) ({0} ×ˢ (univ : Set ℝ))=0 := by
    change ((volume : Measure ℝ).prod volume) ({0} ×ˢ (univ : Set ℝ))=0
    rw [Measure.prod_prod]
    simp
  have hn : ∀ᵐ t : Plane ∂volume,t∉({0} ×ˢ (univ : Set ℝ)) := by
    rw [ae_iff]
    have he : {t : Plane | ¬t∉({0} ×ˢ (univ : Set ℝ))}=({0} ×ˢ (univ : Set ℝ)) := by
      ext t
      simp
    rw [he]
    exact hz
  filter_upwards [hn] with t ht
  constructor
  · intro hs
    have hr : t.1≠0 := by intro he; exact ht ⟨he,mem_univ _⟩
    exact ⟨⟨lt_of_le_of_ne hs.1.1 (Ne.symm hr),hs.2.1⟩,⟨hs.1.2,hs.2.2⟩⟩
  · intro hs; exact punctured_subset_square hs

/-- Original library triangle volume in literal real/imaginary coordinates. -/
theorem triangle_area_real (x p q : ℍ) :
    (volume : Measure ℍ) (triangle x p q)=
      ∫⁻ z in realCoordinates '' triangle x p q,ENNReal.ofReal (1/z.2^2) := by
  rw [UpperHalfPlane.volume_eq_lintegral]
  have hT := ((triangle_compact x p q).image UpperHalfPlane.continuous_coe).measurableSet
  calc
    _ = ∫⁻ z : ℂ in UpperHalfPlane.coe '' triangle x p q,ENNReal.ofReal (1/z.im^2) := by
      apply setLIntegral_congr_fun hT
      rintro z ⟨w,hw,rfl⟩
      dsimp only
      rw [UpperHalfPlane.coe_im,Real.nnNorm_of_nonneg w.im_pos.le]
      exact ThinPartFermiVolume.density_eq_ofReal w
    _ = _ := by
      have he := Complex.volume_preserving_equiv_real_prod.setLIntegral_comp_emb
        Complex.measurableEquivRealProd.measurableEmbedding
        (fun z : Plane => ENNReal.ofReal (1/z.2^2)) (UpperHalfPlane.coe '' triangle x p q)
      simpa only [image_image,Function.comp_def,ThinPartFermiVolume.realCoordinates,
        Complex.measurableEquivRealProd_apply] using he

/-- The literal nonnegative square density for the original actual triangle. -/
def density (x p q : ℍ) (t : Plane) : ℝ :=
  |t.1*determinant x p q|/(2*(realMap x p q t).2^3)

/-- Full actual triangle area transport: the puncture is injective and the missing image point is null. -/
theorem triangle_area_punctured (x p q : ℍ) (hd : determinant x p q≠0) :
    (volume : Measure ℍ) (triangle x p q)=
      ∫⁻ t in puncturedSquare,ENNReal.ofReal (density x p q t) := by
  rw [triangle_area_real,realMap_image_union]
  change (∫⁻ z : Plane in insert (realCoordinates x) (realMap x p q '' puncturedSquare),
    ENNReal.ofReal (1/z.2^2) ∂((volume : Measure ℝ).prod volume))=
      ∫⁻ t : Plane in puncturedSquare,ENNReal.ofReal (density x p q t) ∂((volume : Measure ℝ).prod volume)
  rw [setLIntegral_congr (insert_ae_eq_self (μ := ((volume : Measure ℝ).prod volume))
    (realCoordinates x) (realMap x p q '' puncturedSquare))]
  have hj := MeasureTheory.lintegral_image_eq_lintegral_abs_det_fderiv_mul
    ((volume : Measure ℝ).prod volume) (s := puncturedSquare) (measurableSet_Ioc.prod measurableSet_Icc)
    (fun t ht => (realMap_hasFDerivAt x p q t (punctured_subset_square ht)).hasFDerivWithinAt)
    (realMap_injOn x p q hd) (fun z : Plane => ENNReal.ofReal (1/z.2^2))
  rw [hj]
  apply setLIntegral_congr_fun (measurableSet_Ioc.prod measurableSet_Icc)
  intro t ht
  dsimp only
  rw [← ENNReal.ofReal_mul (abs_nonneg _)]
  exact congrArg ENNReal.ofReal (weighted_determinant x p q t (punctured_subset_square ht))

/-- Actual area is an integral over the full closed square; its collapsed edge contributes zero measure. -/
theorem triangle_area_square (x p q : ℍ) (hd : determinant x p q≠0) :
    (volume : Measure ℍ) (triangle x p q)=
      ∫⁻ t in square,ENNReal.ofReal (density x p q t) := by
  rw [triangle_area_punctured x p q hd]
  exact (setLIntegral_congr square_ae_punctured).symm

theorem density_nonneg (x p q : ℍ) (t : Plane) (ht : t∈square) : 0≤density x p q t :=
  div_nonneg (abs_nonneg _) (mul_pos (by norm_num) (pow_pos (realMap_height x p q t ht) 3)).le

theorem density_continuousOn (x p q : ℍ) : ContinuousOn (density x p q) square := by
  apply ContinuousOn.div
  · exact ((continuous_fst.mul continuous_const).abs).continuousOn
  · exact (continuous_const.mul ((realMap_continuous x p q).snd.pow 3)).continuousOn
  · intro t ht
    exact ne_of_gt (mul_pos (by norm_num) (pow_pos (realMap_height x p q t ht) 3))

theorem density_integrableOn (x p q : ℍ) : IntegrableOn (density x p q) square :=
  (density_continuousOn x p q).integrableOn_compact square_compact

/-- On a positively oriented actual triangle, the square density is the signed Jacobian density. -/
theorem density_positive_orientation (x p q : ℍ) (hd : 0<determinant x p q) (t : Plane) (ht : t∈square) :
    density x p q t=t.1*determinant x p q/(2*(realMap x p q t).2^3) := by
  rw [density,abs_of_nonneg (mul_nonneg ht.1.1 hd.le)]

/-- Each chosen genuine side supplies the nonzero determinant required by actual area transport. -/
theorem side_determinant_ne (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ)
    [CompactSpace (Ambient Γ)] (x : ℍ) (g : sides Γ x) :
    determinant x (sideStart Γ h x g) (sideEnd Γ h x g)≠0 :=
  side_triangle_det_ne Γ h x g

/-- Actual total quotient Gram area is the finite sum of the fully derived square density integrals. -/
theorem quotient_square_area (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ)
    [CompactSpace (Ambient Γ)] (x : ℍ) :
    ThinPartAmbientVolume.metricVolume Γ h univ=
      ∑' g : sides Γ x,∫⁻ t in square,
        ENNReal.ofReal (density x (sideStart Γ h x g) (sideEnd Γ h x g) t) := by
  rw [quotient_triangle_area Γ h x]
  exact tsum_congr (fun g => triangle_area_square x _ _ (side_determinant_ne Γ h x g))

/-- Actual real triangle area is the integrable square density integral used by rectangle Stokes. -/
theorem triangle_area_integral (x p q : ℍ) (hd : determinant x p q≠0) :
    ((volume : Measure ℍ) (triangle x p q)).toReal=∫ t in square,density x p q t := by
  rw [triangle_area_square x p q hd]
  exact (integral_eq_lintegral_of_nonneg_ae
    (ae_restrict_of_forall_mem measurableSet_Icc (density_nonneg x p q))
    (density_integrableOn x p q).aestronglyMeasurable).symm

/-- The original actual area uses signed positive orientation when the derived determinant is positive. -/
theorem triangle_area_integral_positive (x p q : ℍ) (hd : 0<determinant x p q) :
    ((volume : Measure ℍ) (triangle x p q)).toReal=
      ∫ t in square,t.1*determinant x p q/(2*(realMap x p q t).2^3) := by
  rw [triangle_area_integral x p q (ne_of_gt hd)]
  apply setIntegral_congr_fun measurableSet_Icc
  intro t ht
  exact density_positive_orientation x p q hd t ht

end Bolza.ThinPartTriangleSquareArea
