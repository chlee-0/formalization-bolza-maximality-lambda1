/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.KleinOctagonMirrorInterior
import Bolza.SpectralTrace.BolzaTriangleGeometrySignature
import Bolza.SpectralTrace.BolzaTriangleGeometryOrbifold
import Bolza.ThetaFamily.Reflection

/-! The two open arithmetic mirror chambers map injectively to the
oriented quotient and their images are disjoint. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Bolza.KYBall.OctagonTriangleInteriors

open Set Topology
open scoped UpperHalfPlane MatrixGroups Pointwise
open TauCeti.UpperHalfPlane
open R2AOctagonGenerators.MatrixBase (a)
open R2AOctagonGenerators.MatrixRelations (project)
open R2EOctagonBelyiSide.Action (r rotation)
open R2EOctagonBelyiSide.CompactBisectors (axisRatio modulusSq modulusSq_eq)
open R2EOctagonBelyiSide.SectorReflection (mirror mirror_modulusSq mirror_re)
open R2EOctagonBelyiSide.TriangleSector (axisRatio_r axisRatio_r_inv)
open SpectralTrace.BolzaTriangleGeometry (orientedFundamentalPolygon nativeProjective_apply
  nativeProjective_project)
open SpectralTrace.BolzaTriangleGeometrySignature (double_tessellation orientedFundamentalPolygon_eq_union)
open SpectralTrace.BolzaTriangleGeometryMirrors (polygon oblique_mirror_comp_axis)
open SpectralTrace.BolzaTriangleGeometryNormalizer (orientedGroup)
open SpectralTrace.BolzaTriangleGeometryOrbifold (orbitProjection orbitProjection_eq_iff)
open KleinOctagonMirrors (region)
open PaperSkeleton.SurfaceTheta.DoubleTrial.KleinDensity (d)

def reflectedRegion : Set ℍ := mirror '' region

theorem mem_reflectedRegion_iff (z : ℍ) : z ∈ reflectedRegion ↔ mirror z ∈ region := by
  constructor
  · rintro ⟨w, hw, rfl⟩
    simpa only [R2EOctagonBelyiSide.SectorReflection.mirror_mirror] using hw
  · intro hz
    exact ⟨mirror z, hz, R2EOctagonBelyiSide.SectorReflection.mirror_mirror z⟩

private theorem triangle_convex : Convex ℝ KleinOctagonSquare.triangle := by
  let X : ThinPartFermi.Plane →ₗ[ℝ] ℝ := LinearMap.fst ℝ ℝ ℝ
  let Y : ThinPartFermi.Plane →ₗ[ℝ] ℝ := LinearMap.snd ℝ ℝ ℝ
  let B := KleinOctagonSquare.chi • X - Y
  have he : KleinOctagonSquare.triangle =
      X ⁻¹' Ioi 0 ∩ (X ⁻¹' Iio (Real.sqrt KleinOctagonSquare.chi) ∩
        (Y ⁻¹' Ioi 0 ∩ B ⁻¹' Ioi 0)) := by
    ext p
    change (0 < p.1 ∧ p.1 < Real.sqrt KleinOctagonSquare.chi ∧ 0 < p.2 ∧
      p.2 < KleinOctagonSquare.chi * p.1) ↔
      (0 < p.1 ∧ p.1 < Real.sqrt KleinOctagonSquare.chi ∧ 0 < p.2 ∧
        0 < KleinOctagonSquare.chi * p.1 - p.2)
    simp only [sub_pos]
  rw [he]
  exact ((convex_Ioi 0).linear_preimage X).inter
    (((convex_Iio _).linear_preimage X).inter
      (((convex_Ioi 0).linear_preimage Y).inter ((convex_Ioi 0).linear_preimage B)))

/-- The inverse Klein map gives a connected reflected interior. -/
theorem reflectedRegion_preconnected : IsPreconnected reflectedRegion := by
  let T := KleinOctagonSquare.triangle
  letI : PreconnectedSpace T := isPreconnected_iff_preconnectedSpace.mp triangle_convex.isPreconnected
  let x (p : T) : ThinPartFermi.Plane := ((p : ThinPartFermi.Plane).2, (p : ThinPartFermi.Plane).1)
  have hpos (p : T) : 0 < d (x p) := by
    have h := KleinOctagonMirrorBijection.triangle_d_pos p.property
    unfold d at h ⊢
    change 0 < 1 - (p : ThinPartFermi.Plane).2 * (p : ThinPartFermi.Plane).2 -
      (p : ThinPartFermi.Plane).1 * (p : ThinPartFermi.Plane).1
    linarith only [h]
  let f (p : T) := mirror (PaperSkeleton.SurfaceTheta.DoubleTrial.KleinDensity.lift (x p) (hpos p))
  have hF : Continuous f := by
    apply UpperHalfPlane.isEmbedding_coe.continuous_iff.mpr
    have hx : Continuous x :=
      (continuous_snd.comp continuous_subtypeVal).prodMk
        (continuous_fst.comp continuous_subtypeVal)
    let D (p : T) := 1 - (x p).2
    have hD : Continuous D := continuous_const.sub (continuous_snd.comp hx)
    have hn (p : T) : D p ≠ 0 :=
      (PaperSkeleton.SurfaceTheta.DoubleTrial.KleinDensity.denominator_pos _ (hpos p)).ne'
    let A (p : T) := 1 - (x p).1 * (x p).1 - (x p).2 * (x p).2
    have hA : Continuous A :=
      (continuous_const.sub ((continuous_fst.comp hx).mul (continuous_fst.comp hx))).sub
        ((continuous_snd.comp hx).mul (continuous_snd.comp hx))
    have hre := Complex.continuous_ofReal.comp (((continuous_fst.comp hx).div hD hn).neg)
    have him := Complex.continuous_ofReal.comp ((Real.continuous_sqrt.comp hA).div hD hn)
    have hI : Continuous (fun _ : T => Complex.I) := continuous_const
    convert hre.add (him.mul hI) using 1
    funext p
    have hquot (y : ℝ) : (y : ℂ) / (1 - ((x p).2 : ℂ)) =
        ((y / (1 - (x p).2) : ℝ) : ℂ) := by
      push_cast <;> rfl
    apply Complex.ext <;>
      simp [f, A, D, PaperSkeleton.SurfaceTheta.DoubleTrial.KleinDensity.coordinates,
        PaperSkeleton.SurfaceTheta.DoubleTrial.KleinDensity.lift,
        PaperSkeleton.SurfaceTheta.DoubleTrial.KleinDensity.d,
        PaperSkeleton.SurfaceTheta.DoubleTrial.KleinDensity.denominator] <;>
      simp only [hquot, Complex.ofReal_re, Complex.ofReal_im, neg_zero, zero_add, add_zero]
  have hcoord (p : T) :
      KleinOctagonMirrors.coordinates
        (PaperSkeleton.SurfaceTheta.DoubleTrial.KleinDensity.lift (x p) (hpos p)) = p := by
    unfold KleinOctagonMirrors.coordinates
    rw [PaperSkeleton.SurfaceTheta.DoubleTrial.KleinDensity.project_lift]
  have he : range f = reflectedRegion := by
    ext z
    constructor
    · rintro ⟨p, rfl⟩
      exact ⟨_, (KleinOctagonMirrors.mem_region_iff _).mpr (by rw [hcoord]; exact p.property), rfl⟩
    · rintro ⟨w, hw, rfl⟩
      let p : T := ⟨KleinOctagonMirrors.coordinates w, (KleinOctagonMirrors.mem_region_iff _).mp hw⟩
      have hl : PaperSkeleton.SurfaceTheta.DoubleTrial.KleinDensity.lift (x p) (hpos p) ∈ region :=
        (KleinOctagonMirrors.mem_region_iff _).mpr (by rw [hcoord]; exact p.property)
      have h := KleinOctagonMirrorBijection.coordinates_bijOn.2.1 hl hw (hcoord p)
      exact ⟨p, congrArg mirror h⟩
  exact he ▸ isPreconnected_range hF

private theorem region_eq_interior : region = interior polygon.carrier := by
  rw [SpectralTrace.BolzaTriangleGeometryChamber.chamber.carrier_toConvexPolygon]
  exact KleinOctagonMirrorInterior.region_eq_interior

private theorem orbit_injOn_double :
    InjOn orbitProjection (interior orientedFundamentalPolygon) := by
  intro z hz w hw he
  by_contra hne
  have horb : w ∈ MulAction.orbit polygon.triangleGroup z := Quotient.exact he.symm
  obtain ⟨g, hg⟩ := MulAction.mem_orbit_iff.mp horb
  have hg_ne : g ≠ 1 := by
    intro hi
    subst g
    exact hne (by simpa using hg)
  have hdisj := double_tessellation.2 g hg_ne
  exact Set.disjoint_left.mp hdisj ⟨z, hz, hg⟩ hw

private theorem region_subset_double : region ⊆ interior orientedFundamentalPolygon := by
  rw [region_eq_interior, orientedFundamentalPolygon_eq_union]
  exact interior_mono subset_union_left

local notation "sideReflection" => geodesicReflection (polygon.sideGeodesic 0)

private theorem reflected_side_subset_double :
    sideReflection '' region ⊆ interior orientedFundamentalPolygon := by
  rw [region_eq_interior]
  have hO : IsOpen (sideReflection '' interior polygon.carrier) :=
    (geodesicReflection (polygon.sideGeodesic 0)).toHomeomorph.isOpenMap _ isOpen_interior
  have hSub : sideReflection '' interior polygon.carrier ⊆ orientedFundamentalPolygon := by
    rw [orientedFundamentalPolygon_eq_union]
    exact (image_mono interior_subset).trans subset_union_right
  rw [← hO.interior_eq]
  exact interior_mono hSub

private theorem sideReflection_apply (z : ℍ) :
    sideReflection z = (↑(r⁻¹) : ℍ ≃ᵢ ℍ) (mirror z) := by
  have h :
      geodesicReflectionComp (polygon.sideGeodesic 0) 1 • imaginaryAxisReflection z =
        sideReflection z := by
    rw [geodesicReflectionComp_smul, geodesicReflection_one,
      imaginaryAxisReflection_imaginaryAxisReflection]
  rw [← h, oblique_mirror_comp_axis, ← nativeProjective_apply, nativeProjective_project]
  change ThinPartUniformizingAction.nativeSL2 R2AOctagonGenerators.MatrixBase.R⁻¹
    (imaginaryAxisReflection z) = _
  rw [map_inv, Subgroup.coe_inv]
  congr 1
  apply UpperHalfPlane.ext_re_im <;> simp [mirror]

private def turn : orientedGroup := ⟨rotation, Subgroup.subset_closure (by simp)⟩

private theorem orbit_sideReflection (z : ℍ) :
    orbitProjection (mirror z) = orbitProjection (sideReflection z) :=
  (orbitProjection_eq_iff _ _).mpr ⟨turn⁻¹, (sideReflection_apply z).symm⟩

private theorem axisRatio_mirror (z : ℍ) : axisRatio (mirror z) = axisRatio z := by
  rw [axisRatio, mirror_modulusSq] <;> rfl

private theorem axisRatio_rot_lt {z : ℍ} (hz : z ∈ region) :
    axisRatio ((r : ℍ ≃ᵢ ℍ) z) < axisRatio z := by
  have ha : 0 < a := by unfold a; positivity
  have hχa : (Real.sqrt 2 - 1) * a = 1 := by
    have h := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    unfold a
    nlinarith only [h]
  have hz' : 2 * z.re < (Real.sqrt 2 - 1) * (modulusSq z - 1) := by
    apply (mul_lt_mul_iff_of_pos_left ha).mp
    rw [show a * ((Real.sqrt 2 - 1) * (modulusSq z - 1)) = modulusSq z - 1 by
      calc
        _ = ((Real.sqrt 2 - 1) * a) * (modulusSq z - 1) := by ring
        _ = _ := by rw [hχa, one_mul]]
    change a * (2 * z.re) < Complex.normSq (z : ℂ) - 1
    simpa only [← mul_assoc, mul_comm a (2 : ℝ)] using hz.2.1
  have hT : 0 < modulusSq z + 1 := by rw [modulusSq_eq]; positivity
  have hs : 0 < Real.sqrt 2 / 2 := by positivity
  have haxial : (Real.sqrt 2 / 2) * (modulusSq z - 1) +
      (Real.sqrt 2 / 2) * ((Real.sqrt 2 - 1) * (modulusSq z - 1)) = modulusSq z - 1 := by
    linear_combination (modulusSq z - 1) / 2 * Bolza.BolzaQuaternionOrder.sqrt2_mul
  rw [axisRatio_r, axisRatio, div_lt_div_iff_of_pos_right hT]
  calc
    _ < (Real.sqrt 2 / 2) * (modulusSq z - 1) +
        (Real.sqrt 2 / 2) * ((Real.sqrt 2 - 1) * (modulusSq z - 1)) :=
      add_lt_add_right (mul_lt_mul_of_pos_left hz' hs) _
    _ = _ := haxial

private theorem axisRatio_sideReflection (z : ℍ) :
    axisRatio (sideReflection z) = axisRatio ((r : ℍ ≃ᵢ ℍ) z) := by
  rw [sideReflection_apply, axisRatio_r_inv, axisRatio_r, mirror_modulusSq, mirror_re]
  congr 1
  ring

private theorem sideReflection_outside {z : ℍ} (hz : z ∈ region) :
    sideReflection z ∉ region := by
  intro hw
  have h₁ := axisRatio_rot_lt hz
  rw [← axisRatio_sideReflection] at h₁
  have h₂ := axisRatio_rot_lt hw
  have he : (r : ℍ ≃ᵢ ℍ) (sideReflection z) = mirror z := by
    rw [sideReflection_apply, Subgroup.coe_inv]
    exact (r : ℍ ≃ᵢ ℍ).apply_symm_apply _
  rw [he, axisRatio_mirror] at h₂
  exact (lt_asymm h₁ h₂)

/-- The two open triangles of the oriented fundamental double. -/
def openHalf (reflected : Bool) : Set ℍ :=
  if reflected then sideReflection '' region else region

theorem openHalf_subset_double (b : Bool) :
    openHalf b ⊆ interior orientedFundamentalPolygon := by
  cases b
  · exact region_subset_double
  · exact reflected_side_subset_double

private theorem disjoint_openHalf : Disjoint (openHalf false) (openHalf true) := by
  apply Set.disjoint_left.mpr
  rintro z hz ⟨w, hw, rfl⟩
  exact sideReflection_outside hw hz

/-- The interiors of different translated halves are disjoint, including
the two halves of the same translated fundamental double. -/
theorem disjoint_translated_openHalf {g k : polygon.triangleGroup} {b c : Bool}
    (hne : g ≠ k ∨ b ≠ c) :
    Disjoint ((g : PSL(2, ℝ)) • openHalf b) ((k : PSL(2, ℝ)) • openHalf c) := by
  apply Set.disjoint_left.mpr
  rintro x ⟨p, hp, hpx⟩ ⟨q, hq, hqx⟩
  change (g : PSL(2, ℝ)) • p = x at hpx
  change (k : PSL(2, ℝ)) • q = x at hqx
  have he : ((g⁻¹ * k : polygon.triangleGroup) : PSL(2, ℝ)) • q = p := by
    change ((g : PSL(2, ℝ))⁻¹ * (k : PSL(2, ℝ))) • q = p
    rw [mul_smul, hqx, ← hpx, inv_smul_smul]
  by_cases hgk : g = k
  · have hbc := hne.resolve_left (fun h => h hgk)
    subst k
    have hqp : q = p := by simpa using he
    subst q
    cases b <;> cases c
    · exact hbc rfl
    · exact Set.disjoint_left.mp disjoint_openHalf hp hq
    · exact Set.disjoint_left.mp disjoint_openHalf hq hp
    · exact hbc rfl
  · have hk : g⁻¹ * k ≠ 1 := fun e => hgk (inv_mul_eq_one.mp e)
    exact Set.disjoint_left.mp (double_tessellation.2 _ hk)
      ⟨q, openHalf_subset_double c hq, he⟩ (openHalf_subset_double b hp)

theorem orbit_injOn_region : InjOn orbitProjection region :=
  orbit_injOn_double.mono region_subset_double

theorem orbit_injOn_reflectedRegion : InjOn orbitProjection reflectedRegion := by
  rintro z ⟨a, ha, rfl⟩ w ⟨b, hb, rfl⟩ h
  have h' : orbitProjection (sideReflection a) = orbitProjection (sideReflection b) :=
    (orbit_sideReflection a).symm.trans (h.trans (orbit_sideReflection b))
  have he := orbit_injOn_double
    (reflected_side_subset_double ⟨a, ha, rfl⟩)
    (reflected_side_subset_double ⟨b, hb, rfl⟩) h'
  exact congrArg mirror ((geodesicReflection (polygon.sideGeodesic 0)).injective he)

theorem orbit_separates_regions {z w : ℍ} (hz : z ∈ region) (hw : w ∈ reflectedRegion) :
    orbitProjection z ≠ orbitProjection w := by
  rintro he
  obtain ⟨v, hv, rfl⟩ := hw
  have h := orbit_injOn_double (region_subset_double hz)
    (reflected_side_subset_double ⟨v, hv, rfl⟩)
    (he.trans (orbit_sideReflection v))
  exact sideReflection_outside hv (h ▸ hz)

theorem orbit_separates_mirror {z : ℍ} (hz : z ∈ reflectedRegion) :
    orbitProjection z ≠ orbitProjection (mirror z) := by
  exact (orbit_separates_regions ((mem_reflectedRegion_iff _).mp hz) hz).symm

end Bolza.KYBall.OctagonTriangleInteriors

#print axioms Bolza.KYBall.OctagonTriangleInteriors.reflectedRegion_preconnected
#print axioms Bolza.KYBall.OctagonTriangleInteriors.orbit_injOn_region
#print axioms Bolza.KYBall.OctagonTriangleInteriors.orbit_injOn_reflectedRegion
#print axioms Bolza.KYBall.OctagonTriangleInteriors.orbit_separates_regions
#print axioms Bolza.KYBall.OctagonTriangleInteriors.orbit_separates_mirror

#print axioms Bolza.KYBall.OctagonTriangleInteriors.openHalf_subset_double
#print axioms Bolza.KYBall.OctagonTriangleInteriors.disjoint_translated_openHalf
