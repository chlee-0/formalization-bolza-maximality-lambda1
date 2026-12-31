/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThinPartCellRadial
public import Bolza.ThinPartCellPartition

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Bolza.ThinPartFanMeasure
open Topology Set Metric MeasureTheory
open scoped UpperHalfPlane
open ThinPartFermi (Plane)
open ThinPartNativeHalfspaces ThinPartCellRadial ThinPartCellSides
open ThinPartEmbeddedCollar ThinPartAmbientCharts ThinPartBisectorIntersections
open ThinPartBisectorMeasure ThinPartQuotientNullity

/-- The literal upstairs segment in the actual affine distance coordinates. -/
def spoke (x z : ℍ) : Set ℍ :=
  {q | ∃ t : ℝ, 0≤t ∧ t≤1 ∧ coordinates q=(1-t) • coordinates x+t • coordinates z}

/-- Every actual coordinate spoke has zero hyperbolic Gram area, including the constant spoke. -/
theorem spoke_null (x z : ℍ) : (volume : Measure ℍ) (spoke x z)=0 := by
  by_cases hr : z.re=x.re
  · apply measure_mono_null _ (vertical_null x.re)
    rintro q ⟨t,_,_,he⟩
    have hf := congrArg Prod.fst he
    change q.re=(1-t)*x.re+t*z.re at hf
    rw [hr] at hf
    change q.re=x.re
    nlinarith
  · let c : ℝ := ((z.re^2+z.im^2)-(x.re^2+x.im^2))/(2*(z.re-x.re))
    have hd : z.re-x.re≠0 := sub_ne_zero.mpr hr
    have hc : 2*c*(z.re-x.re)=(z.re^2+z.im^2)-(x.re^2+x.im^2) := by
      dsimp [c]
      field_simp
    apply measure_mono_null _ (circle_null c (Real.sqrt ((x.re-c)^2+x.im^2)))
    rintro q ⟨t,_,_,he⟩
    have hf := congrArg Prod.fst he
    have hs := congrArg Prod.snd he
    change q.re=(1-t)*x.re+t*z.re at hf
    change q.re^2+q.im^2=(1-t)*(x.re^2+x.im^2)+t*(z.re^2+z.im^2) at hs
    have hl : (z.re-x.re)*((q.re^2+q.im^2)-(x.re^2+x.im^2))=
        ((z.re^2+z.im^2)-(x.re^2+x.im^2))*(q.re-x.re) := by
      rw [hs,hf]
      ring
    rw [← hc] at hl
    have hp : (z.re-x.re)*(((q.re-c)^2+q.im^2)-((x.re-c)^2+x.im^2))=0 := by
      linear_combination hl
    have hcircle : (q.re-c)^2+q.im^2=(x.re-c)^2+x.im^2 :=
      sub_eq_zero.mp ((mul_eq_zero.mp hp).resolve_left hd)
    apply (sq_eq_sq₀ dist_nonneg (Real.sqrt_nonneg _)).mp
    rw [Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))]
    rw [Complex.dist_eq,Complex.sq_norm]
    simpa [Complex.normSq_apply,pow_two] using hcircle

/-- Actual interpolation is jointly continuous in its endpoint and interval parameter. -/
def jointPoint (x : ℍ) (p : ℍ × Set.Icc (0:ℝ) 1) : ℍ := pathPoint x p.1 p.2

theorem jointPoint_continuous (x : ℍ) : Continuous (jointPoint x) := by
  have ht : Continuous (fun p : ℍ × Set.Icc (0:ℝ) 1 => (p.2:ℝ)) :=
    continuous_subtypeVal.comp continuous_snd
  have hz := coordinates_continuous.comp (continuous_fst : Continuous (fun p : ℍ × Set.Icc (0:ℝ) 1 => p.1))
  have hc : Continuous (fun p : ℍ × Set.Icc (0:ℝ) 1 =>
      (1-(p.2:ℝ)) • coordinates x+(p.2:ℝ) • coordinates p.1) :=
    ((continuous_const.sub ht).smul continuous_const).add (ht.smul hz)
  have hh := Complex.equivRealProdCLM.symm.continuous.comp
    (hc.fst.prodMk (Real.continuous_sqrt.comp (hc.snd.sub (hc.fst.pow 2))))
  exact UpperHalfPlane.isEmbedding_coe.continuous_iff.mpr hh

theorem spoke_eq_range (x z : ℍ) : spoke x z=Set.range (pathPoint x z) := by
  ext q
  constructor
  · rintro ⟨t,ht,ht',he⟩
    refine ⟨⟨t,ht,ht'⟩,coordinates_injective ?_⟩
    rw [coordinates_pathPoint]
    exact he.symm
  · rintro ⟨t,rfl⟩
    exact ⟨t,t.property.1,t.property.2,coordinates_pathPoint x z t⟩

theorem spoke_compact (x z : ℍ) : IsCompact (spoke x z) := by
  rw [spoke_eq_range]
  exact isCompact_range (pathPoint_continuous x z)

/-- A closed fan piece is the continuous image of its actual compact overlap times the unit interval. -/
theorem fanPiece_eq_image (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (x : ℍ) (g : Γ) :
    fanPiece Γ x g=jointPoint x '' (cellOverlap Γ x g ×ˢ (univ : Set (Set.Icc (0:ℝ) 1))) := by
  ext q
  constructor
  · rintro ⟨z,hz,t,ht,ht',he⟩
    refine ⟨(z,⟨t,ht,ht'⟩),⟨hz,mem_univ _⟩,coordinates_injective ?_⟩
    exact (coordinates_pathPoint x z ⟨t,ht,ht'⟩).trans he.symm
  · rintro ⟨⟨z,t⟩,⟨hz,_⟩,rfl⟩
    exact ⟨z,hz,t,t.property.1,t.property.2,coordinates_pathPoint x z t⟩

theorem fanPiece_compact (Γ : Subgroup (ℍ ≃ᵢ ℍ)) [CompactSpace (Ambient Γ)] (x : ℍ) (g : Γ) :
    IsCompact (fanPiece Γ x g) := by
  rw [fanPiece_eq_image]
  exact ((cellOverlap_compact Γ x g).prod isCompact_univ).image (jointPoint_continuous x)

/-- The actual center and finitely many junction spokes contain all fan overlap exceptions. -/
def exceptionalFan (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (x : ℍ) : Set ℍ :=
  spoke x x ∪ ⋃ z : junctions Γ x, spoke x z

theorem exceptionalFan_null (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ)
    [CompactSpace (Ambient Γ)] (x : ℍ) : (volume : Measure ℍ) (exceptionalFan Γ x)=0 := by
  letI : Finite (junctions Γ x) := (junctions_finite Γ h x).to_subtype
  exact measure_union_null (spoke_null x x) (measure_iUnion_null (fun z => spoke_null x z))

theorem fan_intersection_subset_exceptional (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ)
    [CompactSpace (Ambient Γ)] (x : ℍ) (g k : Γ) (hg : g∈sides Γ x) (hk : k∈sides Γ x)
    (hgk : g≠k) : fanPiece Γ x g ∩ fanPiece Γ x k ⊆ exceptionalFan Γ x := by
  rintro q ⟨hqg,hqk⟩
  by_cases hqx : q=x
  · subst q
    exact Or.inl ⟨0,le_rfl,by norm_num,by simp⟩
  · obtain ⟨z,hz,_,t,ht,ht',he⟩ := fan_intersection_junction Γ h x q g k hg hk hgk hqx hqg hqk
    exact Or.inr (mem_iUnion.mpr ⟨⟨z,hz⟩,t,ht.le,ht',he⟩)

theorem fan_intersection_null (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ)
    [CompactSpace (Ambient Γ)] (x : ℍ) (g k : Γ) (hg : g∈sides Γ x) (hk : k∈sides Γ x)
    (hgk : g≠k) : (volume : Measure ℍ) (fanPiece Γ x g ∩ fanPiece Γ x k)=0 :=
  measure_mono_null (fan_intersection_subset_exceptional Γ h x g k hg hk hgk)
    (exceptionalFan_null Γ h x)

/-- Actual cell area is the sum over the proved finite set of genuine fan pieces. -/
theorem cell_fan_area (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ)
    [CompactSpace (Ambient Γ)] (x : ℍ) :
    (volume : Measure ℍ) (ThinPartNativeDirichlet.cell Γ x)=
      ∑' g : sides Γ x, (volume : Measure ℍ) (fanPiece Γ x g) := by
  letI : Finite (sides Γ x) := (sides_finite Γ h x).to_subtype
  have he : ThinPartNativeDirichlet.cell Γ x=⋃ g : sides Γ x, fanPiece Γ x g := by
    rw [cell_eq_fan Γ h x]
    ext q
    simp
  have hp : Pairwise (fun g k : sides Γ x =>
      AEDisjoint (volume : Measure ℍ) (fanPiece Γ x g) (fanPiece Γ x k)) := by
    intro g k hgk
    exact fan_intersection_null Γ h x g k g.property k.property
      (fun he => hgk (Subtype.ext he))
  rw [he]
  exact measure_iUnion₀ hp (fun g => (fanPiece_compact Γ x g).measurableSet.nullMeasurableSet)

/-- The same finite fan sum gives the actual quotient Gram area, without angle or Euler assumptions. -/
theorem quotient_fan_area (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ)
    [CompactSpace (Ambient Γ)] (x : ℍ) :
    ThinPartAmbientVolume.metricVolume Γ h univ=
      ∑' g : sides Γ x, (volume : Measure ℍ) (fanPiece Γ x g) :=
  (ThinPartCellPartition.cell_total_area Γ h x).trans (cell_fan_area Γ h x)

end Bolza.ThinPartFanMeasure
