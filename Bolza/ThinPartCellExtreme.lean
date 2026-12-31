/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThinPartBisectorIntersections
public import Mathlib.Analysis.Convex.Extreme

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Bolza.ThinPartCellExtreme
open Topology Set Metric
open scoped UpperHalfPlane
open ThinPartFermi (Plane)
open ThinPartEmbeddedCollar ThinPartAmbientCharts ThinPartNativeHalfspaces ThinPartBisectorIntersections

/-- A strict affine decomposition of an active actual cut forces activity at both ends. -/
theorem active_cut_segment_endpoints (x y p u v : ℍ)
    (hp : dist p x=dist p y) (hu : dist u x≤dist u y) (hv : dist v x≤dist v y)
    (t : ℝ) (ht : 0<t) (ht' : t<1)
    (he : coordinates p=(1-t) • coordinates u+t • coordinates v) :
    dist u x=dist u y ∧ dist v x=dist v y := by
  have hp0 := (distance_eq_iff_cut p x y).mp hp
  have hu0 := (distance_le_iff_cut u x y).mp hu
  have hv0 := (distance_le_iff_cut v x y).mp hv
  rw [he,cut_segment] at hp0
  have hu' := mul_nonpos_of_nonneg_of_nonpos (sub_pos.mpr ht').le hu0
  have hv' := mul_nonpos_of_nonneg_of_nonpos ht.le hv0
  have hmu : (1-t)*cut x y (coordinates u)=0 := by linarith
  have hmv : t*cut x y (coordinates v)=0 := by linarith
  exact ⟨(distance_eq_iff_cut u x y).mpr ((mul_eq_zero.mp hmu).resolve_left (ne_of_gt (sub_pos.mpr ht'))),
    (distance_eq_iff_cut v x y).mpr ((mul_eq_zero.mp hmv).resolve_left (ne_of_gt ht))⟩

/-- Two actual active common-anchor cuts make every strict affine decomposition trivial. -/
theorem two_cut_segment_rigid (x y z p u v : ℍ) (hy : y≠x) (hz : z≠x) (hyz : y≠z)
    (hp : dist p x=dist p y ∧ dist p x=dist p z)
    (hu : dist u x≤dist u y ∧ dist u x≤dist u z)
    (hv : dist v x≤dist v y ∧ dist v x≤dist v z)
    (t : ℝ) (ht : 0<t) (ht' : t<1)
    (he : coordinates p=(1-t) • coordinates u+t • coordinates v) : u=p ∧ v=p := by
  have hy' := active_cut_segment_endpoints x y p u v hp.1 hu.1 hv.1 t ht ht' he
  have hz' := active_cut_segment_endpoints x z p u v hp.2 hu.2 hv.2 t ht ht' he
  have hs := bisector_intersection_subsingleton x y z hy hz hyz
  exact ⟨hs ⟨hy'.1,hz'.1⟩ hp,hs ⟨hy'.2,hz'.2⟩ hp⟩

/-- Literal two-halfspace region for the actual hyperbolic distances. -/
def twoCutRegion (x y z : ℍ) : Set ℍ := {p | dist p x≤dist p y ∧ dist p x≤dist p z}

/-- The standard Mathlib extreme-point predicate holds in the actual coordinate image. -/
theorem two_cut_region_extreme (x y z p : ℍ) (hy : y≠x) (hz : z≠x) (hyz : y≠z)
    (hp : dist p x=dist p y ∧ dist p x=dist p z) :
    coordinates p∈(coordinates '' twoCutRegion x y z).extremePoints ℝ := by
  rw [mem_extremePoints_iff_left]
  refine ⟨⟨p,⟨hp.1.le,hp.2.le⟩,rfl⟩,?_⟩
  rintro _ ⟨u,hu,rfl⟩ _ ⟨v,hv,rfl⟩ ⟨a,b,ha,hb,hab,he⟩
  have hb' : b<1 := by linarith
  have hdecomp : coordinates p=(1-b) • coordinates u+b • coordinates v := by
    rw [show 1-b=a by linarith]
    exact he.symm
  exact congrArg coordinates (two_cut_segment_rigid x y z p u v hy hz hyz hp hu hv b hb hb' hdecomp).1

/-- Every actual native junction has an extreme coordinate in the entire actual cell image. -/
theorem junction_extreme (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ) (x p : ℍ)
    (hp : p∈junctions Γ x) :
    coordinates p∈(coordinates '' ThinPartNativeDirichlet.cell Γ x).extremePoints ℝ := by
  obtain ⟨hpD,g,k,hg,hk,hgk,he⟩ := hp
  have hlarge := two_cut_region_extreme x ((g : ℍ ≃ᵢ ℍ) x) ((k : ℍ ≃ᵢ ℍ) x) p
    (ThinPartCellSegments.orbit_anchor_ne Γ h x g hg) (ThinPartCellSegments.orbit_anchor_ne Γ h x k hk)
    (fun hh => hgk (orbit_injective Γ h x hh)) he
  have hsub : coordinates '' ThinPartNativeDirichlet.cell Γ x ⊆
      coordinates '' twoCutRegion x ((g : ℍ ≃ᵢ ℍ) x) ((k : ℍ ≃ᵢ ℍ) x) := by
    rintro _ ⟨q,hq,rfl⟩
    exact ⟨q,⟨hq g,hq k⟩,rfl⟩
  exact inter_extremePoints_subset_extremePoints_of_subset hsub ⟨⟨p,hpD,rfl⟩,hlarge⟩

/-- Every strict affine decomposition of a native junction inside the actual cell is trivial. -/
theorem junction_segment_rigid (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ) (x p u v : ℍ)
    (hp : p∈junctions Γ x) (hu : u∈ThinPartNativeDirichlet.cell Γ x)
    (hv : v∈ThinPartNativeDirichlet.cell Γ x) (t : ℝ) (ht : 0<t) (ht' : t<1)
    (he : coordinates p=(1-t) • coordinates u+t • coordinates v) : u=p ∧ v=p := by
  have hs := (mem_extremePoints.mp (junction_extreme Γ h x p hp)).2
    (coordinates u) ⟨u,hu,rfl⟩ (coordinates v) ⟨v,hv,rfl⟩
    ⟨1-t,t,sub_pos.mpr ht',ht,by ring,he.symm⟩
  exact ⟨coordinates_injective hs.1,coordinates_injective hs.2⟩

/-- Actual segment endpoints have standard extreme coordinates; degenerate intervals are retained. -/
theorem segment_endpoints_extreme (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ)
    [CompactSpace (Ambient Γ)] (x : ℍ) (g : Γ) (hg : g≠1) (G : ℝ → ℍ) (hG : Isometry G)
    (hrange : range G={p | dist p x=dist p ((g : ℍ ≃ᵢ ℍ) x)})
    (a b : ℝ) (hab : a≤b) (he : ThinPartCellSegments.parameters Γ x G=Icc a b) :
    coordinates (G a)∈(coordinates '' ThinPartNativeDirichlet.cell Γ x).extremePoints ℝ ∧
      coordinates (G b)∈(coordinates '' ThinPartNativeDirichlet.cell Γ x).extremePoints ℝ := by
  have hp := segment_endpoints_junctions Γ h x g hg G hG hrange a b hab he
  exact ⟨junction_extreme Γ h x (G a) hp.1,junction_extreme Γ h x (G b) hp.2⟩

/-- No junction lies strictly between distinct actual cell points in the coordinate plane. -/
theorem junction_no_open_segment (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ) (x p u v : ℍ)
    (hp : p∈junctions Γ x) (hu : u∈ThinPartNativeDirichlet.cell Γ x)
    (hv : v∈ThinPartNativeDirichlet.cell Γ x) (hne : u≠v) :
    coordinates p∉openSegment ℝ (coordinates u) (coordinates v) := by
  intro hs
  have he := (mem_extremePoints.mp (junction_extreme Γ h x p hp)).2
    (coordinates u) ⟨u,hu,rfl⟩ (coordinates v) ⟨v,hv,rfl⟩ hs
  exact hne (coordinates_injective (he.1.trans he.2.symm))

/-- The actual rational three-anchor example is an extreme point of its literal two-cut region. -/
theorem genuine_two_cut_extreme : coordinates UpperHalfPlane.I∈
    (coordinates '' twoCutRegion upperAnchor lowerAnchor rightAnchor).extremePoints ℝ := by
  have hne₁ : lowerAnchor≠upperAnchor := by
    intro he
    have ht := congrArg UpperHalfPlane.im he
    norm_num [upperAnchor,lowerAnchor] at ht
  have hne₂ : rightAnchor≠upperAnchor := by
    intro he
    have ht := congrArg UpperHalfPlane.re he
    norm_num [upperAnchor,rightAnchor] at ht
  have hne₃ : lowerAnchor≠rightAnchor := by
    intro he
    have ht := congrArg UpperHalfPlane.re he
    norm_num [lowerAnchor,rightAnchor] at ht
  apply two_cut_region_extreme upperAnchor lowerAnchor rightAnchor UpperHalfPlane.I hne₁ hne₂ hne₃
  have he := genuine_triple_intersection
  have hi : UpperHalfPlane.I∈{p : ℍ | dist p upperAnchor=dist p lowerAnchor ∧ dist p upperAnchor=dist p rightAnchor} := by
    rw [he]
    exact mem_singleton _
  exact hi

end Bolza.ThinPartCellExtreme
