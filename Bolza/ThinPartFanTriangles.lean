/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThinPartFanMeasure

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Bolza.ThinPartFanTriangles
open Topology Set Metric MeasureTheory
open scoped UpperHalfPlane ContDiff Manifold
open ThinPartFermi (Plane)
open ThinPartFermiPaths ThinPartHyperbolicDistance ThinPartBisectorGeodesics
open ThinPartNativeHalfspaces ThinPartCellRadial ThinPartFanMeasure ThinPartCellSides
open ThinPartSideInterior ThinPartCellSegments
open ThinPartEmbeddedCollar ThinPartAmbientCharts ThinPartBisectorIntersections
open ThinPartBisectorMeasure
local notation "R" => 𝓘(ℝ, ℝ)
local notation "C" => 𝓘(ℝ, ℂ)

/-- Literal upstairs spokes are exactly inverse images of the standard coordinate segments. -/
theorem spoke_mem_iff (p q z : ℍ) : z∈spoke p q ↔
    coordinates z∈segment ℝ (coordinates p) (coordinates q) := by
  rw [segment_eq_image]
  constructor
  · rintro ⟨t,ht,ht',he⟩
    exact ⟨t,⟨ht,ht'⟩,he.symm⟩
  · rintro ⟨t,⟨ht,ht'⟩,he⟩
    exact ⟨t,ht,ht',he.symm⟩

/-- Every point of the standard coordinate segment has its actual upstairs preimage. -/
theorem coordinates_spoke (p q : ℍ) : coordinates '' spoke p q=
    segment ℝ (coordinates p) (coordinates q) := by
  ext P
  constructor
  · rintro ⟨z,hz,rfl⟩
    exact (spoke_mem_iff p q z).mp hz
  · rw [segment_eq_image]
    rintro ⟨t,⟨ht,ht'⟩,rfl⟩
    exact ⟨interpolate p q t ht ht',⟨t,ht,ht',coordinates_interpolate p q t ht ht'⟩,
      coordinates_interpolate p q t ht ht'⟩

/-- Actual cell overlap cuts remain equalities on the whole segment between any two overlap points. -/
theorem overlap_spoke_subset (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (x : ℍ) (g : Γ) (p q : ℍ)
    (hp : p∈cellOverlap Γ x g) (hq : q∈cellOverlap Γ x g) :
    spoke p q ⊆ cellOverlap Γ x g := by
  rw [cellOverlap_eq] at hp hq ⊢
  rintro z ⟨t,ht,ht',he⟩
  have hz := cell_interpolation Γ x p q hp.1 hq.1 t ht ht'
  have heq : z=interpolate p q t ht ht' := coordinates_injective
    (he.trans (coordinates_interpolate p q t ht ht').symm)
  refine ⟨heq.symm ▸ hz,(distance_eq_iff_cut z x _).mpr ?_⟩
  rw [he,cut_segment,(distance_eq_iff_cut p x _).mp hp.2,
    (distance_eq_iff_cut q x _).mp hq.2]
  ring

/-- Genuine actual sides are exactly their endpoint coordinate segments, with their minimizing line retained. -/
theorem side_segment_model (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ)
    [CompactSpace (Ambient Γ)] (x : ℍ) (g : Γ) (hg : g∈sides Γ x) :
    ∃ (G : ℝ → ℍ) (a b : ℝ), Isometry G ∧ ContMDiff R C ω G ∧ a<b ∧
      cellOverlap Γ x g=spoke (G a) (G b) ∧
      junctions Γ x ∩ cellOverlap Γ x g={G a,G b} ∧
      (∀ s t : ℝ, conformalPathLength (fun u => G ((1-u)*s+u*t))=edist (G s) (G t)) := by
  have hgcopy := hg
  obtain ⟨hg1,p,q,hp,hq,hpq⟩ := hgcopy
  obtain ⟨G,a,b,hG,hGa,_,hab,_,him,hlen,_,hJ,ho⟩ :=
    overlap_ordered_interval Γ h x g hg1 ⟨p,hp⟩
  have hne : a≠b := by
    intro he
    have hs : cellOverlap Γ x g={G b} := by simpa only [he,Icc_self,image_singleton] using him
    rw [hs,mem_singleton_iff] at hp hq
    exact hpq (hp.trans hq.symm)
  have ha : G a∈cellOverlap Γ x g := him.symm ▸ mem_image_of_mem G ⟨le_rfl,hab⟩
  have hb : G b∈cellOverlap Γ x g := him.symm ▸ mem_image_of_mem G ⟨hab,le_rfl⟩
  refine ⟨G,a,b,hG,hGa,lt_of_le_of_ne hab hne,?_,hJ,hlen⟩
  apply subset_antisymm
  · intro z hz
    obtain ⟨r,hr,rfl⟩ := him ▸ hz
    apply (spoke_mem_iff _ _ _).mpr
    by_cases hra : r=a
    · subst r; exact left_mem_segment _ _ _
    by_cases hrb : r=b
    · subst r; exact right_mem_segment _ _ _
    exact openSegment_subset_segment _ _ _ (ho a r b
      (lt_of_le_of_ne hr.1 (Ne.symm hra)) (lt_of_le_of_ne hr.2 hrb))
  · exact overlap_spoke_subset Γ x g (G a) (G b) ha hb

/-- The triangle is a literal barycentric subset of the original upper half-plane. -/
def triangle (x p q : ℍ) : Set ℍ :=
  {z | ∃ u v : ℝ, 0≤u ∧ 0≤v ∧ u+v≤1 ∧
    coordinates z=(1-u-v) • coordinates x+u • coordinates p+v • coordinates q}

/-- The literal triangle is exactly the nested spoke region, retaining the center case. -/
theorem triangle_nested (x p q z : ℍ) :
    (∃ w∈spoke p q,z∈spoke x w) ↔ z∈triangle x p q := by
  constructor
  · rintro ⟨w,hw,t,ht,ht',hz⟩
    obtain ⟨r,hr,hr',hwc⟩ := hw
    refine ⟨t*(1-r),t*r,mul_nonneg ht (sub_nonneg.mpr hr'),mul_nonneg ht hr,?_,?_⟩
    · nlinarith
    · rw [hz,hwc]
      apply Prod.ext <;> dsimp <;> ring
  · rintro ⟨u,v,hu,hv,huv,hz⟩
    have ht : 0≤u+v := add_nonneg hu hv
    by_cases ht0 : u+v=0
    · have hu0 : u=0 := by linarith
      have hv0 : v=0 := by linarith
      refine ⟨p,(spoke_mem_iff p q p).mpr (left_mem_segment _ _ _),0,le_rfl,by norm_num,?_⟩
      simpa only [hu0,hv0,sub_zero,one_smul,zero_smul,add_zero] using hz
    · have htpos : 0<u+v := lt_of_le_of_ne ht (Ne.symm ht0)
      have hr : 0≤v/(u+v) := div_nonneg hv ht
      have hr' : v/(u+v)≤1 := (div_le_one htpos).mpr (by linarith)
      let w := interpolate p q (v/(u+v)) hr hr'
      refine ⟨w,⟨v/(u+v),hr,hr',coordinates_interpolate p q _ hr hr'⟩,
        u+v,ht,huv,?_⟩
      rw [hz,show coordinates w=(1-v/(u+v)) • coordinates p+(v/(u+v)) • coordinates q
        from coordinates_interpolate p q _ hr hr']
      apply Prod.ext <;> dsimp <;> field_simp <;> ring

/-- A fan with endpoint-segment base is exactly its actual barycentric triangle. -/
theorem fan_eq_triangle (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (x : ℍ) (g : Γ) (p q : ℍ)
    (he : cellOverlap Γ x g=spoke p q) : fanPiece Γ x g=triangle x p q := by
  ext z
  change (∃ w∈cellOverlap Γ x g,z∈spoke x w) ↔ z∈triangle x p q
  rw [he]
  exact triangle_nested x p q z

/-- Every actual genuine side has two distinct actual endpoint junctions and its fan is their triangle. -/
theorem side_triangle_exists (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ)
    [CompactSpace (Ambient Γ)] (x : ℍ) (g : Γ) (hg : g∈sides Γ x) :
    ∃ p q : ℍ, p≠q ∧ junctions Γ x ∩ cellOverlap Γ x g={p,q} ∧
      cellOverlap Γ x g=spoke p q ∧ fanPiece Γ x g=triangle x p q := by
  obtain ⟨G,a,b,hG,_,hab,he,hJ,_⟩ := side_segment_model Γ h x g hg
  exact ⟨G a,G b,(fun hh => (ne_of_lt hab) (hG.injective hh)),hJ,he,fan_eq_triangle Γ x g _ _ he⟩

/-- Actual endpoint choices come from the derived genuine-side interval, not supplied polygon data. -/
def sideStart (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ)
    [CompactSpace (Ambient Γ)] (x : ℍ) (g : sides Γ x) : ℍ :=
  (side_triangle_exists Γ h x g g.property).choose

def sideEnd (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ)
    [CompactSpace (Ambient Γ)] (x : ℍ) (g : sides Γ x) : ℍ :=
  (side_triangle_exists Γ h x g g.property).choose_spec.choose

theorem side_endpoints (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ)
    [CompactSpace (Ambient Γ)] (x : ℍ) (g : sides Γ x) :
    sideStart Γ h x g≠sideEnd Γ h x g ∧
      junctions Γ x ∩ cellOverlap Γ x g={sideStart Γ h x g,sideEnd Γ h x g} ∧
      cellOverlap Γ x g=spoke (sideStart Γ h x g) (sideEnd Γ h x g) ∧
      fanPiece Γ x g=triangle x (sideStart Γ h x g) (sideEnd Γ h x g) :=
  (side_triangle_exists Γ h x g g.property).choose_spec.choose_spec

/-- Literal genuine endpoint triangles, with the already derived actual measure sum. -/
theorem quotient_triangle_area (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ)
    [CompactSpace (Ambient Γ)] (x : ℍ) :
    ThinPartAmbientVolume.metricVolume Γ h univ=
      ∑' g : sides Γ x, (volume : Measure ℍ)
        (triangle x (sideStart Γ h x g) (sideEnd Γ h x g)) := by
  rw [quotient_fan_area Γ h x]
  exact tsum_congr (fun g => congrArg (fun s : Set ℍ => (volume : Measure ℍ) s)
    (side_endpoints Γ h x g).2.2.2)

/-- Any two actual upstairs points lie on a constructed ordered analytic minimizing Fermi line. -/
theorem pair_ordered_line (p q : ℍ) :
    ∃ (G : ℝ → ℍ) (s t : ℝ), Isometry G ∧ ContMDiff R C ω G ∧ G s=p ∧ G t=q ∧
      (∀ a b : ℝ, conformalPathLength (fun u => G ((1-u)*a+u*b))=edist (G a) (G b)) ∧
      (∀ a r b : ℝ, a<r → r<b →
        coordinates (G r)∈openSegment ℝ (coordinates (G a)) (coordinates (G b))) := by
  obtain ⟨a,u,v,hp,hq,hv⟩ := exists_fermi_line p q
  rcases hv with ⟨hu,hv⟩ | hv
  · have he (w : Plane) (hw : w.1=0) : ((0:ℝ),w.2)=w := Prod.ext hw.symm rfl
    refine ⟨verticalLine a,u.2,v.2,(verticalLine_laws a).1,(verticalLine_laws a).2.1,?_,?_,
      (verticalLine_laws a).2.2,vertical_open_segment a⟩
    · change a +ᵥ ThinPartFermi.lift 1 (0,u.2)=p
      rw [he u hu]; exact hp
    · change a +ᵥ ThinPartFermi.lift 1 (0,v.2)=q
      rw [he v hv]; exact hq
  · refine ⟨radialLine a u.2,u.1,v.1,(radialLine_laws a u.2).1,(radialLine_laws a u.2).2.1,
      hp,?_,(radialLine_laws a u.2).2.2,radial_open_segment a u.2⟩
    change a +ᵥ ThinPartFermi.lift 1 (v.1,u.2)=q
    rw [show (v.1,u.2)=v from Prod.ext rfl hv]
    exact hq

/-- Either orientation of a line parameter gives the same actual coordinate spoke. -/
theorem model_affine_spoke (G : ℝ → ℍ)
    (ho : ∀ a r b : ℝ, a<r → r<b →
      coordinates (G r)∈openSegment ℝ (coordinates (G a)) (coordinates (G b)))
    (s t u : ℝ) (hu : 0≤u) (hu' : u≤1) :
    G ((1-u)*s+u*t)∈spoke (G s) (G t) := by
  let r := (1-u)*s+u*t
  have forward (a b : ℝ) (ha : a≤r) (hb : r≤b) :
      coordinates (G r)∈segment ℝ (coordinates (G a)) (coordinates (G b)) := by
    by_cases he : r=a
    · rw [he]; exact left_mem_segment _ _ _
    by_cases he' : r=b
    · rw [he']; exact right_mem_segment _ _ _
    exact openSegment_subset_segment _ _ _ (ho a r b
      (lt_of_le_of_ne ha (Ne.symm he)) (lt_of_le_of_ne hb he'))
  apply (spoke_mem_iff _ _ _).mpr
  by_cases hst : s≤t
  · apply forward s t <;> dsimp [r] <;>
      nlinarith [mul_nonneg hu (sub_nonneg.mpr hst),mul_nonneg (sub_nonneg.mpr hu') (sub_nonneg.mpr hst)]
  · have hts := le_of_not_ge hst
    rw [segment_symm]
    apply forward t s <;> dsimp [r] <;>
      nlinarith [mul_nonneg hu (sub_nonneg.mpr hts),mul_nonneg (sub_nonneg.mpr hu') (sub_nonneg.mpr hts)]

/-- Each literal spoke contains an actual globally analytic path attaining the endpoint distance. -/
theorem spoke_minimizing_path (p q : ℍ) :
    ∃ H : ℝ → ℍ, ContMDiff R C ω H ∧ H 0=p ∧ H 1=q ∧
      conformalPathLength H=edist p q ∧ ∀ u∈Icc (0:ℝ) 1, H u∈spoke p q := by
  obtain ⟨G,s,t,_,hG,hp,hq,hlen,ho⟩ := pair_ordered_line p q
  have hf : ContDiff ℝ ω (fun u : ℝ => (1-u)*s+u*t) :=
    ((contDiff_const.sub contDiff_id).mul contDiff_const).add (contDiff_id.mul contDiff_const)
  refine ⟨fun u => G ((1-u)*s+u*t),hG.comp hf.contMDiff,?_,?_,?_,?_⟩
  · simpa using hp
  · simpa using hq
  · rw [← hp,← hq]; exact hlen s t
  · intro u hu
    rw [← hp,← hq]
    exact model_affine_spoke G ho s t u hu.1 hu.2

/-- All three actual coordinate spokes are contained in the literal triangle. -/
theorem triangle_spokes (x p q : ℍ) :
    spoke x p ⊆ triangle x p q ∧ spoke p q ⊆ triangle x p q ∧ spoke q x ⊆ triangle x p q := by
  refine ⟨?_,?_,?_⟩
  · rintro z ⟨t,ht,ht',hz⟩
    refine ⟨t,0,ht,le_rfl,by linarith,?_⟩
    simpa using hz
  · rintro z ⟨t,ht,ht',hz⟩
    refine ⟨1-t,t,sub_nonneg.mpr ht',ht,by linarith,?_⟩
    rw [hz]
    apply Prod.ext <;> dsimp <;> ring
  · rintro z ⟨t,ht,ht',hz⟩
    refine ⟨0,1-t,le_rfl,sub_nonneg.mpr ht',by linarith,?_⟩
    rw [hz]
    apply Prod.ext <;> dsimp <;> ring

/-- The actual triangle has three analytic distance-attaining boundary paths. -/
theorem triangle_minimizers (x p q : ℍ) :
    ∃ A B D : ℝ → ℍ,
      (ContMDiff R C ω A ∧ A 0=x ∧ A 1=p ∧ conformalPathLength A=edist x p ∧
        ∀ u∈Icc (0:ℝ) 1, A u∈triangle x p q) ∧
      (ContMDiff R C ω B ∧ B 0=p ∧ B 1=q ∧ conformalPathLength B=edist p q ∧
        ∀ u∈Icc (0:ℝ) 1, B u∈triangle x p q) ∧
      (ContMDiff R C ω D ∧ D 0=q ∧ D 1=x ∧ conformalPathLength D=edist q x ∧
        ∀ u∈Icc (0:ℝ) 1, D u∈triangle x p q) := by
  obtain ⟨A,hA,hA0,hA1,hAl,hAs⟩ := spoke_minimizing_path x p
  obtain ⟨B,hB,hB0,hB1,hBl,hBs⟩ := spoke_minimizing_path p q
  obtain ⟨D,hD,hD0,hD1,hDl,hDs⟩ := spoke_minimizing_path q x
  exact ⟨A,B,D,⟨hA,hA0,hA1,hAl,fun u hu => (triangle_spokes x p q).1 (hAs u hu)⟩,
    ⟨hB,hB0,hB1,hBl,fun u hu => (triangle_spokes x p q).2.1 (hBs u hu)⟩,
    ⟨hD,hD0,hD1,hDl,fun u hu => (triangle_spokes x p q).2.2 (hDs u hu)⟩⟩

/-- Actual chosen fan triangles are compact, so their existing Gram areas are Borel areas. -/
theorem side_triangle_compact (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ)
    [CompactSpace (Ambient Γ)] (x : ℍ) (g : sides Γ x) :
    IsCompact (triangle x (sideStart Γ h x g) (sideEnd Γ h x g)) := by
  rw [← (side_endpoints Γ h x g).2.2.2]
  exact fanPiece_compact Γ x g

/-- The actual center is strictly off the base's full bisector and both distinct endpoints lie on it. -/
theorem side_triangle_cut_data (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ)
    [CompactSpace (Ambient Γ)] (x : ℍ) (g : sides Γ x) :
    sideStart Γ h x g≠sideEnd Γ h x g ∧
      cut x (((g : Γ) : ℍ ≃ᵢ ℍ) x) (coordinates (sideStart Γ h x g))=0 ∧
      cut x (((g : Γ) : ℍ ≃ᵢ ℍ) x) (coordinates (sideEnd Γ h x g))=0 ∧
      cut x (((g : Γ) : ℍ ≃ᵢ ℍ) x) (coordinates x)<0 := by
  have he := side_endpoints Γ h x g
  have hp : sideStart Γ h x g∈cellOverlap Γ x g := by
    rw [he.2.2.1]
    exact (spoke_mem_iff _ _ _).mpr (left_mem_segment _ _ _)
  have hq : sideEnd Γ h x g∈cellOverlap Γ x g := by
    rw [he.2.2.1]
    exact (spoke_mem_iff _ _ _).mpr (right_mem_segment _ _ _)
  rw [cellOverlap_eq] at hp hq
  have hw := ThinPartJunctionNormals.weight_pos x (((g : Γ) : ℍ ≃ᵢ ℍ) x)
    (orbit_anchor_ne Γ h x g g.property.1)
  exact ⟨he.1,(distance_eq_iff_cut _ _ _).mp hp.2,(distance_eq_iff_cut _ _ _).mp hq.2,
    neg_pos.mp hw⟩

/-- The actual cell is the finite union of its actual chosen endpoint triangles. -/
theorem cell_eq_triangles (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ)
    [CompactSpace (Ambient Γ)] (x : ℍ) :
    ThinPartNativeDirichlet.cell Γ x=⋃ g : sides Γ x,
      triangle x (sideStart Γ h x g) (sideEnd Γ h x g) := by
  have he : ThinPartNativeDirichlet.cell Γ x=⋃ g : sides Γ x,fanPiece Γ x g := by
    rw [cell_eq_fan Γ h x]
    ext z
    simp
  rw [he]
  exact iUnion_congr (fun g => (side_endpoints Γ h x g).2.2.2)

/-- Distinct actual endpoint triangles have zero intersection for the original hyperbolic area. -/
theorem triangles_inter_null (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ)
    [CompactSpace (Ambient Γ)] (x : ℍ) (g k : sides Γ x) (hgk : g≠k) :
    (volume : Measure ℍ) (triangle x (sideStart Γ h x g) (sideEnd Γ h x g) ∩
      triangle x (sideStart Γ h x k) (sideEnd Γ h x k))=0 := by
  rw [← (side_endpoints Γ h x g).2.2.2,← (side_endpoints Γ h x k).2.2.2]
  exact fan_intersection_null Γ h x g k g.property k.property
    (fun hh => hgk (Subtype.ext hh))

/-- Genuine actual fan triangles have nonzero coordinate determinant at their actual center. -/
theorem side_triangle_det_ne (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ)
    [CompactSpace (Ambient Γ)] (x : ℍ) (g : sides Γ x) :
    let P := coordinates (sideStart Γ h x g)-coordinates x
    let Q := coordinates (sideEnd Γ h x g)-coordinates x
    P.1*Q.2-P.2*Q.1≠0 := by
  let P := coordinates (sideStart Γ h x g)-coordinates x
  let Q := coordinates (sideEnd Γ h x g)-coordinates x
  let n := ThinPartJunctionNormals.normal x (((g : Γ) : ℍ ≃ᵢ ℍ) x)
  let w := -cut x (((g : Γ) : ℍ ≃ᵢ ℍ) x) (coordinates x)
  change P.1*Q.2-P.2*Q.1≠0
  obtain ⟨hpq,hp,hq,hx⟩ := side_triangle_cut_data Γ h x g
  have hw : w≠0 := ne_of_gt (neg_pos.mpr hx)
  have hP : n.1*P.1+n.2*P.2=w := by
    have hh := ThinPartJunctionNormals.cut_difference x (((g : Γ) : ℍ ≃ᵢ ℍ) x)
      (coordinates x) (coordinates (sideStart Γ h x g))
    rw [hp] at hh
    simpa only [ThinPartJunctionNormals.dot,zero_sub] using hh.symm
  have hQ : n.1*Q.1+n.2*Q.2=w := by
    have hh := ThinPartJunctionNormals.cut_difference x (((g : Γ) : ℍ ≃ᵢ ℍ) x)
      (coordinates x) (coordinates (sideEnd Γ h x g))
    rw [hq] at hh
    simpa only [ThinPartJunctionNormals.dot,zero_sub] using hh.symm
  intro hd
  have h1 : w*(P.1-Q.1)=0 := by
    linear_combination Q.1*hP-P.1*hQ+n.2*hd
  have h2 : w*(P.2-Q.2)=0 := by
    linear_combination Q.2*hP-P.2*hQ-n.1*hd
  have h1' := sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left hw)
  have h2' := sub_eq_zero.mp ((mul_eq_zero.mp h2).resolve_left hw)
  apply hpq
  apply coordinates_injective
  have he : P=Q := Prod.ext h1' h2'
  have hh := congrArg (fun v : Plane => v+coordinates x) he
  simpa only [P,Q,sub_add_cancel] using hh

end Bolza.ThinPartFanTriangles
