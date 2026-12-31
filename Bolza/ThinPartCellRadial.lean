/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThinPartJunctionIncidence
public import Mathlib.Analysis.Convex.GaugeRescale

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Bolza.ThinPartCellRadial
open Topology Set Metric Filter Bornology
open scoped UpperHalfPlane Pointwise
open ThinPartFermi (Plane)
open ThinPartNativeHalfspaces ThinPartCellSides ThinPartJunctionIncidence
open ThinPartEmbeddedCollar ThinPartAmbientCharts ThinPartBisectorIntersections
open ThinPartBisectorMeasure

/-- The literal coordinate map is a homeomorphism onto its full open parabola domain. -/
def coordinateHomeomorph : ℍ ≃ₜ {p : Plane | p.1^2<p.2} where
  toFun z := ⟨coordinates z,coordinates_domain z⟩
  invFun p := fromCoordinates p p.property
  left_inv z := from_coordinates z
  right_inv p := Subtype.ext (coordinates_from p p.property)
  continuous_toFun := coordinates_continuous.subtype_mk _
  continuous_invFun := by
    have hc : Continuous (fun p : {p : Plane | p.1^2<p.2} => (p : Plane)) := continuous_subtypeVal
    have hh := Complex.equivRealProdCLM.symm.continuous.comp
      (hc.fst.prodMk (Real.continuous_sqrt.comp (hc.snd.sub (hc.fst.pow 2))))
    exact UpperHalfPlane.isEmbedding_coe.continuous_iff.mpr hh

theorem coordinates_openMap : IsOpenMap coordinates := by
  have ho : IsOpen {p : Plane | p.1^2<p.2} := isOpen_lt (continuous_fst.pow 2) continuous_snd
  exact ho.isOpenMap_subtypeVal.comp coordinateHomeomorph.isOpenMap

/-- The actual closed cell image; neither metric nor area is changed by this notation. -/
def coordinateCell (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (x : ℍ) : Set Plane :=
  coordinates '' ThinPartNativeDirichlet.cell Γ x

theorem coordinates_mem_cell (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (x z : ℍ) :
    coordinates z∈coordinateCell Γ x ↔ z∈ThinPartNativeDirichlet.cell Γ x := by
  constructor
  · rintro ⟨w,hw,he⟩
    exact (coordinates_injective he) ▸ hw
  · intro hz
    exact ⟨z,hz,rfl⟩

/-- Interior membership uses the original topology through the actual open coordinate map. -/
theorem coordinates_mem_interior (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (x z : ℍ) :
    coordinates z∈interior (coordinateCell Γ x) ↔ z∈interior (ThinPartNativeDirichlet.cell Γ x) := by
  constructor
  · intro hz
    have ho : IsOpen (coordinates ⁻¹' interior (coordinateCell Γ x)) :=
      isOpen_interior.preimage coordinates_continuous
    have hs : coordinates ⁻¹' interior (coordinateCell Γ x) ⊆ ThinPartNativeDirichlet.cell Γ x := by
      intro w hw
      exact (coordinates_mem_cell Γ x w).mp (interior_subset hw)
    exact interior_maximal hs ho hz
  · intro hz
    have ho : IsOpen (coordinates '' interior (ThinPartNativeDirichlet.cell Γ x)) :=
      coordinates_openMap _ isOpen_interior
    have hs : coordinates '' interior (ThinPartNativeDirichlet.cell Γ x) ⊆ coordinateCell Γ x :=
      Set.image_mono interior_subset
    exact interior_maximal hs ho ⟨z,hz,rfl⟩

theorem coordinateCell_compact (Γ : Subgroup (ℍ ≃ᵢ ℍ)) [CompactSpace (Ambient Γ)] (x : ℍ) :
    IsCompact (coordinateCell Γ x) :=
  (ThinPartNativeDirichlet.cell_compact Γ x).image coordinates_continuous

/-- Compactness prevents any extra coordinate frontier point at the parabola boundary. -/
theorem coordinates_mem_frontier (Γ : Subgroup (ℍ ≃ᵢ ℍ)) [CompactSpace (Ambient Γ)] (x z : ℍ) :
    coordinates z∈frontier (coordinateCell Γ x) ↔ z∈frontier (ThinPartNativeDirichlet.cell Γ x) := by
  change coordinates z∈closure (coordinateCell Γ x) \ interior (coordinateCell Γ x) ↔
    z∈closure (ThinPartNativeDirichlet.cell Γ x) \ interior (ThinPartNativeDirichlet.cell Γ x)
  rw [(coordinateCell_compact Γ x).isClosed.closure_eq,(ThinPartNativeDirichlet.cell_closed Γ x).closure_eq]
  simp only [mem_diff,coordinates_mem_cell,coordinates_mem_interior]

theorem coordinates_frontier_image (Γ : Subgroup (ℍ ≃ᵢ ℍ)) [CompactSpace (Ambient Γ)] (x : ℍ) :
    coordinates '' frontier (ThinPartNativeDirichlet.cell Γ x)=frontier (coordinateCell Γ x) := by
  ext P
  constructor
  · rintro ⟨z,hz,rfl⟩
    exact (coordinates_mem_frontier Γ x z).mpr hz
  · intro hP
    have hPK : P∈coordinateCell Γ x := by
      have hh := frontier_subset_closure hP
      rwa [(coordinateCell_compact Γ x).isClosed.closure_eq] at hh
    obtain ⟨z,hz,rfl⟩ := hPK
    exact ⟨z,(coordinates_mem_frontier Γ x z).mp hP,rfl⟩

theorem center_interior (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ) (x : ℍ) :
    coordinates x∈interior (coordinateCell Γ x) := by
  obtain ⟨r,hr,hball⟩ := ThinPartNativeDirichlet.contains_ball Γ h x
  exact (coordinates_mem_interior Γ x x).mpr
    (interior_maximal hball isOpen_ball (mem_ball_self hr))

/-- The actual cell image translated by its center, for the existing Minkowski gauge API. -/
def centeredCell (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (x : ℍ) : Set Plane :=
  (-coordinates x) +ᵥ coordinateCell Γ x

theorem centered_mem (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (x : ℍ) (v : Plane) :
    v∈centeredCell Γ x ↔ coordinates x+v∈coordinateCell Γ x := by
  simp only [centeredCell,mem_vadd_set_iff_neg_vadd_mem,neg_neg,vadd_eq_add]

theorem centered_compact (Γ : Subgroup (ℍ ≃ᵢ ℍ)) [CompactSpace (Ambient Γ)] (x : ℍ) :
    IsCompact (centeredCell Γ x) := by
  change IsCompact ((fun v : Plane => -coordinates x+v) '' coordinateCell Γ x)
  exact (coordinateCell_compact Γ x).image (continuous_const.add continuous_id)

theorem centered_convex (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (x : ℍ) : Convex ℝ (centeredCell Γ x) :=
  (cell_image_convex Γ x).vadd (-coordinates x)

theorem centered_nhds (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ) (x : ℍ) :
    centeredCell Γ x∈𝓝 (0 : Plane) := by
  apply mem_interior_iff_mem_nhds.mp
  rw [centeredCell,interior_vadd,mem_vadd_set_iff_neg_vadd_mem]
  simpa only [neg_neg,vadd_eq_add,add_zero] using center_interior Γ h x

theorem centered_vonNBounded (Γ : Subgroup (ℍ ≃ᵢ ℍ)) [CompactSpace (Ambient Γ)] (x : ℍ) :
    IsVonNBounded ℝ (centeredCell Γ x) :=
  NormedSpace.isVonNBounded_of_isBounded ℝ (centered_compact Γ x).isBounded

/-- Every nonzero direction has strictly positive actual cell gauge. -/
theorem cell_gauge_pos (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ)
    [CompactSpace (Ambient Γ)] (x : ℍ) (v : Plane) (hv : v≠0) :
    0<gauge (centeredCell Γ x) v :=
  (gauge_pos (absorbent_nhds_zero (centered_nhds Γ h x)) (centered_vonNBounded Γ x)).mpr hv

/-- The literal gauge normalization on each actual coordinate ray. -/
def boundaryVector (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (x : ℍ) (v : Plane) : Plane :=
  (gauge (centeredCell Γ x) v)⁻¹ • v

theorem boundaryVector_frontier (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ)
    [CompactSpace (Ambient Γ)] (x : ℍ) (v : Plane) (hv : v≠0) :
    boundaryVector Γ x v∈frontier (centeredCell Γ x) := by
  apply (gauge_eq_one_iff_mem_frontier (centered_convex Γ x) (centered_nhds Γ h x)).mp
  have hg := cell_gauge_pos Γ h x v hv
  rw [boundaryVector,gauge_smul_of_nonneg (inv_nonneg.mpr hg.le)]
  exact inv_mul_cancel₀ (ne_of_gt hg)

theorem centered_frontier (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (x : ℍ) (v : Plane) :
    v∈frontier (centeredCell Γ x) ↔ coordinates x+v∈frontier (coordinateCell Γ x) := by
  have he : frontier (centeredCell Γ x)=(-coordinates x) +ᵥ frontier (coordinateCell Γ x) := by
    change frontier ((Homeomorph.addLeft (-coordinates x)) '' coordinateCell Γ x)=
      (Homeomorph.addLeft (-coordinates x)) '' frontier (coordinateCell Γ x)
    exact ((Homeomorph.addLeft (-coordinates x)).image_frontier _).symm
  rw [he,mem_vadd_set_iff_neg_vadd_mem]
  simp only [neg_neg,vadd_eq_add]

theorem boundary_coordinate_mem (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ)
    [CompactSpace (Ambient Γ)] (x : ℍ) (v : Plane) (hv : v≠0) :
    coordinates x+boundaryVector Γ x v∈coordinateCell Γ x := by
  have hh := frontier_subset_closure ((centered_frontier Γ x _).mp (boundaryVector_frontier Γ h x v hv))
  rwa [(coordinateCell_compact Γ x).isClosed.closure_eq] at hh

/-- The actual upstairs point on a ray, using the literal inverse coordinates on their proved domain. -/
def boundaryPoint (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ)
    [CompactSpace (Ambient Γ)] (x : ℍ) (v : Plane) (hv : v≠0) : ℍ :=
  fromCoordinates (coordinates x+boundaryVector Γ x v) (by
    obtain ⟨z,hz,he⟩ := boundary_coordinate_mem Γ h x v hv
    rw [← he]
    exact coordinates_domain z)

theorem coordinates_boundaryPoint (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ)
    [CompactSpace (Ambient Γ)] (x : ℍ) (v : Plane) (hv : v≠0) :
    coordinates (boundaryPoint Γ h x v hv)=coordinates x+boundaryVector Γ x v :=
  coordinates_from _ _

theorem boundaryPoint_frontier (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ)
    [CompactSpace (Ambient Γ)] (x : ℍ) (v : Plane) (hv : v≠0) :
    boundaryPoint Γ h x v hv∈frontier (ThinPartNativeDirichlet.cell Γ x) := by
  apply (coordinates_mem_frontier Γ x _).mp
  rw [coordinates_boundaryPoint]
  exact (centered_frontier Γ x _).mp (boundaryVector_frontier Γ h x v hv)

/-- The actual boundary is identified with the unit sphere by the existing gauge-rescale theorem. -/
theorem cell_ball_homeomorph (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ)
    [CompactSpace (Ambient Γ)] (x : ℍ) :
    ∃ e : Plane ≃ₜ Plane, e '' coordinateCell Γ x=closedBall 0 1 ∧
      e '' interior (coordinateCell Γ x)=ball 0 1 ∧
      e '' (coordinates '' frontier (ThinPartNativeDirichlet.cell Γ x))=sphere 0 1 := by
  obtain ⟨e,hi,hc,hf⟩ := exists_homeomorph_image_interior_closure_frontier_eq_unitBall
    (cell_image_convex Γ x) ⟨coordinates x,center_interior Γ h x⟩ (coordinateCell_compact Γ x).isBounded
  change e '' closure (coordinateCell Γ x)=closedBall 0 1 at hc
  change e '' interior (coordinateCell Γ x)=ball 0 1 at hi
  change e '' frontier (coordinateCell Γ x)=sphere 0 1 at hf
  rw [(coordinateCell_compact Γ x).isClosed.closure_eq] at hc
  refine ⟨e,hc,hi,?_⟩
  rw [coordinates_frontier_image]
  exact hf

/-- The actual boundary has gauge one after translation by the actual cell center. -/
theorem boundary_gauge_one (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ)
    [CompactSpace (Ambient Γ)] (x z : ℍ) (hz : z∈frontier (ThinPartNativeDirichlet.cell Γ x)) :
    gauge (centeredCell Γ x) (coordinates z-coordinates x)=1 := by
  apply (gauge_eq_one_iff_mem_frontier (centered_convex Γ x) (centered_nhds Γ h x)).mpr
  apply (centered_frontier Γ x _).mpr
  have he : coordinates x+(coordinates z-coordinates x)=coordinates z := by abel
  rw [he]
  exact (coordinates_mem_frontier Γ x z).mpr hz

/-- Every noncentral actual cell point lies between its center and an actual radial boundary point. -/
theorem radial_decomposition (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ)
    [CompactSpace (Ambient Γ)] (x q : ℍ) (hq : q∈ThinPartNativeDirichlet.cell Γ x) (hqx : q≠x) :
    ∃ (z : ℍ) (t : ℝ), z∈frontier (ThinPartNativeDirichlet.cell Γ x) ∧ 0<t ∧ t≤1 ∧
      coordinates q=(1-t) • coordinates x+t • coordinates z := by
  let v := coordinates q-coordinates x
  have hv : v≠0 := by
    intro he
    exact hqx (coordinates_injective (sub_eq_zero.mp he))
  let t := gauge (centeredCell Γ x) v
  have ht : 0<t := cell_gauge_pos Γ h x v hv
  have hvc : v∈centeredCell Γ x := by
    apply (centered_mem Γ x v).mpr
    have he : coordinates x+v=coordinates q := by dsimp [v]; abel
    rw [he]
    exact (coordinates_mem_cell Γ x q).mpr hq
  have ht' : t≤1 := (gauge_le_one_iff_mem_closure (centered_convex Γ x) (centered_nhds Γ h x)).mpr
    (subset_closure hvc)
  refine ⟨boundaryPoint Γ h x v hv,t,boundaryPoint_frontier Γ h x v hv,ht,ht',?_⟩
  rw [coordinates_boundaryPoint,boundaryVector]
  change coordinates q=(1-t) • coordinates x+t • (coordinates x+t⁻¹ • (coordinates q-coordinates x))
  rw [sub_smul,one_smul,smul_add,smul_smul,mul_inv_cancel₀ (ne_of_gt ht),one_smul]
  abel

/-- A positive ray has exactly the boundary point constructed from its literal gauge. -/
theorem boundary_ray_unique (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ)
    [CompactSpace (Ambient Γ)] (x : ℍ) (v : Plane) (hv : v≠0) (z : ℍ)
    (hz : z∈frontier (ThinPartNativeDirichlet.cell Γ x)) (t : ℝ) (ht : 0<t)
    (he : coordinates z=coordinates x+t • v) : z=boundaryPoint Γ h x v hv := by
  have hg := cell_gauge_pos Γ h x v hv
  have hdiff : coordinates z-coordinates x=t • v := by rw [he]; abel
  have hh := boundary_gauge_one Γ h x z hz
  rw [hdiff,gauge_smul_of_nonneg ht.le] at hh
  have hteq : t=1/gauge (centeredCell Γ x) v := (eq_div_iff (ne_of_gt hg)).mpr hh
  apply coordinates_injective
  rw [he,coordinates_boundaryPoint,boundaryVector,hteq,one_div]

/-- Two positive center-boundary representations of an actual point have identical endpoint and weight. -/
theorem boundary_representation_unique (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ)
    [CompactSpace (Ambient Γ)] (x q z w : ℍ)
    (hz : z∈frontier (ThinPartNativeDirichlet.cell Γ x))
    (hw : w∈frontier (ThinPartNativeDirichlet.cell Γ x)) (s t : ℝ) (hs : 0<s) (ht : 0<t)
    (he : coordinates q=(1-s) • coordinates x+s • coordinates z)
    (he' : coordinates q=(1-t) • coordinates x+t • coordinates w) : z=w ∧ s=t := by
  have hds : coordinates q-coordinates x=s • (coordinates z-coordinates x) := by
    rw [he,sub_smul,one_smul,smul_sub]; abel
  have hdt : coordinates q-coordinates x=t • (coordinates w-coordinates x) := by
    rw [he',sub_smul,one_smul,smul_sub]; abel
  have hgs : gauge (centeredCell Γ x) (coordinates q-coordinates x)=s := by
    rw [hds,gauge_smul_of_nonneg hs.le,boundary_gauge_one Γ h x z hz,smul_eq_mul,mul_one]
  have hgt : gauge (centeredCell Γ x) (coordinates q-coordinates x)=t := by
    rw [hdt,gauge_smul_of_nonneg ht.le,boundary_gauge_one Γ h x w hw,smul_eq_mul,mul_one]
  have hst := hgs.symm.trans hgt
  rcases hst with rfl
  have hh := congrArg (fun v : Plane => s⁻¹ • v) (hds.symm.trans hdt)
  simp only [smul_smul,inv_mul_cancel₀ (ne_of_gt hs),one_smul] at hh
  have hc := congrArg (fun v : Plane => v+coordinates x) hh
  simp only [sub_add_cancel] at hc
  exact ⟨coordinates_injective hc,rfl⟩

/-- Actual radial fan piece over one literal closed side overlap. -/
def fanPiece (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (x : ℍ) (g : Γ) : Set ℍ :=
  {q | ∃ z∈cellOverlap Γ x g, ∃ t : ℝ, 0≤t ∧ t≤1 ∧
    coordinates q=(1-t) • coordinates x+t • coordinates z}

/-- Actual positive radial fan portion with a nonjunction boundary endpoint. -/
def regularFanPiece (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (x : ℍ) (g : Γ) : Set ℍ :=
  {q | ∃ z∈openSide Γ x g, ∃ t : ℝ, 0<t ∧ t≤1 ∧
    coordinates q=(1-t) • coordinates x+t • coordinates z}

theorem fanPiece_subset_cell (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (x : ℍ) (g : Γ) :
    fanPiece Γ x g ⊆ ThinPartNativeDirichlet.cell Γ x := by
  rintro q ⟨z,hz,t,ht,ht',he⟩
  have hzD := hz.1
  have hq := cell_interpolation Γ x x z (ThinPartNativeDirichlet.center_mem Γ x) hzD t ht ht'
  have heq : q=interpolate x z t ht ht' := by
    apply coordinates_injective
    rw [coordinates_interpolate]
    exact he
  exact heq ▸ hq

/-- Compact actual native quotients have at least one genuine side, from a nonzero coordinate ray. -/
theorem sides_nonempty (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ)
    [CompactSpace (Ambient Γ)] (x : ℍ) : (sides Γ x).Nonempty := by
  have hv : ((1:ℝ),(0:ℝ))≠(0 : Plane) := by intro he; have := congrArg Prod.fst he; norm_num at this
  have hb := boundaryPoint_frontier Γ h x (1,0) hv
  rw [frontier_eq_sides Γ h x] at hb
  obtain ⟨g,hg⟩ := mem_iUnion.mp hb
  obtain ⟨hgs,_⟩ := mem_iUnion.mp hg
  exact ⟨g,hgs⟩

/-- The entire actual cell is the finite radial fan over its genuine closed sides. -/
theorem cell_eq_fan (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ)
    [CompactSpace (Ambient Γ)] (x : ℍ) :
    ThinPartNativeDirichlet.cell Γ x=⋃ g∈sides Γ x, fanPiece Γ x g := by
  ext q
  constructor
  · intro hq
    by_cases hqx : q=x
    · subst q
      obtain ⟨g,hg⟩ := sides_nonempty Γ h x
      have hgcopy := hg
      obtain ⟨_,z,w,hz,_,_⟩ := hgcopy
      exact mem_iUnion.mpr ⟨g,mem_iUnion.mpr ⟨hg,z,hz,0,le_rfl,by norm_num,by simp⟩⟩
    · obtain ⟨z,t,hz,ht,ht',he⟩ := radial_decomposition Γ h x q hq hqx
      rw [frontier_eq_sides Γ h x] at hz
      obtain ⟨g,hg⟩ := mem_iUnion.mp hz
      obtain ⟨hgs,hz⟩ := mem_iUnion.mp hg
      exact mem_iUnion.mpr ⟨g,mem_iUnion.mpr ⟨hgs,z,hz,t,ht.le,ht',he⟩⟩
  · intro hq
    obtain ⟨g,hg⟩ := mem_iUnion.mp hq
    obtain ⟨_,hq⟩ := mem_iUnion.mp hg
    exact fanPiece_subset_cell Γ x g hq

/-- Distinct genuine fan pieces meet away from the center only along rays to shared junctions. -/
theorem fan_intersection_junction (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ)
    [CompactSpace (Ambient Γ)] (x q : ℍ) (g k : Γ) (hg : g∈sides Γ x) (hk : k∈sides Γ x)
    (hgk : g≠k) (hqx : q≠x) (hqg : q∈fanPiece Γ x g) (hqk : q∈fanPiece Γ x k) :
    ∃ z∈junctions Γ x, z∈cellOverlap Γ x g ∩ cellOverlap Γ x k ∧ ∃ t : ℝ, 0<t ∧ t≤1 ∧
      coordinates q=(1-t) • coordinates x+t • coordinates z := by
  obtain ⟨z,hz,s,hs,hs',he⟩ := hqg
  obtain ⟨w,hw,t,ht,ht',he'⟩ := hqk
  have hspos : 0<s := lt_of_le_of_ne hs (by intro hh; rw [← hh] at he; simp only [sub_zero,one_smul,zero_smul,add_zero] at he; exact hqx (coordinates_injective he))
  have htpos : 0<t := lt_of_le_of_ne ht (by intro hh; rw [← hh] at he'; simp only [sub_zero,one_smul,zero_smul,add_zero] at he'; exact hqx (coordinates_injective he'))
  have hzw := (boundary_representation_unique Γ h x q z w
    (overlap_subset_frontier Γ h x g hg.1 hz) (overlap_subset_frontier Γ h x k hk.1 hw)
    s t hspos htpos he he').1
  subst w
  have hz' := hz
  have hw' := hw
  rw [cellOverlap_eq] at hz' hw'
  exact ⟨z,⟨hz'.1,g,k,hg.1,hk.1,hgk,hz'.2,hw'.2⟩,⟨hz,hw⟩,s,hspos,hs',he⟩

/-- The regular radial portions over distinct genuine sides are disjoint. -/
theorem regularFan_disjoint (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ)
    [CompactSpace (Ambient Γ)] (x : ℍ) (g k : Γ) (hg : g∈sides Γ x) (hk : k∈sides Γ x)
    (hgk : g≠k) : Disjoint (regularFanPiece Γ x g) (regularFanPiece Γ x k) := by
  apply Set.disjoint_left.mpr
  rintro q ⟨z,hz,s,hs,hs',he⟩ ⟨w,hw,t,ht,ht',he'⟩
  have hzw := (boundary_representation_unique Γ h x q z w
    (overlap_subset_frontier Γ h x g hg.1 hz.1) (overlap_subset_frontier Γ h x k hk.1 hw.1)
    s t hs ht he he').1
  subst w
  exact Set.disjoint_left.mp (openSides_disjoint Γ x g k hg hk hgk) hz hw

end Bolza.ThinPartCellRadial
