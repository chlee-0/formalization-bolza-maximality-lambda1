/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThinPartCellExtreme

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Bolza.ThinPartSideInterior
open Topology Set Metric
open scoped UpperHalfPlane ContDiff Manifold
open ThinPartFermi (Plane)
open ThinPartFermiPaths ThinPartHyperbolicDistance ThinPartBisectorGeodesics
open ThinPartGeodesicConvexity ThinPartNativeHalfspaces ThinPartCellSegments
open ThinPartEmbeddedCollar ThinPartAmbientCharts ThinPartBisectorIntersections
local notation "R" => 𝓘(ℝ, ℝ)
local notation "C" => 𝓘(ℝ, ℂ)

/-- Squared actual vertical heights strictly preserve parameter order. -/
theorem exp_square_strictMono : StrictMono (fun t : ℝ => (Real.exp t)^2) := by
  apply exp_square_monotone.strictMono_of_injective
  intro s t he
  have hs := Real.exp_pos s
  have ht := Real.exp_pos t
  apply Real.exp_injective
  nlinarith

/-- The actual radial line isometry rules out equal tanh coordinates at distinct parameters. -/
theorem tanh_strictMono : StrictMono Real.tanh := by
  apply tanh_monotone.strictMono_of_injective
  intro s t he
  apply (radialLine_laws 0 0).1.injective
  apply coordinates_injective
  simp only [coordinates_radialLine,he]

/-- An intermediate scalar on an affine line gives genuine positive barycentric weights. -/
theorem affine_open_segment (A B : Plane) (s r t : ℝ) (hs : s<r) (ht : r<t) :
    A+r • B∈openSegment ℝ (A+s • B) (A+t • B) := by
  have hd : 0<t-s := by linarith
  let q := (r-s)/(t-s)
  have hq : 0<q := div_pos (sub_pos.mpr hs) hd
  have hq' : q<1 := (div_lt_one hd).mpr (by linarith)
  refine ⟨1-q,q,sub_pos.mpr hq',hq,by ring,?_⟩
  apply Prod.ext <;> dsimp [q] <;> field_simp <;> ring

/-- Interior parameters on the actual vertical line lie in the open coordinate segment. -/
theorem vertical_open_segment (a s r t : ℝ) (hs : s<r) (ht : r<t) :
    coordinates (verticalLine a r)∈openSegment ℝ
      (coordinates (verticalLine a s)) (coordinates (verticalLine a t)) := by
  have he (u : ℝ) : coordinates (verticalLine a u) =
      (a,a^2)+(Real.exp u)^2 • (0,1) := by
    rw [coordinates_verticalLine]
    apply Prod.ext <;> simp
  simp only [he]
  exact affine_open_segment _ _ _ _ _ (exp_square_strictMono hs) (exp_square_strictMono ht)

/-- Interior parameters on the actual radial line lie in the open coordinate segment. -/
theorem radial_open_segment (a theta s r t : ℝ) (hs : s<r) (ht : r<t) :
    coordinates (radialLine a theta r)∈openSegment ℝ
      (coordinates (radialLine a theta s)) (coordinates (radialLine a theta t)) := by
  have he (u : ℝ) : coordinates (radialLine a theta u) =
      (a,a^2+(Real.exp theta)^2)+Real.tanh u • (Real.exp theta,2*a*Real.exp theta) := by
    rw [coordinates_radialLine]
    apply Prod.ext <;> dsimp <;> ring
  simp only [he]
  exact affine_open_segment _ _ _ _ _ (tanh_strictMono hs) (tanh_strictMono ht)

/-- The constructed bisector model retains strict coordinate order as well as minimizing length. -/
theorem bisector_ordered_model (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (x y : ℍ) (hxy : y≠x) :
    ∃ G : ℝ → ℍ, Isometry G ∧ ContMDiff R C ω G ∧
      range G={z | dist z x=dist z y} ∧ Convex ℝ (parameters Γ x G) ∧
      (∀ s t : ℝ, conformalPathLength (fun u => G ((1-u)*s+u*t))=edist (G s) (G t)) ∧
      ∀ s r t : ℝ, s<r → r<t →
        coordinates (G r)∈openSegment ℝ (coordinates (G s)) (coordinates (G t)) := by
  rcases bisector_line_model x y hxy with ⟨a,ha⟩ | ⟨a,theta,ha⟩
  · exact ⟨verticalLine a,(verticalLine_laws a).1,(verticalLine_laws a).2.1,ha,
      vertical_cell_parameters_convex Γ x a,(verticalLine_laws a).2.2,vertical_open_segment a⟩
  · exact ⟨radialLine a theta,(radialLine_laws a theta).1,(radialLine_laws a theta).2.1,ha,
      radial_cell_parameters_convex Γ x a theta,(radialLine_laws a theta).2.2,
      radial_open_segment a theta⟩

/-- Junction extremality excludes every strict interior parameter of the constructed model. -/
theorem model_interior_not_junction (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ)
    (x : ℍ) (G : ℝ → ℍ) (hG : Isometry G)
    (horder : ∀ s r t : ℝ, s<r → r<t →
      coordinates (G r)∈openSegment ℝ (coordinates (G s)) (coordinates (G t)))
    (a b : ℝ) (he : parameters Γ x G=Icc a b) (r : ℝ) (ha : a<r) (hb : r<b) :
    G r∉junctions Γ x := by
  have hab : a≤b := (ha.trans hb).le
  have hmem (u : ℝ) (hu : u∈Icc a b) : G u∈ThinPartNativeDirichlet.cell Γ x := by
    change u∈parameters Γ x G
    rwa [he]
  intro hj
  exact ThinPartCellExtreme.junction_no_open_segment Γ h x (G r) (G a) (G b) hj
    (hmem a ⟨le_rfl,hab⟩) (hmem b ⟨hab,le_rfl⟩)
    (fun hh => (ne_of_lt (ha.trans hb)) (hG.injective hh)) (horder a r b ha hb)

/-- Every nonempty actual overlap has precisely its two interval endpoints as junctions.
The endpoints may coincide; analytic isometry and the literal minimizing lengths are retained. -/
theorem overlap_ordered_interval (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ)
    [CompactSpace (Ambient Γ)] (x : ℍ) (g : Γ) (hg : g≠1)
    (hne : (ThinPartBisectorMeasure.cellOverlap Γ x g).Nonempty) :
    ∃ (G : ℝ → ℍ) (a b : ℝ), Isometry G ∧ ContMDiff R C ω G ∧
      range G={p | dist p x=dist p ((g : ℍ ≃ᵢ ℍ) x)} ∧ a≤b ∧
      parameters Γ x G=Icc a b ∧ ThinPartBisectorMeasure.cellOverlap Γ x g=G '' Icc a b ∧
      (∀ s t : ℝ, conformalPathLength (fun u => G ((1-u)*s+u*t))=edist (G s) (G t)) ∧
      (∀ r∈Icc a b, G r∈junctions Γ x ↔ r=a ∨ r=b) ∧
      junctions Γ x ∩ ThinPartBisectorMeasure.cellOverlap Γ x g={G a,G b} ∧
      (∀ s r t : ℝ, s<r → r<t →
        coordinates (G r)∈openSegment ℝ (coordinates (G s)) (coordinates (G t))) := by
  obtain ⟨G,hG,hGa,hr,hc,hlen,ho⟩ := bisector_ordered_model Γ x ((g : ℍ ≃ᵢ ℍ) x)
    (orbit_anchor_ne Γ h x g hg)
  have him : G '' parameters Γ x G=ThinPartBisectorMeasure.cellOverlap Γ x g := by
    rw [parameters_image,hr,ThinPartBisectorMeasure.cellOverlap_eq]
  have hn : (parameters Γ x G).Nonempty := by
    obtain ⟨z,hz⟩ := hne
    obtain ⟨t,ht,_⟩ := (show z∈G '' parameters Γ x G from him.symm ▸ hz)
    exact ⟨t,ht⟩
  obtain ⟨a,b,hab,he⟩ := compact_convex_interval _ (parameters_compact Γ x G hG) hc hn
  have hends := segment_endpoints_junctions Γ h x g hg G hG hr a b hab he
  have hj (r : ℝ) (hr : r∈Icc a b) : G r∈junctions Γ x ↔ r=a ∨ r=b := by
    constructor
    · intro hh
      by_contra hn
      push Not at hn
      exact model_interior_not_junction Γ h x G hG ho a b he r
        (lt_of_le_of_ne hr.1 (Ne.symm hn.1)) (lt_of_le_of_ne hr.2 hn.2) hh
    · rintro (rfl | rfl)
      · exact hends.1
      · exact hends.2
  have him' : ThinPartBisectorMeasure.cellOverlap Γ x g=G '' Icc a b := by
    rw [← he]
    exact him.symm
  refine ⟨G,a,b,hG,hGa,hr,hab,he,him',hlen,hj,?_,ho⟩
  ext p
  constructor
  · rintro ⟨hpJ,hp⟩
    obtain ⟨r,hr,rfl⟩ := him' ▸ hp
    rcases (hj r hr).mp hpJ with rfl | rfl <;> simp
  · intro hp
    rcases (show p=G a ∨ p=G b by simpa only [mem_insert_iff,mem_singleton_iff] using hp) with rfl | rfl
    · exact ⟨hends.1,him'.symm ▸ mem_image_of_mem G ⟨le_rfl,hab⟩⟩
    · exact ⟨hends.2,him'.symm ▸ mem_image_of_mem G ⟨hab,le_rfl⟩⟩

/-- Every nonempty actual overlap has precisely its two interval endpoints as junctions.
The endpoints may coincide; analytic isometry and the literal minimizing lengths are retained. -/
theorem overlap_endpoint_incidence (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ)
    [CompactSpace (Ambient Γ)] (x : ℍ) (g : Γ) (hg : g≠1)
    (hne : (ThinPartBisectorMeasure.cellOverlap Γ x g).Nonempty) :
    ∃ (G : ℝ → ℍ) (a b : ℝ), Isometry G ∧ ContMDiff R C ω G ∧
      range G={p | dist p x=dist p ((g : ℍ ≃ᵢ ℍ) x)} ∧ a≤b ∧
      parameters Γ x G=Icc a b ∧ ThinPartBisectorMeasure.cellOverlap Γ x g=G '' Icc a b ∧
      (∀ s t : ℝ, conformalPathLength (fun u => G ((1-u)*s+u*t))=edist (G s) (G t)) ∧
      (∀ r∈Icc a b, G r∈junctions Γ x ↔ r=a ∨ r=b) ∧
      junctions Γ x ∩ ThinPartBisectorMeasure.cellOverlap Γ x g={G a,G b} := by
  obtain ⟨G,a,b,hG,hGa,hr,hab,he,him,hlen,hj,hJ,_⟩ :=
    overlap_ordered_interval Γ h x g hg hne
  exact ⟨G,a,b,hG,hGa,hr,hab,he,him,hlen,hj,hJ⟩

/-- Away from junctions, every other nonidentity orbit inequality is strict. -/
theorem overlap_nonjunction_strict (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (x p : ℍ) (g : Γ) (hg : g≠1)
    (hp : p∈ThinPartBisectorMeasure.cellOverlap Γ x g) (hn : p∉junctions Γ x)
    (k : Γ) (hk : k≠1) (hkg : k≠g) : dist p x<dist p ((k : ℍ ≃ᵢ ℍ) x) := by
  have hpD := hp
  rw [ThinPartBisectorMeasure.cellOverlap_eq] at hpD
  apply lt_of_le_of_ne (hpD.1 k)
  intro he
  exact hn ((junction_iff_other_active Γ x p g hg hp).mpr ⟨k,hk,hkg,he⟩)

/-- Distinct actual overlaps have disjoint parts after removing the junction set. -/
theorem overlap_interiors_disjoint (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (x : ℍ) (g k : Γ)
    (hg : g≠1) (hk : k≠1) (hgk : g≠k) :
    Disjoint (ThinPartBisectorMeasure.cellOverlap Γ x g \ junctions Γ x)
      (ThinPartBisectorMeasure.cellOverlap Γ x k \ junctions Γ x) := by
  apply Set.disjoint_left.mpr
  rintro p ⟨hpg,hpn⟩ ⟨hpk,_⟩
  have hs := overlap_nonjunction_strict Γ x p g hg hpg hpn k hk (Ne.symm hgk)
  rw [ThinPartBisectorMeasure.cellOverlap_eq] at hpk
  exact (ne_of_lt hs) hpk.2

/-- The same actual inverse motion pairs the whole nonjunction portions of the overlaps. -/
theorem overlap_interior_paired (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (x : ℍ) (g : Γ) (hg : g≠1) :
    (g : ℍ ≃ᵢ ℍ).symm '' (ThinPartBisectorMeasure.cellOverlap Γ x g \ junctions Γ x)=
      ThinPartBisectorMeasure.cellOverlap Γ x g⁻¹ \ junctions Γ x := by
  have hgi : g⁻¹≠1 := by simpa only [ne_eq,inv_eq_one] using hg
  ext q
  constructor
  · rintro ⟨p,⟨hp,hn⟩,rfl⟩
    have hq : (g : ℍ ≃ᵢ ℍ).symm p∈ThinPartBisectorMeasure.cellOverlap Γ x g⁻¹ := by
      rw [← ThinPartBisectorMeasure.cellOverlap_paired]
      exact mem_image_of_mem _ hp
    refine ⟨hq,?_⟩
    intro hj
    have hh := junction_inverse Γ x ((g : ℍ ≃ᵢ ℍ).symm p) g⁻¹ hgi hj hq
    change (g : ℍ ≃ᵢ ℍ) ((g : ℍ ≃ᵢ ℍ).symm p)∈junctions Γ x at hh
    rw [(g : ℍ ≃ᵢ ℍ).apply_symm_apply] at hh
    exact hn hh
  · rintro ⟨hq,hn⟩
    obtain ⟨p,hp,rfl⟩ := (ThinPartBisectorMeasure.cellOverlap_paired Γ x g).symm ▸ hq
    refine ⟨p,⟨hp,?_⟩,rfl⟩
    intro hj
    exact hn (junction_inverse Γ x p g hg hj hp)

/-- Both explicit nonconstant line geometries instantiate strict interior betweenness. -/
theorem genuine_line_interiors :
    coordinates (verticalLine 0 (1/2))∈openSegment ℝ
      (coordinates (verticalLine 0 0)) (coordinates (verticalLine 0 1)) ∧
    coordinates (radialLine 0 0 (1/2))∈openSegment ℝ
      (coordinates (radialLine 0 0 0)) (coordinates (radialLine 0 0 1)) := by
  exact ⟨vertical_open_segment 0 0 (1/2) 1 (by norm_num) (by norm_num),
    radial_open_segment 0 0 0 (1/2) 1 (by norm_num) (by norm_num)⟩

end Bolza.ThinPartSideInterior
