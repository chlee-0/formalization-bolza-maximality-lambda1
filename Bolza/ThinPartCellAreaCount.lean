/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThinPartCellCW

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Bolza.ThinPartCellAreaCount
open Topology Set MeasureTheory
open scoped UpperHalfPlane
open ThinPartEmbeddedCollar ThinPartAmbientCharts ThinPartNativeDirichlet
open ThinPartCellSides ThinPartBisectorMeasure ThinPartBisectorIntersections ThinPartFanTriangles
open ThinPartJunctionCorners ThinPartJunctionStars ThinPartStarTransport
open ThinPartTriangleDirections ThinPartTriangleAngles ThinPartCellGluing

/-- The two distinct actual endpoint junctions of each genuine side. -/
def endpoint (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ)
    [CompactSpace (Ambient Γ)] (x : ℍ) (g : sides Γ x) (b : Bool) : ℍ :=
  if b then sideEnd Γ h x g else sideStart Γ h x g

theorem endpoint_mem (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ)
    [CompactSpace (Ambient Γ)] (x : ℍ) (g : sides Γ x) (b : Bool) :
    endpoint Γ h x g b∈junctions Γ x ∩ cellOverlap Γ x g := by
  rw [(side_endpoints Γ h x g).2.1]
  cases b <;> simp [endpoint]

/-- Literal endpoint incidences, before any quotient-class regrouping. -/
def cornerIncidence (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ)
    [CompactSpace (Ambient Γ)] (x : ℍ) (c : sides Γ x × Bool) :
    Σ z : junctions Γ x,incidentSides Γ x z.val :=
  ⟨⟨endpoint Γ h x c.1 c.2,(endpoint_mem Γ h x c.1 c.2).1⟩,
    ⟨c.1,(endpoint_mem Γ h x c.1 c.2).2⟩⟩

/-- Every actual endpoint incidence occurs once, including both endpoint choices. -/
theorem cornerIncidence_bijective (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ)
    [CompactSpace (Ambient Γ)] (x : ℍ) : Function.Bijective (cornerIncidence Γ h x) := by
  constructor
  · rintro ⟨g,b⟩ ⟨k,c⟩ he
    have hgk : g=k := congrArg (fun a : Σ z : junctions Γ x,incidentSides Γ x z.val => a.2.val) he
    subst k
    have hp := congrArg (fun a : Σ z : junctions Γ x,incidentSides Γ x z.val => a.1.val) he
    have hn := (side_endpoints Γ h x g).1
    cases b <;> cases c <;> simp_all [cornerIncidence,endpoint]
  · rintro ⟨⟨z,hz⟩,⟨g,hg⟩⟩
    have he : z∈({sideStart Γ h x g,sideEnd Γ h x g} : Set ℍ) :=
      (side_endpoints Γ h x g).2.1 ▸ (show z∈junctions Γ x ∩ cellOverlap Γ x g from ⟨hz,hg⟩)
    rcases (show z=sideStart Γ h x g ∨ z=sideEnd Γ h x g by simpa using he) with rfl | rfl
    · exact ⟨(g,false),rfl⟩
    · exact ⟨(g,true),rfl⟩

/-- A value-preserving equivalence between side endpoint choices and all actual junction incidences. -/
def cornerIncidenceEquiv (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ)
    [CompactSpace (Ambient Γ)] (x : ℍ) :
    sides Γ x × Bool ≃ Σ z : junctions Γ x,incidentSides Γ x z.val :=
  Equiv.ofBijective (cornerIncidence Γ h x) (cornerIncidence_bijective Γ h x)

theorem endpoint_corner_sum (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ)
    [CompactSpace (Ambient Γ)] (x : ℍ) (g : sides Γ x) :
    (∑ b : Bool,corner (endpoint Γ h x g b) x (otherEndpoint Γ h x (endpoint Γ h x g b) g))=
      corner (sideStart Γ h x g) (sideEnd Γ h x g) x+
        corner (sideEnd Γ h x g) x (sideStart Γ h x g) := by
  have hn := (side_endpoints Γ h x g).1
  simp [Fintype.sum_bool,endpoint,otherEndpoint,hn,Ne.symm hn,corner_comm,add_comm]

/-- The actual fan base corners reindex over every genuine junction incidence. -/
theorem base_corners_incidence_sum (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ)
    [CompactSpace (Ambient Γ)] (x : ℍ) :
    (∑' g : sides Γ x,(corner (sideStart Γ h x g) (sideEnd Γ h x g) x+
      corner (sideEnd Γ h x g) x (sideStart Γ h x g)))=
      ∑' z : junctions Γ x,∑' a : incidentSides Γ x z.val,
        corner z.val x (otherEndpoint Γ h x z.val a.val) := by
  letI : Finite (sides Γ x) := (sides_finite Γ h x).to_subtype
  letI : Fintype (sides Γ x) := Fintype.ofFinite _
  letI : Fintype (junctions Γ x) := (junctions_finite Γ h x).fintype
  letI (z : ℍ) : Fintype (incidentSides Γ x z) := Fintype.ofFinite _
  have he := (cornerIncidenceEquiv Γ h x).tsum_eq
    (fun c : Σ z : junctions Γ x,incidentSides Γ x z.val =>
      corner c.1.val x (otherEndpoint Γ h x c.1.val c.2.val))
  simp only [tsum_fintype,Fintype.sum_prod_type,Fintype.sum_sigma] at he ⊢
  rw [← he]
  apply Finset.sum_congr rfl
  intro g hg
  exact (endpoint_corner_sum Γ h x g).symm

/-- The full actual original-junction fiber above each actual quotient vertex. -/
def junctionFiber (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (x : ℍ) (Q : quotientJunctions Γ x) : Set ℍ :=
  {z | z∈junctions Γ x ∧ ambientProjection Γ z=Q.val}

theorem junctionFiber_finite (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ)
    [CompactSpace (Ambient Γ)] (x : ℍ) (Q : quotientJunctions Γ x) : (junctionFiber Γ x Q).Finite :=
  (junctions_finite Γ h x).subset (fun _ hz => hz.1)

/-- Actual projection partitions all original junctions into their complete actual quotient fibers. -/
def junctionFiberEquiv (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (x : ℍ) :
    (Σ Q : quotientJunctions Γ x,junctionFiber Γ x Q) ≃ junctions Γ x where
  toFun c := ⟨c.2.val,c.2.property.1⟩
  invFun z := ⟨⟨ambientProjection Γ z.val,z.val,z.property,rfl⟩,⟨z.val,z.property,rfl⟩⟩
  left_inv c := by
    rcases c with ⟨⟨Q,hQ⟩,⟨z,hz,he⟩⟩
    dsimp
    cases he
    rfl
  right_inv z := rfl

/-- Regrouping over complete quotient classes gives their full metric corner mass, with no genus input. -/
theorem junction_corners_quotient_sum (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ)
    [CompactSpace (Ambient Γ)] (x : ℍ) :
    (∑' z : junctions Γ x,∑' a : incidentSides Γ x z.val,
      corner z.val x (otherEndpoint Γ h x z.val a.val))=
      (Nat.card (quotientJunctions Γ x) : ℝ)*(2*Real.pi) := by
  letI : Finite (sides Γ x) := (sides_finite Γ h x).to_subtype
  letI : Fintype (junctions Γ x) := (junctions_finite Γ h x).fintype
  letI : Fintype (quotientJunctions Γ x) := (quotientJunctions_finite Γ h x).fintype
  letI (Q : quotientJunctions Γ x) : Fintype (junctionFiber Γ x Q) := (junctionFiber_finite Γ h x Q).fintype
  letI (z : ℍ) : Fintype (incidentSides Γ x z) := Fintype.ofFinite _
  have he := (junctionFiberEquiv Γ x).tsum_eq
    (fun z : junctions Γ x => ∑' a : incidentSides Γ x z.val,
      corner z.val x (otherEndpoint Γ h x z.val a.val))
  simp only [tsum_fintype,Fintype.sum_sigma] at he ⊢
  rw [← he]
  calc
    _ = ∑ _Q : quotientJunctions Γ x,2*Real.pi := by
      apply Finset.sum_congr rfl
      intro Q hQ
      change (∑ q : junctionFiber Γ x Q,∑ a : incidentSides Γ x q.val,
        corner q.val x (otherEndpoint Γ h x q.val a.val))=2*Real.pi
      have hh := quotient_class_corner_sum Γ h x Q
      change (∑' q : junctionFiber Γ x Q,∑' a : incidentSides Γ x q.val,
        corner q.val x (otherEndpoint Γ h x q.val a.val))=2*Real.pi at hh
      simpa only [tsum_fintype] using hh
    _ = _ := by simp [Nat.card_eq_fintype_card]

/-- Both actual fan base corners are counted exactly once over all actual quotient junction classes. -/
theorem base_corners_quotient_sum (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ)
    [CompactSpace (Ambient Γ)] (x : ℍ) :
    (∑' g : sides Γ x,(corner (sideStart Γ h x g) (sideEnd Γ h x g) x+
      corner (sideEnd Γ h x g) x (sideStart Γ h x g)))=
      (Nat.card (quotientJunctions Γ x) : ℝ)*(2*Real.pi) := by
  rw [base_corners_incidence_sum Γ h x,junction_corners_quotient_sum Γ h x]

/-- Genuine fan angle deficits are actual nonnegative triangle areas. -/
theorem side_deficit_nonneg (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ)
    [CompactSpace (Ambient Γ)] (x : ℍ) (g : sides Γ x) :
    0≤Real.pi-(corner x (sideStart Γ h x g) (sideEnd Γ h x g)+
      corner (sideStart Γ h x g) (sideEnd Γ h x g) x+
      corner (sideEnd Γ h x g) x (sideStart Γ h x g)) := by
  rw [← triangle_angle_area_unoriented x _ _ (ThinPartTriangleSquareArea.side_determinant_ne Γ h x g)]
  exact ENNReal.toReal_nonneg

/-- The whole actual Gram area is finite by its derived finite genuine fan decomposition. -/
theorem quotient_area_ne_top (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ)
    [CompactSpace (Ambient Γ)] (x : ℍ) : ThinPartAmbientVolume.metricVolume Γ h univ≠⊤ := by
  letI : Finite (sides Γ x) := (sides_finite Γ h x).to_subtype
  letI : Fintype (sides Γ x) := Fintype.ofFinite _
  rw [quotient_angle_area Γ h x,tsum_fintype]
  exact ENNReal.sum_ne_top.mpr (fun _ _ => ENNReal.ofReal_ne_top)

/-- Area from actual side and quotient-junction cardinalities, before any topological Euler identification. -/
theorem quotient_area_sides_vertices (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ)
    [CompactSpace (Ambient Γ)] (x : ℍ) :
    (ThinPartAmbientVolume.metricVolume Γ h univ).toReal=
      (Nat.card (sides Γ x) : ℝ)*Real.pi-2*Real.pi-
        (Nat.card (quotientJunctions Γ x) : ℝ)*(2*Real.pi) := by
  letI : Finite (sides Γ x) := (sides_finite Γ h x).to_subtype
  letI : Fintype (sides Γ x) := Fintype.ofFinite _
  have hc := ThinPartAngularMeasure.center_angle_sum Γ h x
  have hb := base_corners_quotient_sum Γ h x
  simp only [tsum_fintype] at hc hb
  rw [quotient_angle_area Γ h x,tsum_fintype,ENNReal.toReal_sum (fun _ _ => ENNReal.ofReal_ne_top)]
  calc
    _ = ∑ g : sides Γ x,(Real.pi-(corner x (sideStart Γ h x g) (sideEnd Γ h x g)+
        (corner (sideStart Γ h x g) (sideEnd Γ h x g) x+
          corner (sideEnd Γ h x g) x (sideStart Γ h x g)))) := by
      apply Finset.sum_congr rfl
      intro g hg
      rw [ENNReal.toReal_ofReal (side_deficit_nonneg Γ h x g)]
      ring
    _ = _ := by
      rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,hc,hb]
      simp [Nat.card_eq_fintype_card]
      ring

/-- The actual free inverse side pairing converts the metric area into an actual quotient-edge/vertex count. -/
theorem quotient_area_edges_vertices (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ)
    [CompactSpace (Ambient Γ)] (x : ℍ) :
    (ThinPartAmbientVolume.metricVolume Γ h univ).toReal=
      2*Real.pi*((Nat.card (edges Γ x) : ℝ)-(Nat.card (quotientJunctions Γ x) : ℝ)-1) := by
  rw [quotient_area_sides_vertices Γ h x]
  have he : (Nat.card (sides Γ x) : ℝ)=2*(Nat.card (edges Γ x) : ℝ) := by
    exact_mod_cast sides_card_edges Γ h x
  rw [he]
  ring

/-- The complete ENNReal area is recovered from that derived actual real count. -/
theorem quotient_volume_edges_vertices (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ)
    [CompactSpace (Ambient Γ)] (x : ℍ) :
    ThinPartAmbientVolume.metricVolume Γ h univ=
      ENNReal.ofReal (2*Real.pi*((Nat.card (edges Γ x) : ℝ)-(Nat.card (quotientJunctions Γ x) : ℝ)-1)) := by
  rw [← quotient_area_edges_vertices Γ h x]
  exact (ENNReal.ofReal_toReal (quotient_area_ne_top Γ h x)).symm

/-- The actual native Gram area is strictly positive, without any genus or prescribed-area premise. -/
theorem quotient_area_pos (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ)
    [CompactSpace (Ambient Γ)] (x : ℍ) : 0<(ThinPartAmbientVolume.metricVolume Γ h univ).toReal := by
  have hp := ThinPartAmbientVolume.metricVolume_open_positive Γ h
    (ThinPartIsometryAnalytic.groups_analytic Γ) univ isOpen_univ Set.univ_nonempty
  exact ENNReal.toReal_pos (ne_of_gt hp) (quotient_area_ne_top Γ h x)

/-- Positivity of the derived actual area forces a strictly positive integral count gap. -/
theorem edges_ge_vertices_add_two (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ)
    [CompactSpace (Ambient Γ)] (x : ℍ) :
    Nat.card (quotientJunctions Γ x)+2≤Nat.card (edges Γ x) := by
  have hp := quotient_area_pos Γ h x
  rw [quotient_area_edges_vertices Γ h x] at hp
  have hc : (Nat.card (quotientJunctions Γ x) : ℝ)+1<(Nat.card (edges Γ x) : ℝ) := by
    by_contra hn
    have hh : (Nat.card (edges Γ x) : ℝ)-(Nat.card (quotientJunctions Γ x) : ℝ)-1≤0 := by linarith
    have ht := mul_nonpos_of_nonneg_of_nonpos Real.two_pi_pos.le hh
    exact not_le_of_gt hp ht
  have hn : Nat.card (quotientJunctions Γ x)+1<Nat.card (edges Γ x) := by exact_mod_cast hc
  omega

/-- This weaker unconditional native area bound uses only actual geometry and integer cardinalities. -/
theorem quotient_area_ge_two_pi (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ)
    [CompactSpace (Ambient Γ)] (x : ℍ) : 2*Real.pi≤(ThinPartAmbientVolume.metricVolume Γ h univ).toReal := by
  have hc : (Nat.card (quotientJunctions Γ x) : ℝ)+2≤(Nat.card (edges Γ x) : ℝ) := by
    exact_mod_cast edges_ge_vertices_add_two Γ h x
  have ht := mul_le_mul_of_nonneg_left
    (show (1 : ℝ)≤(Nat.card (edges Γ x) : ℝ)-(Nat.card (quotientJunctions Γ x) : ℝ)-1 by linarith)
    Real.two_pi_pos.le
  rw [quotient_area_edges_vertices Γ h x]
  simpa only [mul_one] using ht

/-- The needed4*pi area lower bound is exactly this actual cell-count obligation; no genus theorem is assumed. -/
theorem quotient_area_ge_four_pi_iff (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ)
    [CompactSpace (Ambient Γ)] (x : ℍ) :
    4*Real.pi≤(ThinPartAmbientVolume.metricVolume Γ h univ).toReal ↔
      Nat.card (quotientJunctions Γ x)+3≤Nat.card (edges Γ x) := by
  rw [quotient_area_edges_vertices Γ h x]
  constructor
  · intro hh
    have hc : (Nat.card (quotientJunctions Γ x) : ℝ)+3≤(Nat.card (edges Γ x) : ℝ) := by
      by_contra hn
      have ht := mul_lt_mul_of_pos_left
        (show (Nat.card (edges Γ x) : ℝ)-(Nat.card (quotientJunctions Γ x) : ℝ)-1<2 by linarith)
        Real.two_pi_pos
      nlinarith
    exact_mod_cast hc
  · intro hc
    have hr : (Nat.card (quotientJunctions Γ x) : ℝ)+3≤(Nat.card (edges Γ x) : ℝ) := by exact_mod_cast hc
    have ht := mul_le_mul_of_nonneg_left
      (show (2 : ℝ)≤(Nat.card (edges Γ x) : ℝ)-(Nat.card (quotientJunctions Γ x) : ℝ)-1 by linarith)
      Real.two_pi_pos.le
    nlinarith

/-- The same actual area count uses the exact zero/one indices of the constructed native CW structure. -/
theorem quotient_area_nativeCW_counts (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ)
    [CompactSpace (Ambient Γ)] (x : ℍ) :
    (ThinPartAmbientVolume.metricVolume Γ h univ).toReal=
      2*Real.pi*((Nat.card ((ThinPartCellCW.nativeCW Γ h x).cell 1) : ℝ)-
        (Nat.card ((ThinPartCellCW.nativeCW Γ h x).cell 0) : ℝ)-1) := by
  simpa only [ThinPartCellCW.nativeCW_cellIndex,ThinPartCellCW.cellIndex] using quotient_area_edges_vertices Γ h x

end Bolza.ThinPartCellAreaCount
