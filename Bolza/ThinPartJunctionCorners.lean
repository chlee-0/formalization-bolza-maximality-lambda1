/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThinPartStarTangents

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Bolza.ThinPartJunctionCorners
open Topology Set Metric MeasureTheory
open scoped UpperHalfPlane
open ThinPartFermi (Plane)
open ThinPartNativeHalfspaces ThinPartNativeDirichlet ThinPartBisectorMeasure
open ThinPartBisectorIntersections ThinPartCellSides ThinPartCellRadial ThinPartFanTriangles
open ThinPartEmbeddedCollar ThinPartAmbientCharts ThinPartJunctionStars
open ThinPartTriangleDirections ThinPartTriangleAngles ThinPartAngularFan

/-- Recentring the same literal triangle permutes its actual barycentric weights. -/
theorem triangle_cyclic (x p q : ℍ) : triangle x p q=triangle p q x := by
  have hs (a b c : ℍ) : triangle a b c ⊆ triangle b c a := by
    rintro z ⟨u,v,hu,hv,huv,hz⟩
    refine ⟨v,1-u-v,hv,by linarith,by linarith,?_⟩
    rw [hz]
    apply Prod.ext <;> dsimp <;> ring
  exact Subset.antisymm (hs x p q) ((hs p q x).trans (hs q x p))

/-- Actual junctions are distinct from the actual cell center. -/
theorem junction_ne_center (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ) (x z : ℍ)
    (hz : z∈junctions Γ x) : z≠x := by
  intro hzx
  subst z
  obtain ⟨_,g,k,hg,_,_,he,_⟩ := hz
  have hh : x=(g : ℍ ≃ᵢ ℍ) x := dist_eq_zero.mp (by simpa using he.symm)
  exact ThinPartCellSegments.orbit_anchor_ne Γ h x g hg hh.symm

/-- Extremality forces any fan triangle containing an actual junction to contain it on its genuine base. -/
theorem junction_fan_iff_overlap (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ)
    (x z : ℍ) (hz : z∈junctions Γ x) (g : Γ) :
    z∈fanPiece Γ x g ↔ z∈cellOverlap Γ x g := by
  constructor
  · rintro ⟨w,hw,t,ht,ht',he⟩
    have ht0 : t≠0 := by
      intro hh
      rw [hh] at he
      simp only [sub_zero,one_smul,zero_smul,add_zero] at he
      exact junction_ne_center Γ h x z hz (coordinates_injective he)
    have hwC : w∈cell Γ x := by
      rw [cellOverlap_eq] at hw
      exact hw.1
    have ht1 : t=1 := by
      by_contra hn
      have hh := ThinPartCellExtreme.junction_segment_rigid Γ h x z x w hz
        (by intro a; simp) hwC t
        (lt_of_le_of_ne ht (Ne.symm ht0)) (lt_of_le_of_ne ht' hn) he
      exact junction_ne_center Γ h x z hz hh.1.symm
    rw [ht1] at he
    simp only [sub_self,zero_smul,one_smul,zero_add] at he
    exact (coordinates_injective he).symm ▸ hw
  · intro hz'
    exact ⟨z,hz',1,by norm_num,le_rfl,by simp⟩

/-- Only actual endpoint junctions belong to an actual fan triangle. -/
theorem junction_triangle_iff (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ)
    [CompactSpace (Ambient Γ)] (x z : ℍ) (hz : z∈junctions Γ x) (g : sides Γ x) :
    z∈triangle x (sideStart Γ h x g) (sideEnd Γ h x g) ↔
      z=sideStart Γ h x g ∨ z=sideEnd Γ h x g := by
  rw [← (side_endpoints Γ h x g).2.2.2,junction_fan_iff_overlap Γ h x z hz g]
  have he := (side_endpoints Γ h x g).2.1
  constructor
  · intro ho
    have hh : z∈({sideStart Γ h x g,sideEnd Γ h x g} : Set ℍ) := he ▸ ⟨hz,ho⟩
    simpa only [mem_insert_iff,mem_singleton_iff] using hh
  · intro ho
    have hh : z∈({sideStart Γ h x g,sideEnd Γ h x g} : Set ℍ) := by
      simpa only [mem_insert_iff,mem_singleton_iff] using ho
    exact (show z∈junctions Γ x ∩ cellOverlap Γ x g from he.symm ▸ hh).2

/-- Actual genuine sides incident at the specified original junction. -/
def incidentSides (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (x z : ℍ) : Set (sides Γ x) :=
  {g | z∈cellOverlap Γ x g}

/-- The endpoint opposite the specified junction, using the existing actual side choices. -/
def otherEndpoint (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ)
    [CompactSpace (Ambient Γ)] (x z : ℍ) (g : sides Γ x) : ℍ := by
  classical
  exact if z=sideStart Γ h x g then sideEnd Γ h x g else sideStart Γ h x g

/-- An incident fan is the same literal triangle recentered at its actual junction. -/
theorem incident_triangle (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ)
    [CompactSpace (Ambient Γ)] (x z : ℍ) (hz : z∈junctions Γ x)
    (g : incidentSides Γ x z) :
    triangle x (sideStart Γ h x g.val) (sideEnd Γ h x g.val)=
      triangle z x (otherEndpoint Γ h x z g.val) := by
  have he := (junction_triangle_iff Γ h x z hz g.val).mp
    ((side_endpoints Γ h x g.val).2.2.2 ▸
      (junction_fan_iff_overlap Γ h x z hz g.val).mpr g.property)
  rcases he with he | he
  · rw [otherEndpoint,if_pos he,← he,triangle_cyclic,triangle_swap]
  · by_cases hs : z=sideStart Γ h x g.val
    · rw [otherEndpoint,if_pos hs,← hs,triangle_cyclic,triangle_swap]
    · rw [otherEndpoint,if_neg hs,← he,triangle_cyclic,triangle_cyclic]

/-- Nonincident actual compact fan triangles are uniformly absent from a whole neighborhood. -/
theorem incident_neighborhood (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ)
    [CompactSpace (Ambient Γ)] (x z : ℍ) (hz : z∈junctions Γ x) :
    ∃ ε : ℝ,0<ε ∧ ∀ u∈ball z ε,∀ g : sides Γ x,
      u∈triangle x (sideStart Γ h x g) (sideEnd Γ h x g) → g∈incidentSides Γ x z := by
  let T : Set (sides Γ x) := (incidentSides Γ x z)ᶜ
  letI : Finite (sides Γ x) := (sides_finite Γ h x).to_subtype
  have hT : T.Finite := Set.toFinite T
  let E := ⋃ g∈T,triangle x (sideStart Γ h x g) (sideEnd Γ h x g)
  have hc : IsClosed E := hT.isClosed_biUnion (fun g _ => (side_triangle_compact Γ h x g).isClosed)
  have hzE : z∈Eᶜ := by
    intro hzE
    obtain ⟨g,hh⟩ := mem_iUnion.mp hzE
    obtain ⟨hg,hz'⟩ := mem_iUnion.mp hh
    exact hg ((junction_fan_iff_overlap Γ h x z hz g).mp
      ((side_endpoints Γ h x g).2.2.2.symm ▸ hz'))
  obtain ⟨ε,hε,hball⟩ := Metric.isOpen_iff.mp hc.isOpen_compl z hzE
  refine ⟨ε,hε,?_⟩
  intro u hu g hgu
  by_contra hn
  exact hball hu (mem_iUnion.mpr ⟨g,mem_iUnion.mpr ⟨hn,hgu⟩⟩)

/-- A nonzero coordinate-ray displacement into a literal triangle lies in its actual outgoing cone. -/
theorem ray_in_triangle_cone (z p q u : ℍ) (v : Plane) (t : ℝ) (ht : 0<t)
    (hu : u∈triangle z p q)
    (he : coordinates u=coordinates z+t • ThinPartTangentFan.coordinateTangent z v) :
    v∈ThinPartTangentFan.cone z p q := by
  obtain ⟨a,b,ha,hb,hab,hu⟩ := hu
  apply (ThinPartTangentFan.cone_coordinates z p q v).mpr
  refine ⟨a/t,b/t,div_nonneg ha ht.le,div_nonneg hb ht.le,?_⟩
  rw [hu] at he
  apply Prod.ext
  · have hh := congrArg Prod.fst he
    dsimp at hh ⊢
    field_simp [ne_of_gt ht]
    nlinarith
  · have hh := congrArg Prod.snd he
    dsimp at hh ⊢
    field_simp [ne_of_gt ht]
    nlinarith

/-- The original-cell feasible cone at a junction is exactly its actual incident triangle cones. -/
theorem original_cone_union (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ)
    [CompactSpace (Ambient Γ)] (x z : ℍ) (hz : z∈junctions Γ x) :
    ThinPartStarTangents.cone Γ x z ⟨1,one_mem_star Γ x z hz.1⟩=
      ⋃ g : incidentSides Γ x z,ThinPartTangentFan.cone z x (otherEndpoint Γ h x z g.val) := by
  ext v
  constructor
  · intro hv
    obtain ⟨ε,hε,hs⟩ := incident_neighborhood Γ h x z hz
    obtain ⟨δ,hδ,hr⟩ := ThinPartStarTangents.cone_realization Γ h x z
      ⟨1,one_mem_star Γ x z hz.1⟩ v hv ε hε
    obtain ⟨u,hu,hub,he⟩ := hr δ hδ le_rfl
    have huC : u∈cell Γ x := by simpa [translatedCell] using hu
    rw [cell_eq_triangles Γ h x] at huC
    obtain ⟨g,hug⟩ := mem_iUnion.mp huC
    let G : incidentSides Γ x z := ⟨g,hs u hub g hug⟩
    refine mem_iUnion.mpr ⟨G,ray_in_triangle_cone z x _ u v δ hδ ?_ he⟩
    rw [← incident_triangle Γ h x z hz G]
    exact hug
  · intro hv
    obtain ⟨g,hvg⟩ := mem_iUnion.mp hv
    by_cases hv0 : v=0
    · subst v
      intro k hk
      simp [ThinPartStarTangents.tangentCut,ThinPartJunctionNormals.dot,ThinPartTangentFan.coordinateTangent]
    obtain ⟨ε,hε,hr⟩ := ThinPartTangentFan.cone_small_ray z x _ v hvg hv0
    obtain ⟨δ,hδ,hl⟩ := ThinPartStarTangents.cone_local_cells Γ h x z
    obtain ⟨η,hη,hn⟩ := ThinPartStarTangents.coordinate_ray_near z v δ hδ
    let t := min ε η
    have ht : 0<t := lt_min hε hη
    obtain ⟨u,hu,he⟩ := hr t ht (min_le_left _ _)
    obtain ⟨w,hw,hew⟩ := hn t ht.le (min_le_right _ _)
    have huw : u=w := coordinates_injective (he.trans hew.symm)
    have huδ : u∈ball z δ := huw ▸ hw
    apply (hl u huδ ⟨1,one_mem_star Γ x z hz.1⟩ v t ht he).mp
    have huT : u∈triangle x (sideStart Γ h x g.val) (sideEnd Γ h x g.val) := by
      rw [incident_triangle Γ h x z hz g]
      exact hu
    have huC : u∈cell Γ x := (cell_eq_triangles Γ h x).symm ▸ mem_iUnion.mpr ⟨g.val,huT⟩
    simpa [translatedCell] using huC

/-- Recentring at either genuine endpoint preserves actual triangle nondegeneracy. -/
theorem incident_determinant_ne (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ)
    [CompactSpace (Ambient Γ)] (x z : ℍ) (hz : z∈junctions Γ x)
    (g : incidentSides Γ x z) :
    ThinPartTriangleSquare.determinant z x (otherEndpoint Γ h x z g.val)≠0 := by
  have hd := ThinPartTriangleSquareArea.side_determinant_ne Γ h x g.val
  have he := (junction_triangle_iff Γ h x z hz g.val).mp
    ((side_endpoints Γ h x g.val).2.2.2 ▸
      (junction_fan_iff_overlap Γ h x z hz g.val).mpr g.property)
  by_cases hs : z=sideStart Γ h x g.val
  · rw [otherEndpoint,if_pos hs]
    rw [congrArg (fun a : ℍ => ThinPartTriangleSquare.determinant a x (sideEnd Γ h x g.val)) hs,
      determinant_swap,determinant_cyclic]
    exact neg_ne_zero.mpr hd
  · have hq : z=sideEnd Γ h x g.val := he.resolve_left hs
    rw [otherEndpoint,if_neg hs]
    rw [congrArg (fun a : ℍ => ThinPartTriangleSquare.determinant a x (sideStart Γ h x g.val)) hq,
      determinant_cyclic,determinant_cyclic]
    exact hd

/-- Two distinct incident endpoint cones meet only on the actual inward center ray. -/
theorem incident_cone_intersection_ray (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ)
    [CompactSpace (Ambient Γ)] (x z : ℍ) (hz : z∈junctions Γ x)
    (g k : incidentSides Γ x z) (hgk : g≠k) (v : Plane) (hv : v≠0)
    (hvg : v∈ThinPartTangentFan.cone z x (otherEndpoint Γ h x z g.val))
    (hvk : v∈ThinPartTangentFan.cone z x (otherEndpoint Γ h x z k.val)) :
    ∃ a : ℝ,0<a ∧ v=a • velocity z x 0 := by
  obtain ⟨ε,hε,hrg⟩ := ThinPartTangentFan.cone_small_ray z x _ v hvg hv
  obtain ⟨δ,hδ,hrk⟩ := ThinPartTangentFan.cone_small_ray z x _ v hvk hv
  have hzx := junction_ne_center Γ h x z hz
  obtain ⟨η,hη,hn⟩ := ThinPartStarTangents.coordinate_ray_near z v (dist x z)
    (dist_pos.mpr hzx.symm)
  let t := min ε (min δ η)
  have ht : 0<t := lt_min hε (lt_min hδ hη)
  obtain ⟨u,hug,he⟩ := hrg t ht (min_le_left _ _)
  obtain ⟨w,hwk,hew⟩ := hrk t ht (le_trans (min_le_right _ _) (min_le_left _ _))
  have huw : w=u := coordinates_injective (hew.trans he.symm)
  subst w
  obtain ⟨w,hwb,hew⟩ := hn t ht.le (le_trans (min_le_right _ _) (min_le_right _ _))
  have huw : w=u := coordinates_injective (hew.trans he.symm)
  subst w
  have hux : u≠x := by
    intro hh
    rw [hh,mem_ball] at hwb
    exact lt_irrefl _ hwb
  have hgu : u∈fanPiece Γ x g.val := by
    rw [(side_endpoints Γ h x g.val).2.2.2,incident_triangle Γ h x z hz g]
    exact hug
  have hku : u∈fanPiece Γ x k.val := by
    rw [(side_endpoints Γ h x k.val).2.2.2,incident_triangle Γ h x z hz k]
    exact hwk
  have hne : (g.val : Γ)≠(k.val : Γ) := by
    intro hh
    exact hgk (Subtype.ext (Subtype.ext hh))
  obtain ⟨q,hq,hqo,s,hs,hs',heq⟩ := fan_intersection_junction Γ h x u g.val k.val
    g.val.property k.val.property hne hux hgu hku
  have hqz : q=z := by
    have hqg := hqo.1
    have hqk := hqo.2
    have hzg : z∈cellOverlap Γ x g.val := g.property
    have hzk : z∈cellOverlap Γ x k.val := k.property
    rw [cellOverlap_eq] at hqg hqk hzg hzk
    exact native_pair_subsingleton Γ h x g.val k.val g.val.property.1 k.val.property.1 hne
      ⟨hqg.2,hqk.2⟩ ⟨hzg.2,hzk.2⟩
  subst q
  have hs1 : s<1 := by
    by_contra hn
    have hs0 : s=1 := le_antisymm hs' (le_of_not_gt hn)
    rw [hs0] at heq
    simp only [sub_self,zero_smul,one_smul,zero_add] at heq
    have hzero : t • ThinPartTangentFan.coordinateTangent z v=0 := by
      have hh := he.symm.trans heq
      exact add_left_cancel (hh.trans (add_zero _).symm)
    have hvzero := (smul_eq_zero.mp hzero).resolve_left (ne_of_gt ht)
    exact hv (ThinPartTangentFan.coordinateTangent_injective z
      (by simpa [ThinPartTangentFan.coordinateTangent] using hvzero))
  refine ⟨(1-s)/t,div_pos (sub_pos.mpr hs1) ht,?_⟩
  apply ThinPartTangentFan.coordinateTangent_injective z
  rw [ThinPartTangentFan.coordinateTangent_smul,ThinPartTangentFan.coordinateTangent_velocity]
  rw [he] at heq
  apply Prod.ext
  · have hh := congrArg Prod.fst heq
    dsimp at hh ⊢
    field_simp [ne_of_gt ht]
    nlinarith
  · have hh := congrArg Prod.snd heq
    dsimp at hh ⊢
    field_simp [ne_of_gt ht]
    nlinarith

/-- Literal short angular sectors at the original junction, one per actual incident fan triangle. -/
def incidentAngles (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ)
    [CompactSpace (Ambient Γ)] (x z : ℍ) (g : incidentSides Γ x z) : Set Real.Angle :=
  angularCone z x (otherEndpoint Γ h x z g.val)

/-- The original full-star sector is exactly the incident actual endpoint sectors. -/
theorem original_angles_union (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ)
    [CompactSpace (Ambient Γ)] (x z : ℍ) (hz : z∈junctions Γ x) :
    ThinPartStarTangents.angles Γ x z ⟨1,one_mem_star Γ x z hz.1⟩=
      ⋃ g : incidentSides Γ x z,incidentAngles Γ h x z g := by
  ext θ
  change circleDirection θ∈ThinPartStarTangents.cone Γ x z _ ↔ _
  rw [original_cone_union Γ h x z hz]
  simp only [mem_iUnion,incidentAngles,angularCone,mem_preimage]

/-- Distinct actual endpoint sectors meet on at most the one inward center-ray direction. -/
theorem incident_angles_overlap_finite (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ)
    [CompactSpace (Ambient Γ)] (x z : ℍ) (hz : z∈junctions Γ x)
    (g k : incidentSides Γ x z) (hgk : g≠k) :
    (incidentAngles Γ h x z g ∩ incidentAngles Γ h x z k).Finite := by
  apply ((ThinPartTangentFan.unitRay_subsingleton z x).finite.preimage
    circleDirection_injective.injOn).subset
  intro θ hθ
  have hunit := circleDirection_unit θ
  have hne : circleDirection θ≠0 := by
    intro he
    rw [he] at hunit
    norm_num at hunit
  obtain ⟨a,ha,he⟩ := incident_cone_intersection_ray Γ h x z hz g k hgk _ hne hθ.1 hθ.2
  exact ⟨hunit,a,ha,he⟩

/-- Each incident sector has exactly its original hyperbolic metric corner as Haar mass. -/
theorem incident_angle_measure (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ)
    [CompactSpace (Ambient Γ)] (x z : ℍ) (hz : z∈junctions Γ x)
    (g : incidentSides Γ x z) :
    (volume : Measure Real.Angle) (incidentAngles Γ h x z g)=
      ENNReal.ofReal (corner z x (otherEndpoint Γ h x z g.val)) :=
  ThinPartAngularMeasure.angularCone_measure z x _ (incident_determinant_ne Γ h x z hz g)

/-- The original full-star sector mass is the sum of its actual incident fan base corners. -/
theorem original_sector_corner_sum (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ)
    [CompactSpace (Ambient Γ)] (x z : ℍ) (hz : z∈junctions Γ x) :
    (volume : Measure Real.Angle) (ThinPartStarTangents.angles Γ x z ⟨1,one_mem_star Γ x z hz.1⟩)=
      ∑' g : incidentSides Γ x z,ENNReal.ofReal (corner z x (otherEndpoint Γ h x z g.val)) := by
  letI : Finite (sides Γ x) := (sides_finite Γ h x).to_subtype
  have hp : Pairwise (fun g k : incidentSides Γ x z => AEDisjoint (volume : Measure Real.Angle)
      (incidentAngles Γ h x z g) (incidentAngles Γ h x z k)) := by
    intro g k hne
    exact (incident_angles_overlap_finite Γ h x z hz g k hne).measure_zero volume
  rw [original_angles_union Γ h x z hz,measure_iUnion₀ hp
    (fun g => (angularCone_closed z x _ (incident_determinant_ne Γ h x z hz g)).measurableSet.nullMeasurableSet)]
  exact tsum_congr (incident_angle_measure Γ h x z hz)

/-- The summation indices are exactly the two derived genuine incident sides. -/
theorem incident_exactly_two (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ)
    [CompactSpace (Ambient Γ)] (x z : ℍ) (hz : z∈junctions Γ x) :
    ∃ g k : incidentSides Γ x z,g≠k ∧ ∀ a : incidentSides Γ x z,a=g ∨ a=k := by
  obtain ⟨g,k,hgk,he⟩ := ThinPartJunctionIncidence.junction_exactly_two Γ h x z hz
  have hg : g∈incident Γ x z := by rw [he]; simp
  have hk : k∈incident Γ x z := by rw [he]; simp
  let G : incidentSides Γ x z := ⟨⟨g,hg.1⟩,hg.2⟩
  let K : incidentSides Γ x z := ⟨⟨k,hk.1⟩,hk.2⟩
  refine ⟨G,K,fun hh => hgk (congrArg (fun a : incidentSides Γ x z => (a.val : Γ)) hh),?_⟩
  intro a
  have ha : (a.val : Γ)∈incident Γ x z := ⟨a.val.property,a.property⟩
  rw [he] at ha
  rcases (show (a.val : Γ)=g ∨ (a.val : Γ)=k by simpa using ha) with ha | ha
  · exact Or.inl (Subtype.ext (Subtype.ext ha))
  · exact Or.inr (Subtype.ext (Subtype.ext ha))

/-- The measured original sector equals the sum of the actual real metric base corners. -/
theorem original_sector_real_corner_sum (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ)
    [CompactSpace (Ambient Γ)] (x z : ℍ) (hz : z∈junctions Γ x) :
    ((volume : Measure Real.Angle) (ThinPartStarTangents.angles Γ x z
      ⟨1,one_mem_star Γ x z hz.1⟩)).toReal=
      ∑' g : incidentSides Γ x z,corner z x (otherEndpoint Γ h x z g.val) := by
  letI : Finite (sides Γ x) := (sides_finite Γ h x).to_subtype
  letI : Fintype (incidentSides Γ x z) := Fintype.ofFinite _
  have hh := congrArg ENNReal.toReal (original_sector_corner_sum Γ h x z hz)
  simp only [tsum_fintype] at hh ⊢
  rw [ENNReal.toReal_sum (fun _ _ => ENNReal.ofReal_ne_top)] at hh
  rw [hh]
  apply Finset.sum_congr rfl
  intro g hg
  exact ENNReal.toReal_ofReal (show 0≤corner z x (otherEndpoint Γ h x z g.val) from Real.arccos_nonneg _)

end Bolza.ThinPartJunctionCorners
