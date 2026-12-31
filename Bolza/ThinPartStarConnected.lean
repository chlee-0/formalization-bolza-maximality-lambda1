/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThinPartVertexCycles

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Bolza.ThinPartStarConnected
open Topology Set Metric MeasureTheory
open scoped UpperHalfPlane
open ThinPartFermi (Plane)
open ThinPartNativeHalfspaces
open ThinPartEmbeddedCollar ThinPartAmbientCharts ThinPartNativeDirichlet
open ThinPartBisectorMeasure ThinPartBisectorIntersections ThinPartCellSides ThinPartJunctionStars
open ThinPartAngularFan ThinPartJunctionCorners ThinPartTriangleAngles ThinPartTriangleDirections

/-- Actual common-point star cells adjacent through a genuine original-cell side. -/
def adjacent (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (x z : ℍ) (g k : star Γ x z) : Prop :=
  ∃ a : sides Γ x,g.val*a.val=k.val ∧
    (ThinPartJunctionStars.representative Γ x z g).val∈cellOverlap Γ x a.val

/-- Common actual translated-cell points give literal original-cell overlap points. -/
theorem common_overlap (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (x u : ℍ) (g k : Γ)
    (hg : u∈translatedCell Γ x g) (hk : u∈translatedCell Γ x k) :
    (g : ℍ ≃ᵢ ℍ).symm u∈cellOverlap Γ x (g⁻¹*k) := by
  refine ⟨(mem_translatedCell Γ x u g).mp hg,(k : ℍ ≃ᵢ ℍ).symm u,
    (mem_translatedCell Γ x u k).mp hk,?_⟩
  change (g : ℍ ≃ᵢ ℍ).symm ((k : ℍ ≃ᵢ ℍ) ((k : ℍ ≃ᵢ ℍ).symm u))=_
  rw [(k : ℍ ≃ᵢ ℍ).apply_symm_apply]

/-- A shared nonzero angular direction realizes an actual positive common edge germ. -/
theorem angular_intersection_adjacent (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ)
    (x z : ℍ) (g k : star Γ x z) (hne : g≠k) (θ : Real.Angle)
    (hg : θ∈ThinPartStarTangents.angles Γ x z g)
    (hk : θ∈ThinPartStarTangents.angles Γ x z k) : adjacent Γ x z g k := by
  have hv : circleDirection θ≠0 := by
    intro he
    have hh := circleDirection_unit θ
    rw [he] at hh
    norm_num at hh
  obtain ⟨ε,hε,hrg⟩ := ThinPartStarTangents.cone_realization Γ h x z g _ hg 1 (by norm_num)
  obtain ⟨δ,hδ,hrk⟩ := ThinPartStarTangents.cone_realization Γ h x z k _ hk 1 (by norm_num)
  let t := min ε δ
  have ht : 0<t := lt_min hε hδ
  obtain ⟨u,hug,_,he⟩ := hrg t ht (min_le_left _ _)
  obtain ⟨v,hvk,_,hev⟩ := hrk t ht (min_le_right _ _)
  have huv : v=u := coordinates_injective (hev.trans he.symm)
  subst v
  have huz : u≠z := by
    intro huz
    rw [huz] at he
    have hh : t • ThinPartTangentFan.coordinateTangent z (circleDirection θ)=0 :=
      add_left_cancel (he.symm.trans (add_zero _).symm)
    have hh' := (smul_eq_zero.mp hh).resolve_left (ne_of_gt ht)
    exact hv (ThinPartTangentFan.coordinateTangent_injective z
      (by simpa [ThinPartTangentFan.coordinateTangent] using hh'))
  have hn : g.val⁻¹*k.val≠1 := by
    intro hh
    exact hne (Subtype.ext (inv_mul_eq_one.mp hh))
  have hzO := common_overlap Γ x z g.val k.val g.property k.property
  have huO := common_overlap Γ x u g.val k.val hug hvk
  let a : sides Γ x := ⟨g.val⁻¹*k.val,hn,_,_,hzO,huO,fun hh => huz
    ((g.val : ℍ ≃ᵢ ℍ).symm.injective hh).symm⟩
  exact ⟨a,by simp [a],hzO⟩

/-- Each full junction-star sector is nonempty, from its positive actual metric base corners. -/
theorem angles_nonempty (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ)
    [CompactSpace (Ambient Γ)] (x z : ℍ) (hz : z∈junctions Γ x) (g : star Γ x z) :
    (ThinPartStarTangents.angles Γ x z g).Nonempty := by
  let q := (ThinPartJunctionStars.representative Γ x z g).val
  have hq : q∈junctions Γ x := representative_junction Γ x z hz g
  obtain ⟨a,b,_,_⟩ := incident_exactly_two Γ h x q hq
  have hp := (corner_strict_of_det_ne q x _ (incident_determinant_ne Γ h x q hq a)).1
  have hm := ThinPartStarTransport.sector_corner_sum Γ h x z hz g
  by_contra hn
  rw [Set.not_nonempty_iff_eq_empty.mp hn,measure_empty] at hm
  have hl := le_tsum (fun c : incidentSides Γ x q =>
    ENNReal.ofReal (corner q x (otherEndpoint Γ h x q c.val))) a
  rw [← hm] at hl
  exact (not_le_of_gt (ENNReal.ofReal_pos.mpr hp)) hl

/-- Every nontrivial partition of the full actual junction star crosses a genuine side germ. -/
theorem partition_crossing (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ)
    [CompactSpace (Ambient Γ)] (x z : ℍ) (hz : z∈junctions Γ x)
    (T : Set (star Γ x z)) (hT : T.Nonempty) (hTc : Tᶜ.Nonempty) :
    ∃ g∈T,∃ k∈Tᶜ,adjacent Γ x z g k := by
  classical
  letI : Finite (star Γ x z) := (star_finite Γ h x z).to_subtype
  let A := ⋃ g∈T,ThinPartStarTangents.angles Γ x z g
  let B := ⋃ g∈Tᶜ,ThinPartStarTangents.angles Γ x z g
  have hc (S : Set (star Γ x z)) : IsClosed (⋃ g∈S,ThinPartStarTangents.angles Γ x z g) :=
    (Set.toFinite S).isClosed_biUnion (fun g _ => ThinPartStarTangents.angles_closed Γ x z g)
  have hab : (univ : Set Real.Angle) ⊆ A∪B := by
    intro θ _
    obtain ⟨g,hg⟩ := mem_iUnion.mp ((ThinPartStarTangents.angular_cover Γ h x z) ▸ mem_univ θ)
    by_cases ht : g∈T
    · exact Or.inl (mem_iUnion.mpr ⟨g,mem_iUnion.mpr ⟨ht,hg⟩⟩)
    · exact Or.inr (mem_iUnion.mpr ⟨g,mem_iUnion.mpr ⟨ht,hg⟩⟩)
  have hn (S : Set (star Γ x z)) (hs : S.Nonempty) :
      (univ ∩ ⋃ g∈S,ThinPartStarTangents.angles Γ x z g).Nonempty := by
    obtain ⟨g,hg⟩ := hs
    obtain ⟨θ,hθ⟩ := angles_nonempty Γ h x z hz g
    exact ⟨θ,mem_univ _,mem_iUnion.mpr ⟨g,mem_iUnion.mpr ⟨hg,hθ⟩⟩⟩
  letI : PreconnectedSpace Real.Angle := inferInstanceAs (PreconnectedSpace (AddCircle (2*Real.pi)))
  obtain ⟨θ,_,hθA,hθB⟩ := isPreconnected_closed_iff.mp
    (isPreconnected_univ : IsPreconnected (univ : Set Real.Angle)) A B (hc T) (hc Tᶜ)
    hab (hn T hT) (hn Tᶜ hTc)
  obtain ⟨g,hg⟩ := mem_iUnion.mp hθA
  obtain ⟨hg,hθg⟩ := mem_iUnion.mp hg
  obtain ⟨k,hk⟩ := mem_iUnion.mp hθB
  obtain ⟨hk,hθk⟩ := mem_iUnion.mp hk
  refine ⟨g,hg,k,hk,angular_intersection_adjacent Γ h x z g k ?_ θ hθg hθk⟩
  intro he
  exact hk (he ▸ hg)

/-- The entire actual junction star is joined by genuine side germs, including every representative. -/
theorem star_reachable (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ)
    [CompactSpace (Ambient Γ)] (x z : ℍ) (hz : z∈junctions Γ x) (g k : star Γ x z) :
    Relation.ReflTransGen (adjacent Γ x z) g k := by
  classical
  let T : Set (star Γ x z) := {a | Relation.ReflTransGen (adjacent Γ x z) g a}
  by_contra hn
  obtain ⟨a,ha,b,hb,hab⟩ := partition_crossing Γ h x z hz T ⟨g,Relation.ReflTransGen.refl⟩ ⟨k,hn⟩
  exact hb (ha.tail hab)

end Bolza.ThinPartStarConnected
