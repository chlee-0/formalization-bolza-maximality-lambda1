/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThinPartCellAreaCount

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Bolza.ThinPartBoundaryConnected
open Topology Set MeasureTheory
open scoped UpperHalfPlane
open ThinPartEmbeddedCollar ThinPartAmbientCharts ThinPartCellSides
open ThinPartBisectorIntersections ThinPartBisectorMeasure ThinPartFanTriangles
open ThinPartTangentFan ThinPartAngularFan ThinPartAngularMeasure
open ThinPartTriangleDirections ThinPartTriangleAngles

/-- Adjacency records a common actual endpoint junction, before quotient gluing. -/
def adjacent (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (x : ℍ) (g k : sides Γ x) : Prop :=
  ∃ z∈junctions Γ x,z∈cellOverlap Γ x g ∧ z∈cellOverlap Γ x k

theorem adjacent_symm (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (x : ℍ) (g k : sides Γ x) :
    adjacent Γ x g k → adjacent Γ x k g := by
  rintro ⟨z,hz,hg,hk⟩
  exact ⟨z,hz,hk,hg⟩

/-- Closed angular sectors of distinct actual sides can meet only at a shared actual endpoint. -/
theorem angular_intersection_adjacent (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ)
    [CompactSpace (Ambient Γ)] (x : ℍ) (g k : sides Γ x) (hne : g≠k)
    (θ : Real.Angle)
    (hg : θ∈angularCone x (sideStart Γ h x g) (sideEnd Γ h x g))
    (hk : θ∈angularCone x (sideStart Γ h x k) (sideEnd Γ h x k)) :
    adjacent Γ x g k := by
  have hv : circleDirection θ≠0 := by
    intro he
    have hh := circleDirection_unit θ
    rw [he] at hh
    norm_num at hh
  obtain ⟨z,hz,hzg,hzk,_⟩ := cone_intersection_incidence Γ h x g k hne
    (circleDirection θ) hv hg hk
  exact ⟨z,hz,hzg,hzk⟩

/-- Every actual genuine side has a nonempty original-metric angular sector. -/
theorem side_angular_nonempty (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ)
    [CompactSpace (Ambient Γ)] (x : ℍ) (g : sides Γ x) :
    (angularCone x (sideStart Γ h x g) (sideEnd Γ h x g)).Nonempty := by
  have hd := ThinPartTriangleSquareArea.side_determinant_ne Γ h x g
  have hp := (corner_strict_of_det_ne x _ _ hd).1
  have hm := angularCone_measure x _ _ hd
  by_contra hn
  rw [Set.not_nonempty_iff_eq_empty.mp hn,measure_empty] at hm
  exact (ne_of_gt (ENNReal.ofReal_pos.mpr hp)) hm.symm

/-- A nontrivial partition of actual sides always has a shared-junction crossing.
The proof uses the connected actual tangent circle, rather than valence alone. -/
theorem partition_crossing (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ)
    [CompactSpace (Ambient Γ)] (x : ℍ) (T : Set (sides Γ x))
    (hT : T.Nonempty) (hTc : Tᶜ.Nonempty) :
    ∃ g∈T,∃ k∈Tᶜ,adjacent Γ x g k := by
  classical
  letI : Finite (sides Γ x) := (sides_finite Γ h x).to_subtype
  let A := ⋃ g∈T,angularCone x (sideStart Γ h x g) (sideEnd Γ h x g)
  let B := ⋃ g∈Tᶜ,angularCone x (sideStart Γ h x g) (sideEnd Γ h x g)
  have hc (S : Set (sides Γ x)) :
      IsClosed (⋃ g∈S,angularCone x (sideStart Γ h x g) (sideEnd Γ h x g)) :=
    (Set.toFinite S).isClosed_biUnion (fun g _ => angularCone_closed x _ _
      (ThinPartTriangleSquareArea.side_determinant_ne Γ h x g))
  have hab : (univ : Set Real.Angle) ⊆ A∪B := by
    intro θ _
    obtain ⟨g,hg⟩ := mem_iUnion.mp ((angular_cover Γ h x) ▸ mem_univ θ)
    by_cases ht : g∈T
    · exact Or.inl (mem_iUnion.mpr ⟨g,mem_iUnion.mpr ⟨ht,hg⟩⟩)
    · exact Or.inr (mem_iUnion.mpr ⟨g,mem_iUnion.mpr ⟨ht,hg⟩⟩)
  have hn (S : Set (sides Γ x)) (hs : S.Nonempty) :
      (univ ∩ ⋃ g∈S,angularCone x (sideStart Γ h x g) (sideEnd Γ h x g)).Nonempty := by
    obtain ⟨g,hg⟩ := hs
    obtain ⟨θ,hθ⟩ := side_angular_nonempty Γ h x g
    exact ⟨θ,mem_univ _,mem_iUnion.mpr ⟨g,mem_iUnion.mpr ⟨hg,hθ⟩⟩⟩
  letI : PreconnectedSpace Real.Angle :=
    inferInstanceAs (PreconnectedSpace (AddCircle (2*Real.pi)))
  have hp : IsPreconnected (univ : Set Real.Angle) := isPreconnected_univ
  obtain ⟨θ,_,hθA,hθB⟩ := isPreconnected_closed_iff.mp hp A B (hc T) (hc Tᶜ)
    hab (hn T hT) (hn Tᶜ hTc)
  obtain ⟨g,hg⟩ := mem_iUnion.mp hθA
  obtain ⟨hg,hθg⟩ := mem_iUnion.mp hg
  obtain ⟨k,hk⟩ := mem_iUnion.mp hθB
  obtain ⟨hk,hθk⟩ := mem_iUnion.mp hk
  refine ⟨g,hg,k,hk,angular_intersection_adjacent Γ h x g k ?_ θ hθg hθk⟩
  intro he
  exact hk (he ▸ hg)

/-- Every actual side is joined to every other by a finite chain of actual common junctions. -/
theorem sides_reachable (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ)
    [CompactSpace (Ambient Γ)] (x : ℍ) (g k : sides Γ x) :
    Relation.ReflTransGen (adjacent Γ x) g k := by
  classical
  let T : Set (sides Γ x) := {a | Relation.ReflTransGen (adjacent Γ x) g a}
  by_contra hn
  obtain ⟨a,ha,b,hb,hab⟩ := partition_crossing Γ h x T ⟨g,Relation.ReflTransGen.refl⟩ ⟨k,hn⟩
  exact hb (ha.tail hab)

end Bolza.ThinPartBoundaryConnected
