/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThinPartBoundaryConnected
public import Mathlib.GroupTheory.Perm.Cycle.Basic

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Bolza.ThinPartBoundaryOrder
open Topology Set
open scoped UpperHalfPlane
open ThinPartFermi (Plane)
open ThinPartEmbeddedCollar ThinPartAmbientCharts ThinPartCellSides
open ThinPartBisectorIntersections ThinPartBisectorMeasure ThinPartFanTriangles
open ThinPartTangentFan ThinPartTriangleDirections ThinPartTriangleAngles
open ThinPartTriangleSquare (determinant)

/-- Two actual cones opening positively from the same actual outgoing ray overlap off that ray. -/
theorem positive_cones_overlap (x p q r : ℍ)
    (hq : 0<determinant x p q) (hr : 0<determinant x p r) :
    ∃ v : Plane,v∈cone x p q ∧ v∈cone x p r ∧ 0<cross (velocity x p 0) v := by
  let A := velocity x p 0
  let B := velocity x q 0
  let C := velocity x r 0
  have hab : 0<cross A B := by
    dsimp [A,B,cross]
    rw [endpoint_determinant]
    exact div_pos hq (mul_pos (by norm_num) x.im_pos)
  have hac : 0<cross A C := by
    dsimp [A,C,cross]
    rw [endpoint_determinant]
    exact div_pos hr (mul_pos (by norm_num) x.im_pos)
  let d := abs (cross B C)+1
  have hd : 0<d := by dsimp [d]; positivity
  let t := cross A C/(2*d)
  have ht : 0<t := div_pos hac (mul_pos (by norm_num) hd)
  have htd : t*d=cross A C/2 := by dsimp [t]; field_simp <;> ring
  have hvc : 0<cross (A+t • B) C := by
    have hb := neg_abs_le (cross B C)
    have hm := mul_nonneg ht.le (sub_nonneg.mpr hb)
    have he : cross (A+t • B) C=cross A C+t*cross B C := by dsimp [cross]; ring
    rw [he]
    dsimp [d] at htd
    nlinarith
  have hav : cross A (A+t • B)=t*cross A B := by dsimp [cross]; ring
  refine ⟨A+t • B,⟨1,t,by norm_num,ht.le,by simp [A,B]⟩,?_,?_⟩
  · apply (cone_cramer x p r (ne_of_gt hr) _).mpr
    change 0≤cross (A+t • B) C/cross A C ∧ 0≤cross A (A+t • B)/cross A C
    exact ⟨(div_pos hvc hac).le,(div_pos (hav ▸ mul_pos ht hab) hac).le⟩
  · rw [hav]
    exact mul_pos ht hab

/-- Positive actual fans cannot share their first endpoint unless their genuine side indices agree. -/
theorem positive_start_unique (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ)
    [CompactSpace (Ambient Γ)] (x p q r : ℍ) (g k : sides Γ x)
    (hp : p∈junctions Γ x) (hpg : p∈cellOverlap Γ x g) (hpk : p∈cellOverlap Γ x k)
    (hg : cone x (sideStart Γ h x g) (sideEnd Γ h x g)=cone x p q)
    (hk : cone x (sideStart Γ h x k) (sideEnd Γ h x k)=cone x p r)
    (hq : 0<determinant x p q) (hr : 0<determinant x p r) : g=k := by
  by_contra hne
  obtain ⟨v,hvg,hvk,hv⟩ := positive_cones_overlap x p q r hq hr
  have hv0 : v≠0 := by intro he; simpa [he,cross] using hv
  obtain ⟨z,hz,hzg,hzk,a,ha,he⟩ := cone_intersection_incidence Γ h x g k hne v hv0
    (hg.symm ▸ hvg) (hk.symm ▸ hvk)
  have hzp : z=p := by
    rw [cellOverlap_eq] at hzg hzk hpg hpk
    exact native_pair_subsingleton Γ h x g k g.property.1 k.property.1
      (fun hh => hne (Subtype.ext hh)) ⟨hzg.2,hzk.2⟩ ⟨hpg.2,hpk.2⟩
  rw [he,hzp] at hv
  have hh : cross (velocity x p 0) (a • velocity x p 0)=0 := by dsimp [cross]; ring
  rw [hh] at hv
  exact lt_irrefl _ hv

/-- Coherent first endpoint, selected from the actual two endpoints by positive determinant. -/
def first (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ)
    [CompactSpace (Ambient Γ)] (x : ℍ) (g : sides Γ x) : ℍ :=
  if 0<determinant x (sideStart Γ h x g) (sideEnd Γ h x g)
    then sideStart Γ h x g else sideEnd Γ h x g

/-- Coherent last endpoint, opposite to the first actual endpoint. -/
def last (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ)
    [CompactSpace (Ambient Γ)] (x : ℍ) (g : sides Γ x) : ℍ :=
  if 0<determinant x (sideStart Γ h x g) (sideEnd Γ h x g)
    then sideEnd Γ h x g else sideStart Γ h x g

/-- Orientation retains exactly the two actual endpoints, their overlap and their original cone. -/
theorem endpoints (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ)
    [CompactSpace (Ambient Γ)] (x : ℍ) (g : sides Γ x) :
    first Γ h x g≠last Γ h x g ∧
    junctions Γ x∩cellOverlap Γ x g={first Γ h x g,last Γ h x g} ∧
    cone x (sideStart Γ h x g) (sideEnd Γ h x g)=cone x (first Γ h x g) (last Γ h x g) ∧
    0<determinant x (first Γ h x g) (last Γ h x g) := by
  have hs := side_endpoints Γ h x g
  have hd := ThinPartTriangleSquareArea.side_determinant_ne Γ h x g
  by_cases hp : 0<determinant x (sideStart Γ h x g) (sideEnd Γ h x g)
  · simp only [first,last,if_pos hp]
    exact ⟨hs.1,hs.2.1,trivial,hp⟩
  · simp only [first,last,if_neg hp]
    refine ⟨hs.1.symm,hs.2.1.trans (by ext z; simp [or_comm]),?_,?_⟩
    · exact ThinPartAngularMeasure.cone_swap x _ _
    · rw [determinant_swap]
      exact neg_pos.mpr (lt_of_le_of_ne (le_of_not_gt hp) hd)

theorem first_mem (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ)
    [CompactSpace (Ambient Γ)] (x : ℍ) (g : sides Γ x) :
    first Γ h x g∈junctions Γ x∩cellOverlap Γ x g := by
  rw [(endpoints Γ h x g).2.1]
  exact mem_insert _ _

theorem last_mem (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ)
    [CompactSpace (Ambient Γ)] (x : ℍ) (g : sides Γ x) :
    last Γ h x g∈junctions Γ x∩cellOverlap Γ x g := by
  rw [(endpoints Γ h x g).2.1]
  exact mem_insert_of_mem _ (mem_singleton _)

/-- No two actual sides start at the same actual junction in the positive orientation. -/
theorem first_injective (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ)
    [CompactSpace (Ambient Γ)] (x : ℍ) : Function.Injective (first Γ h x) := by
  intro g k he
  apply positive_start_unique Γ h x (first Γ h x g) (last Γ h x g) (last Γ h x k) g k
    (first_mem Γ h x g).1 (first_mem Γ h x g).2
    (he.symm ▸ (first_mem Γ h x k).2) (endpoints Γ h x g).2.2.1
  · rw [he]
    exact (endpoints Γ h x k).2.2.1
  · exact (endpoints Γ h x g).2.2.2
  · rw [he]
    exact (endpoints Γ h x k).2.2.2

/-- The actual degree-two endpoint incidences give equal numbers of original sides and junctions. -/
theorem sides_card_junctions (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ)
    [CompactSpace (Ambient Γ)] (x : ℍ) : Nat.card (sides Γ x)=Nat.card (junctions Γ x) := by
  classical
  letI : Finite (sides Γ x) := (sides_finite Γ h x).to_subtype
  letI : Fintype (junctions Γ x) := (junctions_finite Γ h x).fintype
  have hc (z : junctions Γ x) : Nat.card (ThinPartJunctionCorners.incidentSides Γ x z.val)=2 := by
    obtain ⟨a,b,hab,hs⟩ := ThinPartJunctionCorners.incident_exactly_two Γ h x z.val z.property
    apply Nat.card_eq_two_iff.mpr
    refine ⟨a,b,hab,?_⟩
    ext c
    simp only [mem_insert_iff,mem_singleton_iff,mem_univ,iff_true]
    exact hs c
  have he := Nat.card_congr (ThinPartCellAreaCount.cornerIncidenceEquiv Γ h x)
  rw [Nat.card_prod,Nat.card_sigma] at he
  simp only [hc,Finset.sum_const,Finset.card_univ,smul_eq_mul] at he
  have hb : Nat.card Bool=2 := by simp [Nat.card_eq_fintype_card]
  rw [hb,← Nat.card_eq_fintype_card] at he
  omega

/-- The actual first endpoints biject with all actual junctions. -/
def firstEquiv (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ)
    [CompactSpace (Ambient Γ)] (x : ℍ) : sides Γ x ≃ junctions Γ x := by
  letI : Finite (junctions Γ x) := (junctions_finite Γ h x).to_subtype
  let f : sides Γ x → junctions Γ x := fun g => ⟨first Γ h x g,(first_mem Γ h x g).1⟩
  have hf : Function.Injective f := fun _ _ he => first_injective Γ h x (congrArg Subtype.val he)
  exact Equiv.ofBijective f ((Nat.bijective_iff_injective_and_card f).mpr
    ⟨hf,sides_card_junctions Γ h x⟩)

theorem firstEquiv_value (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ)
    [CompactSpace (Ambient Γ)] (x : ℍ) (g : sides Γ x) :
    (firstEquiv Γ h x g).val=first Γ h x g := rfl

/-- Every actual junction is also the last endpoint of an actual genuine side. -/
theorem last_surjective (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ)
    [CompactSpace (Ambient Γ)] (x : ℍ) :
    Function.Surjective (fun g : sides Γ x => (⟨last Γ h x g,(last_mem Γ h x g).1⟩ : junctions Γ x)) := by
  intro z
  let b := (firstEquiv Γ h x).symm z
  have hb : first Γ h x b=z.val := congrArg Subtype.val ((firstEquiv Γ h x).apply_symm_apply z)
  obtain ⟨a,c,hac,hs⟩ := ThinPartJunctionCorners.incident_exactly_two Γ h x z.val z.property
  have he : ∃ g : ThinPartJunctionCorners.incidentSides Γ x z.val,g.val≠b := by
    by_cases ha : a.val=b
    · refine ⟨c,?_⟩
      intro hc
      exact hac (Subtype.ext (ha.trans hc.symm))
    · exact ⟨a,ha⟩
  obtain ⟨g,hgb⟩ := he
  have hz : z.val∈({first Γ h x g.val,last Γ h x g.val} : Set ℍ) :=
    (endpoints Γ h x g.val).2.1 ▸ ⟨z.property,g.property⟩
  rcases (show z.val=first Γ h x g.val ∨ z.val=last Γ h x g.val by simpa using hz) with hf | hl
  · exact (hgb (first_injective Γ h x (hf.symm.trans hb.symm))).elim
  · exact ⟨g.val,Subtype.ext hl.symm⟩

/-- The actual last endpoints biject with the same complete actual junction set. -/
def lastEquiv (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ)
    [CompactSpace (Ambient Γ)] (x : ℍ) : sides Γ x ≃ junctions Γ x := by
  letI : Finite (sides Γ x) := (sides_finite Γ h x).to_subtype
  let f : sides Γ x → junctions Γ x := fun g => ⟨last Γ h x g,(last_mem Γ h x g).1⟩
  exact Equiv.ofBijective f ((Nat.bijective_iff_surjective_and_card f).mpr
    ⟨last_surjective Γ h x,sides_card_junctions Γ h x⟩)

theorem lastEquiv_value (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ)
    [CompactSpace (Ambient Γ)] (x : ℍ) (g : sides Γ x) :
    (lastEquiv Γ h x g).val=last Γ h x g := rfl

/-- The actual boundary successor is the unique side starting where this side ends. -/
def successor (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ)
    [CompactSpace (Ambient Γ)] (x : ℍ) : Equiv.Perm (sides Γ x) :=
  (lastEquiv Γ h x).trans (firstEquiv Γ h x).symm

theorem successor_endpoint (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ)
    [CompactSpace (Ambient Γ)] (x : ℍ) (g : sides Γ x) :
    first Γ h x (successor Γ h x g)=last Γ h x g :=
  congrArg Subtype.val ((firstEquiv Γ h x).apply_symm_apply (lastEquiv Γ h x g))

theorem successor_ne (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ)
    [CompactSpace (Ambient Γ)] (x : ℍ) (g : sides Γ x) : successor Γ h x g≠g := by
  intro he
  have hh := successor_endpoint Γ h x g
  rw [he] at hh
  exact (endpoints Γ h x g).1 hh

/-- Actual common-junction adjacency is exactly equality or one step in either boundary direction. -/
theorem adjacent_iff (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ)
    [CompactSpace (Ambient Γ)] (x : ℍ) (g k : sides Γ x) :
    ThinPartBoundaryConnected.adjacent Γ x g k ↔
      g=k ∨ successor Γ h x g=k ∨ successor Γ h x k=g := by
  constructor
  · rintro ⟨z,hz,hzg,hzk⟩
    have hg : z∈({first Γ h x g,last Γ h x g} : Set ℍ) :=
      (endpoints Γ h x g).2.1 ▸ ⟨hz,hzg⟩
    have hk : z∈({first Γ h x k,last Γ h x k} : Set ℍ) :=
      (endpoints Γ h x k).2.1 ▸ ⟨hz,hzk⟩
    simp only [mem_insert_iff,mem_singleton_iff] at hg hk
    rcases hg with hg | hg <;> rcases hk with hk | hk
    · exact Or.inl (first_injective Γ h x (hg.symm.trans hk))
    · exact Or.inr (Or.inr (first_injective Γ h x ((successor_endpoint Γ h x k).trans (hk.symm.trans hg))))
    · exact Or.inr (Or.inl (first_injective Γ h x ((successor_endpoint Γ h x g).trans (hg.symm.trans hk))))
    · exact Or.inl ((lastEquiv Γ h x).injective (Subtype.ext (hg.symm.trans hk)))
  · rintro (rfl | he | he)
    · exact ⟨first Γ h x g,(first_mem Γ h x g).1,(first_mem Γ h x g).2,(first_mem Γ h x g).2⟩
    · exact ⟨last Γ h x g,(last_mem Γ h x g).1,(last_mem Γ h x g).2,
        (congrArg (first Γ h x) he).symm.trans (successor_endpoint Γ h x g) ▸ (first_mem Γ h x k).2⟩
    · exact ThinPartBoundaryConnected.adjacent_symm Γ x k g
        ⟨last Γ h x k,(last_mem Γ h x k).1,(last_mem Γ h x k).2,
          (congrArg (first Γ h x) he).symm.trans (successor_endpoint Γ h x k) ▸ (first_mem Γ h x g).2⟩

/-- Geometric side-chain connectedness places every genuine side in one actual successor orbit. -/
theorem successor_sameCycle (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ)
    [CompactSpace (Ambient Γ)] (x : ℍ) (g k : sides Γ x) :
    (successor Γ h x).SameCycle g k := by
  have hc := ThinPartBoundaryConnected.sides_reachable Γ h x g k
  induction hc with
  | refl => exact Equiv.Perm.SameCycle.refl _ _
  | @tail b c hbc hstep ih =>
    rcases (adjacent_iff Γ h x b c).mp hstep with he | he | he
    · exact he ▸ ih
    · exact ih.trans ⟨1,by simpa only [zpow_one] using he⟩
    · exact ih.trans (Equiv.Perm.SameCycle.symm ⟨1,by simpa only [zpow_one] using he⟩)

/-- The actual coherently oriented native boundary permutation is one cycle. -/
theorem successor_isCycle (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ)
    [CompactSpace (Ambient Γ)] (x : ℍ) : (successor Γ h x).IsCycle := by
  obtain ⟨g,hg⟩ := ThinPartCellRadial.sides_nonempty Γ h x
  exact ⟨⟨g,hg⟩,successor_ne Γ h x ⟨g,hg⟩,fun {_} _ => successor_sameCycle Γ h x _ _⟩

/-- Every side is reached by a bounded number of positive actual boundary steps. -/
theorem successor_orbit (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ)
    [CompactSpace (Ambient Γ)] (x : ℍ) (g k : sides Γ x) :
    ∃ n<orderOf (successor Γ h x),((successor Γ h x)^n) g=k := by
  letI : Finite (sides Γ x) := (sides_finite Γ h x).to_subtype
  exact (successor_sameCycle Γ h x g k).exists_pow_eq'

/-- The actual single boundary cycle has odd permutation sign, using its derived twice-edge count. -/
theorem successor_sign (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ)
    [CompactSpace (Ambient Γ)] (x : ℍ) [Fintype (sides Γ x)] [DecidableEq (sides Γ x)] :
    Equiv.Perm.sign (successor Γ h x)= -1 := by
  have hs : (successor Γ h x).supportFinset=Finset.univ := by
    ext g
    simp only [Equiv.Perm.mem_supportFinset_iff,Finset.mem_univ,iff_true]
    exact successor_ne Γ h x g
  rw [(successor_isCycle Γ h x).sign,hs,Finset.card_univ,← Nat.card_eq_fintype_card,
    ThinPartCellGluing.sides_card_edges Γ h x]
  simp [pow_mul]

end Bolza.ThinPartBoundaryOrder
