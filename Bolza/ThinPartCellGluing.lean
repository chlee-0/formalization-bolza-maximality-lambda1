/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThinPartStarTransport
public import Mathlib.Topology.LocalAtTarget

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Bolza.ThinPartCellGluing
open Topology Set Metric MeasureTheory
open scoped UpperHalfPlane
open ThinPartFermi (Plane)
open ThinPartEmbeddedCollar ThinPartAmbientCharts ThinPartNativeDirichlet
open ThinPartBisectorMeasure ThinPartBisectorIntersections ThinPartCellSides ThinPartJunctionStars

/-- No genuine compact actual side can be paired to itself by inversion. -/
theorem side_inv_ne (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ)
    [CompactSpace (Ambient Γ)] (x : ℍ) (g : Γ) (hg : g∈sides Γ x) : g⁻¹≠g := by
  intro hi
  obtain ⟨G,a,b,hG,_,_,hab,_,hI,_,_,hJ⟩ := side_interval Γ h x g hg
  have ha : G a∈junctions Γ x ∩ cellOverlap Γ x g := by rw [hJ]; simp
  have hfa : (g : ℍ ≃ᵢ ℍ).symm (G a)=G b := by
    have hh := mem_image_of_mem (g : ℍ ≃ᵢ ℍ).symm ha
    rw [junction_overlap_paired Γ x g hg.1,hi,hJ] at hh
    rcases (show (g : ℍ ≃ᵢ ℍ).symm (G a)=G a ∨ (g : ℍ ≃ᵢ ℍ).symm (G a)=G b by simpa using hh) with hh | hh
    · have he := localDisjoint_free Γ h g⁻¹ (G a) hh
      exact False.elim (hg.1 (inv_eq_one.mp he))
    · exact hh
  let m : ℝ := (a+b)/2
  have hm : m∈Icc a b := by dsimp [m]; constructor <;> linarith
  have hmS : G m∈cellOverlap Γ x g := hI.symm ▸ mem_image_of_mem G hm
  have hfm := mem_image_of_mem (g : ℍ ≃ᵢ ℍ).symm hmS
  rw [cellOverlap_paired,hi,hI] at hfm
  obtain ⟨c,hc,hec⟩ := hfm
  have hd := (g : ℍ ≃ᵢ ℍ).symm.dist_eq (G m) (G a)
  rw [← hec,hfa,hG.dist_eq,hG.dist_eq,Real.dist_eq,Real.dist_eq,
    abs_of_nonpos (sub_nonpos.mpr hc.2),abs_of_nonneg (sub_nonneg.mpr hm.1)] at hd
  have hcm : c=m := by dsimp [m] at hd ⊢; linarith
  have hfix : (g : ℍ ≃ᵢ ℍ).symm (G m)=G m := by rw [← hec,hcm]
  exact hg.1 (inv_eq_one.mp (localDisjoint_free Γ h g⁻¹ (G m) hfix))

/-- The actual inverse pairing of genuine side indices. -/
def sideInverse (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (x : ℍ) (g : sides Γ x) : sides Γ x :=
  ⟨g.val⁻¹,side_inverse Γ x g.val g.property⟩

theorem sideInverse_involutive (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (x : ℍ) :
    Function.Involutive (sideInverse Γ x) := by
  intro g
  apply Subtype.ext
  exact inv_inv g.val

theorem sideInverse_ne (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ)
    [CompactSpace (Ambient Γ)] (x : ℍ) (g : sides Γ x) : sideInverse Γ x g≠g := by
  intro he
  exact side_inv_ne Γ h x g g.property (congrArg Subtype.val he)

/-- Outside junctions every original-cell quotient fiber is the literal paired-side identification or the same point. -/
theorem nonjunction_fiber (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ)
    [CompactSpace (Ambient Γ)] (x p q : ℍ) (hp : p∈cell Γ x) (hq : q∈cell Γ x)
    (hn : p∉junctions Γ x) :
    ambientProjection Γ p=ambientProjection Γ q ↔ q=p ∨
      ∃ g : sides Γ x,p∈openSide Γ x g.val ∧ q=(g.val : ℍ ≃ᵢ ℍ).symm p := by
  constructor
  · intro he
    obtain ⟨g,hgp⟩ := (ambientProjection_eq_iff Γ q p).mp he.symm
    by_cases hg : g=1
    · left
      simpa only [hg,OneMemClass.coe_one,IsometryEquiv.coe_one,id_eq] using hgp
    · have hstar : g∈star Γ x p := ⟨q,hq,hgp⟩
      have ho : p∈cellOverlap Γ x g := by
        rw [cellOverlap_eq]
        exact ⟨hp,(star_iff_equal Γ x p hp g).mp hstar⟩
      have hside : g∈sides Γ x := (side_iff_open_nonempty Γ h x g).mpr ⟨hg,p,ho,hn⟩
      right
      refine ⟨⟨g,hside⟩,⟨ho,hn⟩,?_⟩
      exact ((g : ℍ ≃ᵢ ℍ).symm_apply_apply q).symm.trans (congrArg (g : ℍ ≃ᵢ ℍ).symm hgp)
  · rintro (rfl | ⟨g,hg,rfl⟩)
    · rfl
    · exact (projection_invariant Γ g.val⁻¹ p).symm

/-- A genuine open side has just the two paired original-cell representatives in every actual quotient fiber. -/
theorem openSide_fiber (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ)
    [CompactSpace (Ambient Γ)] (x : ℍ) (g : sides Γ x) (p q : ℍ)
    (hp : p∈openSide Γ x g.val) (hq : q∈cell Γ x) :
    ambientProjection Γ p=ambientProjection Γ q ↔ q=p ∨ q=(g.val : ℍ ≃ᵢ ℍ).symm p := by
  have hpC : p∈cell Γ x := by have hh := hp.1; rw [cellOverlap_eq] at hh; exact hh.1
  rw [nonjunction_fiber Γ h x p q hpC hq hp.2]
  constructor
  · rintro (he | ⟨k,hk,he⟩)
    · exact Or.inl he
    · have hkg : k=g := by
        by_contra hn
        exact Set.disjoint_left.mp (openSides_disjoint Γ x k g k.property g.property
          (fun hh => hn (Subtype.ext hh))) hk hp
      exact Or.inr (hkg ▸ he)
  · rintro (he | he)
    · exact Or.inl he
    · exact Or.inr ⟨g,hp,he⟩

/-- Actual inverse partners are distinct points, by freeness rather than a side-count convention. -/
theorem paired_point_ne (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ) (x : ℍ)
    (g : sides Γ x) (p : ℍ) : (g.val : ℍ ≃ᵢ ℍ).symm p≠p := by
  intro he
  exact g.property.1 (inv_eq_one.mp (localDisjoint_free Γ h g.val⁻¹ p he))

/-- Projection is injective on each actual genuine open side, including all nonjunction points. -/
theorem openSide_projection_injective (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ)
    [CompactSpace (Ambient Γ)] (x : ℍ) (g : sides Γ x) :
    Set.InjOn (ambientProjection Γ) (openSide Γ x g.val) := by
  intro p hp q hq he
  have hqC : q∈cell Γ x := by have hh := hq.1; rw [cellOverlap_eq] at hh; exact hh.1
  rcases (openSide_fiber Γ h x g p q hp hqC).mp he with he | he
  · exact he.symm
  · have hqi : q∈openSide Γ x g.val⁻¹ := by
      rw [← openSide_paired Γ x g.val g.property]
      exact ⟨p,hp,he.symm⟩
    exact False.elim (Set.disjoint_left.mp (openSides_disjoint Γ x g.val⁻¹ g.val
      (side_inverse Γ x g.val g.property) g.property (side_inv_ne Γ h x g.val g.property)) hqi hq)

/-- The literal actual open quotient edge associated with a genuine side. -/
def edgeImage (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (x : ℍ) (g : sides Γ x) : Set (Ambient Γ) :=
  ambientProjection Γ '' openSide Γ x g.val

theorem edgeImage_nonempty (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ)
    [CompactSpace (Ambient Γ)] (x : ℍ) (g : sides Γ x) : (edgeImage Γ x g).Nonempty :=
  ((side_iff_open_nonempty Γ h x g.val).mp g.property).2.image _

/-- Actual paired sides give the same quotient edge point set. -/
theorem edgeImage_inverse (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (x : ℍ) (g : sides Γ x) :
    edgeImage Γ x (sideInverse Γ x g)=edgeImage Γ x g := by
  unfold edgeImage
  rw [show (sideInverse Γ x g).val=g.val⁻¹ from rfl,← openSide_paired Γ x g.val g.property,image_image]
  have he : (ambientProjection Γ ∘ (g.val : ℍ ≃ᵢ ℍ).symm)=ambientProjection Γ :=
    funext (projection_invariant Γ g.val⁻¹)
  change (ambientProjection Γ ∘ (g.val : ℍ ≃ᵢ ℍ).symm) '' openSide Γ x g.val=_
  rw [he]

/-- Projection of the whole actual closed cell, with its subspace topology. -/
def cellProjection (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (x : ℍ) : cell Γ x → Ambient Γ :=
  fun p => ambientProjection Γ p.val

theorem cellProjection_continuous (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (x : ℍ) :
    Continuous (cellProjection Γ x) := (ambientProjection_continuous Γ).comp continuous_subtypeVal

theorem cellProjection_surjective (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ) (x : ℍ) :
    Function.Surjective (cellProjection Γ x) := by
  intro Q
  obtain ⟨g,p,hp,hg⟩ := translates_cover Γ h x Q.out
  refine ⟨⟨p,hp⟩,?_⟩
  change ambientProjection Γ p=Q
  exact (projection_invariant Γ g p).symm.trans ((congrArg (ambientProjection Γ) hg).trans (Quotient.out_eq Q))

/-- The actual compact cell projection is a topological quotient map, with no assumed gluing theorem. -/
theorem cellProjection_quotient (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ)
    [CompactSpace (Ambient Γ)] (x : ℍ) : IsQuotientMap (cellProjection Γ x) := by
  letI : CompactSpace (cell Γ x) := isCompact_iff_compactSpace.mp (cell_compact Γ x)
  letI := ThinPartAmbientLocalTests.ambient_t2 Γ h
  exact (cellProjection_continuous Γ x).isClosedMap.isQuotientMap
    (cellProjection_continuous Γ x) (cellProjection_surjective Γ h x)

/-- The quotient of the actual compact closed cell by its literal native point identifications is the installed quotient surface. -/
def cellQuotientHomeomorph (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ)
    [CompactSpace (Ambient Γ)] (x : ℍ) :
    Quotient (Setoid.ker (cellProjection Γ x)) ≃ₜ Ambient Γ :=
  Topology.IsQuotientMap.homeomorph (f := ⟨cellProjection Γ x,cellProjection_continuous Γ x⟩)
    (cellProjection_quotient Γ h x)

theorem cellQuotientHomeomorph_mk (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ)
    [CompactSpace (Ambient Γ)] (x : ℍ) (p : cell Γ x) :
    cellQuotientHomeomorph Γ h x (Quotient.mk'' p)=ambientProjection Γ p.val := rfl

/-- Membership in genuine open sides determines the actual side index uniquely. -/
theorem openSide_unique (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (x p : ℍ) (g k : sides Γ x)
    (hg : p∈openSide Γ x g.val) (hk : p∈openSide Γ x k.val) : g=k := by
  by_contra hn
  exact Set.disjoint_left.mp (openSides_disjoint Γ x g.val k.val g.property k.property
    (fun hh => hn (Subtype.ext hh))) hg hk

/-- Actual projected open side images can meet only for the genuine inverse pair. -/
theorem edgeImage_inter_iff (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ)
    [CompactSpace (Ambient Γ)] (x : ℍ) (g k : sides Γ x) :
    (edgeImage Γ x g ∩ edgeImage Γ x k).Nonempty ↔ k=g ∨ k=sideInverse Γ x g := by
  constructor
  · rintro ⟨Q,⟨p,hp,hpQ⟩,q,hq,hqQ⟩
    have hqC : q∈cell Γ x := by have hh := hq.1; rw [cellOverlap_eq] at hh; exact hh.1
    rcases (openSide_fiber Γ h x g p q hp hqC).mp (hpQ.trans hqQ.symm) with he | he
    · exact Or.inl (openSide_unique Γ x q k g hq (he.symm ▸ hp))
    · have hqi : q∈openSide Γ x (sideInverse Γ x g).val := by
        rw [show (sideInverse Γ x g).val=g.val⁻¹ from rfl,← openSide_paired Γ x g.val g.property]
        exact ⟨p,hp,he.symm⟩
      exact Or.inr (openSide_unique Γ x q k (sideInverse Γ x g) hq hqi)
  · rintro (rfl | rfl)
    · simpa only [inter_self] using edgeImage_nonempty Γ h x k
    · rw [edgeImage_inverse]
      simpa only [inter_self] using edgeImage_nonempty Γ h x g

/-- Equality of actual open quotient edges is exactly the derived inverse side identification. -/
theorem edgeImage_eq_iff (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ)
    [CompactSpace (Ambient Γ)] (x : ℍ) (g k : sides Γ x) :
    edgeImage Γ x g=edgeImage Γ x k ↔ k=g ∨ k=sideInverse Γ x g := by
  constructor
  · intro he
    apply (edgeImage_inter_iff Γ h x g k).mp
    rw [he,inter_self]
    exact edgeImage_nonempty Γ h x k
  · rintro (rfl | rfl)
    · rfl
    · exact (edgeImage_inverse Γ x g).symm

/-- Finite quotient edge indices are the literal projected open side subsets, not a supplied pairing relation. -/
def edges (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (x : ℍ) : Set (Set (Ambient Γ)) := range (edgeImage Γ x)

theorem edges_finite (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ)
    [CompactSpace (Ambient Γ)] (x : ℍ) : (edges Γ x).Finite := by
  letI : Finite (sides Γ x) := (sides_finite Γ h x).to_subtype
  exact Set.finite_range _

/-- The actual projected open edge represented by a genuine side. -/
def edgeOfSide (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (x : ℍ) (g : sides Γ x) : edges Γ x :=
  ⟨edgeImage Γ x g,mem_range_self g⟩

/-- Distinct actual quotient open edges are disjoint point sets. -/
theorem edges_disjoint (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ)
    [CompactSpace (Ambient Γ)] (x : ℍ) (E F : edges Γ x) (hne : E≠F) : Disjoint E.val F.val := by
  obtain ⟨g,hg⟩ := E.property
  obtain ⟨k,hk⟩ := F.property
  apply Set.disjoint_left.mpr
  intro Q hQE hQF
  have hpair := (edgeImage_inter_iff Γ h x g k).mp ⟨Q,hg.symm ▸ hQE,hk.symm ▸ hQF⟩
  have he := (edgeImage_eq_iff Γ h x g k).mpr hpair
  exact hne (Subtype.ext (hg.symm.trans (he.trans hk)))

/-- Each actual open edge has precisely two distinct genuine side preimages. -/
theorem edgeOfSide_fiber_two (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ)
    [CompactSpace (Ambient Γ)] (x : ℍ) (E : edges Γ x) :
    Nat.card {g : sides Γ x | edgeOfSide Γ x g=E}=2 := by
  obtain ⟨g,hg⟩ := E.property
  have hgE : edgeOfSide Γ x g=E := Subtype.ext hg
  have hiE : edgeOfSide Γ x (sideInverse Γ x g)=E :=
    Subtype.ext ((edgeImage_inverse Γ x g).trans hg)
  let G : {a : sides Γ x | edgeOfSide Γ x a=E} := ⟨g,hgE⟩
  let K : {a : sides Γ x | edgeOfSide Γ x a=E} := ⟨sideInverse Γ x g,hiE⟩
  apply Nat.card_eq_two_iff.mpr
  refine ⟨G,K,fun he => sideInverse_ne Γ h x g (congrArg Subtype.val he).symm,?_⟩
  ext a
  simp only [mem_univ,iff_true,mem_insert_iff,mem_singleton_iff]
  have ha : edgeImage Γ x g=edgeImage Γ x a.val :=
    hg.trans (congrArg Subtype.val a.property).symm
  rcases (edgeImage_eq_iff Γ h x g a.val).mp ha with ha | ha
  · exact Or.inl (Subtype.ext ha)
  · exact Or.inr (Subtype.ext ha)

/-- Counting the literal two-side fibers gives twice the actual number of open quotient edges. -/
theorem sides_card_edges (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ)
    [CompactSpace (Ambient Γ)] (x : ℍ) : Nat.card (sides Γ x)=2*Nat.card (edges Γ x) := by
  letI : Fintype (sides Γ x) := (sides_finite Γ h x).fintype
  letI : Fintype (edges Γ x) := (edges_finite Γ h x).fintype
  classical
  calc
    Nat.card (sides Γ x)=Nat.card (Σ E : edges Γ x,{g : sides Γ x | edgeOfSide Γ x g=E}) :=
      Nat.card_congr (Equiv.sigmaFiberEquiv (edgeOfSide Γ x)).symm
    _ = ∑ E : edges Γ x,Nat.card {g : sides Γ x | edgeOfSide Γ x g=E} := Nat.card_sigma
    _ = ∑ _E : edges Γ x,2 := by
      apply Finset.sum_congr rfl
      intro E hE
      exact edgeOfSide_fiber_two Γ h x E
    _ = 2*Nat.card (edges Γ x) := by simp [Nat.card_eq_fintype_card,mul_comm]

/-- No nonjunction open-side point projects to an actual quotient junction class. -/
theorem openSide_not_vertex (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (x : ℍ) (g : sides Γ x)
    (p : ℍ) (hp : p∈openSide Γ x g.val) : ambientProjection Γ p∉quotientJunctions Γ x := by
  rintro ⟨q,hq,he⟩
  have hpC : p∈cell Γ x := by have hh := hp.1; rw [cellOverlap_eq] at hh; exact hh.1
  have hf : p∈cellFiber Γ x q := ⟨hpC,he.symm⟩
  rw [junction_fiber_eq Γ x q hq] at hf
  exact hp.2 hf.1

/-- The actual projected frontier outside its actual junction vertices is precisely the finite disjoint open edge cover. -/
theorem projected_boundary_edges (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ)
    [CompactSpace (Ambient Γ)] (x : ℍ) :
    ambientProjection Γ '' frontier (cell Γ x) \ quotientJunctions Γ x=⋃ E : edges Γ x,E.val := by
  ext Q
  constructor
  · rintro ⟨⟨p,hp,hpQ⟩,hQ⟩
    have hn : p∉junctions Γ x := fun hj => hQ ⟨p,hj,hpQ⟩
    rw [frontier_decomposition Γ h x] at hp
    rcases hp with hp | hp
    · exact False.elim (hn hp)
    obtain ⟨g,hg⟩ := mem_iUnion.mp hp
    obtain ⟨hgs,hp⟩ := mem_iUnion.mp hg
    exact mem_iUnion.mpr ⟨edgeOfSide Γ x ⟨g,hgs⟩,p,hp,hpQ⟩
  · intro hQ
    obtain ⟨E,hQ⟩ := mem_iUnion.mp hQ
    obtain ⟨g,hg⟩ := E.property
    obtain ⟨p,hp,hpQ⟩ := (hg.symm ▸ hQ : Q∈edgeImage Γ x g)
    refine ⟨⟨p,overlap_subset_frontier Γ h x g g.property.1 hp.1,hpQ⟩,?_⟩
    exact hpQ ▸ openSide_not_vertex Γ x g p hp

/-- An interior cell point has no other original-cell representative at its actual quotient point. -/
theorem interior_fiber_unique (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ)
    (x p q : ℍ) (hp : p∈interior (cell Γ x)) (hq : q∈cell Γ x)
    (he : ambientProjection Γ p=ambientProjection Γ q) : q=p := by
  obtain ⟨g,hg⟩ := (ambientProjection_eq_iff Γ q p).mp he.symm
  have hs : g∈star Γ x p := ⟨q,hq,hg⟩
  rw [interior_star_singleton Γ h x p hp,mem_singleton_iff] at hs
  simpa only [hs,OneMemClass.coe_one,IsometryEquiv.coe_one,id_eq] using hg

/-- The actual interior projection, before choosing any disk model. -/
def interiorProjection (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (x : ℍ) : interior (cell Γ x) → Ambient Γ :=
  fun p => ambientProjection Γ p.val

/-- The actual two-dimensional open cell is embedded and open in the installed quotient surface. -/
theorem interiorProjection_openEmbedding (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ) (x : ℍ) :
    IsOpenEmbedding (interiorProjection Γ x) := by
  apply IsOpenEmbedding.of_continuous_injective_isOpenMap
  · exact (ambientProjection_continuous Γ).comp continuous_subtypeVal
  · intro p q he
    exact Subtype.ext (interior_fiber_unique Γ h x p q p.property (interior_subset q.property) he).symm
  · exact (projection_localHomeomorph Γ h).isOpenMap.comp isOpen_interior.isOpenEmbedding_subtypeVal.isOpenMap

/-- The literal projection on a genuine open side with its subspace topology. -/
def openSideProjection (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (x : ℍ) (g : sides Γ x) :
    openSide Γ x g.val → Ambient Γ := fun p => ambientProjection Γ p.val

/-- Removing the actual vertex classes from the compact closed side derives a genuine embedding of its open part. -/
theorem openSideProjection_embedding (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ)
    [CompactSpace (Ambient Γ)] (x : ℍ) (g : sides Γ x) :
    IsEmbedding (openSideProjection Γ x g) := by
  let A : Set (Ambient Γ) := (quotientJunctions Γ x)ᶜ
  let F : cellOverlap Γ x g.val → Ambient Γ := fun p => ambientProjection Γ p.val
  letI : CompactSpace (cellOverlap Γ x g.val) := isCompact_iff_compactSpace.mp
    (ThinPartQuotientNullity.cellOverlap_compact Γ x g.val)
  letI := ThinPartAmbientLocalTests.ambient_t2 Γ h
  have hF : Continuous F := (ambientProjection_continuous Γ).comp continuous_subtypeVal
  let e : openSide Γ x g.val ≃ₜ F ⁻¹' A :=
    { toEquiv :=
        { toFun := fun p => ⟨⟨p.val,p.property.1⟩,openSide_not_vertex Γ x g p.val p.property⟩
          invFun := fun p => ⟨p.val.val,p.val.property,fun hp => p.property ⟨p.val.val,hp,rfl⟩⟩
          left_inv := fun p => rfl
          right_inv := fun p => rfl }
      continuous_toFun := (continuous_subtypeVal.subtype_mk _).subtype_mk _
      continuous_invFun := (continuous_subtypeVal.comp continuous_subtypeVal).subtype_mk _ }
  have hc : IsClosedMap (A.restrictPreimage F ∘ e) :=
    (hF.isClosedMap.restrictPreimage A).comp e.isClosedMap
  have hi : Function.Injective (A.restrictPreimage F ∘ e) := by
    intro p q he
    apply Subtype.ext
    exact openSide_projection_injective Γ h x g p.property q.property (congrArg Subtype.val he)
  have hemb := IsClosedEmbedding.of_continuous_injective_isClosedMap
    (hF.restrictPreimage.comp e.continuous) hi hc
  exact IsEmbedding.subtypeVal.comp hemb.isEmbedding

/-- Each genuine original open side is homeomorphic, through literal projection, to its actual open quotient edge. -/
def openEdgeHomeomorph (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ)
    [CompactSpace (Ambient Γ)] (x : ℍ) (g : sides Γ x) :
    openSide Γ x g.val ≃ₜ edgeImage Γ x g := by
  let f : openSide Γ x g.val → edgeImage Γ x g :=
    fun p => ⟨ambientProjection Γ p.val,p.val,p.property,rfl⟩
  have hf : Function.Bijective f := by
    constructor
    · intro p q he
      apply Subtype.ext
      exact openSide_projection_injective Γ h x g p.property q.property (congrArg Subtype.val he)
    · intro Q
      obtain ⟨p,hp,hpQ⟩ := Q.property
      exact ⟨⟨p,hp⟩,Subtype.ext hpQ⟩
  exact (Equiv.ofBijective f hf).toHomeomorphOfIsInducing
    ((openSideProjection_embedding Γ h x g).codRestrict (edgeImage Γ x g) (fun p => ⟨p.val,p.property,rfl⟩)).isInducing

/-- The actual quotient edge has a genuine open-interval model and actual vertex endpoints. -/
theorem edge_interval_homeomorph (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ)
    [CompactSpace (Ambient Γ)] (x : ℍ) (g : sides Γ x) :
    ∃ (G : ℝ → ℍ) (a b : ℝ), Isometry G ∧ a<b ∧
      (∃ e : Ioo a b ≃ₜ edgeImage Γ x g,∀ t,(e t).val=ambientProjection Γ (G t.val)) ∧
      ambientProjection Γ (G a)∈quotientJunctions Γ x ∧
      ambientProjection Γ (G b)∈quotientJunctions Γ x ∧
      Continuous (fun t : ℝ => ambientProjection Γ (G t)) ∧
      (∀ t∈Icc a b,ambientProjection Γ (G t)∈ambientProjection Γ '' cellOverlap Γ x g.val) := by
  obtain ⟨G,a,b,hG,hab,hclosed,hopen,hJ⟩ := side_open_interval Γ h x g.val g.property
  let f : Ioo a b → openSide Γ x g.val := fun t => ⟨G t.val,hopen.symm ▸ mem_image_of_mem G t.property⟩
  have hf : Function.Bijective f := by
    constructor
    · intro s t he
      exact Subtype.ext (hG.injective (congrArg Subtype.val he))
    · intro p
      have hp : p.val∈G '' Ioo a b := by rw [← hopen]; exact p.property
      obtain ⟨t,ht,he⟩ := hp
      exact ⟨⟨t,ht⟩,Subtype.ext he⟩
  have hemb : IsEmbedding (fun t : Ioo a b => G t.val) := hG.isEmbedding.comp IsEmbedding.subtypeVal
  let e := (Equiv.ofBijective f hf).toHomeomorphOfIsInducing
    (hemb.codRestrict (openSide Γ x g.val) (fun t => hopen.symm ▸ mem_image_of_mem G t.property)).isInducing
  have ha : G a∈junctions Γ x ∩ cellOverlap Γ x g.val := by rw [hJ]; simp
  have hb : G b∈junctions Γ x ∩ cellOverlap Γ x g.val := by rw [hJ]; simp
  exact ⟨G,a,b,hG,hab,⟨e.trans (openEdgeHomeomorph Γ h x g),fun t => rfl⟩,
    ⟨G a,ha.1,rfl⟩,⟨G b,hb.1,rfl⟩,(ambientProjection_continuous Γ).comp hG.continuous,
    fun t ht => ⟨G t,hclosed.symm ▸ mem_image_of_mem G ht,rfl⟩⟩

/-- The actual projected two-cell interior is disjoint from the entire projected frontier. -/
theorem projected_interior_boundary_disjoint (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ) (x : ℍ) :
    Disjoint (ambientProjection Γ '' interior (cell Γ x)) (ambientProjection Γ '' frontier (cell Γ x)) := by
  apply Set.disjoint_left.mpr
  rintro Q ⟨p,hp,hpQ⟩ ⟨q,hq,hqQ⟩
  have hqC : q∈cell Γ x := by
    rw [← (cell_closed Γ x).closure_eq]
    exact frontier_subset_closure hq
  have hqp := interior_fiber_unique Γ h x p q hp hqC (hpQ.trans hqQ.symm)
  exact hq.2 (hqp.symm ▸ hp)

/-- All actual quotient junction vertices lie on the projected cell frontier. -/
theorem quotient_vertices_frontier (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ) (x : ℍ) :
    quotientJunctions Γ x ⊆ ambientProjection Γ '' frontier (cell Γ x) := by
  rintro Q ⟨p,⟨hp,g,k,hg,hk,hgk,he⟩,rfl⟩
  have ho : p∈cellOverlap Γ x g := by rw [cellOverlap_eq]; exact ⟨hp,he.1⟩
  exact ⟨p,overlap_subset_frontier Γ h x g hg ho,rfl⟩

/-- The installed quotient is the actual interior together with its finite vertices and projected genuine open edges. -/
theorem quotient_cell_cover (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ)
    [CompactSpace (Ambient Γ)] (x : ℍ) :
    (univ : Set (Ambient Γ))=ambientProjection Γ '' interior (cell Γ x) ∪
      quotientJunctions Γ x ∪ ⋃ E : edges Γ x,E.val := by
  symm
  apply Set.eq_univ_iff_forall.mpr
  intro Q
  obtain ⟨p,hp⟩ := cellProjection_surjective Γ h x Q
  change ambientProjection Γ p.val=Q at hp
  by_cases hi : p.val∈interior (cell Γ x)
  · exact Or.inl (Or.inl ⟨p.val,hi,hp⟩)
  · by_cases hv : Q∈quotientJunctions Γ x
    · exact Or.inl (Or.inr hv)
    · right
      rw [← projected_boundary_edges Γ h x]
      exact ⟨⟨p.val,⟨subset_closure p.property,hi⟩,hp⟩,hv⟩

/-- The actual interior, finite vertex set and distinct projected open edges form disjoint geometric cells. -/
theorem quotient_cells_disjoint (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ)
    [CompactSpace (Ambient Γ)] (x : ℍ) :
    Disjoint (ambientProjection Γ '' interior (cell Γ x)) (quotientJunctions Γ x) ∧
      ∀ E : edges Γ x,Disjoint (ambientProjection Γ '' interior (cell Γ x)) E.val ∧
        Disjoint (quotientJunctions Γ x) E.val := by
  have hb := projected_interior_boundary_disjoint Γ h x
  refine ⟨hb.mono_right (quotient_vertices_frontier Γ h x),?_⟩
  intro E
  obtain ⟨g,hg⟩ := E.property
  have hE : E.val ⊆ ambientProjection Γ '' frontier (cell Γ x) := by
    intro Q hQ
    obtain ⟨p,hp,hpQ⟩ := (hg.symm ▸ hQ : Q∈edgeImage Γ x g)
    exact ⟨p,overlap_subset_frontier Γ h x g g.property.1 hp.1,hpQ⟩
  refine ⟨hb.mono_right hE,Set.disjoint_left.mpr ?_⟩
  intro Q hQV hQE
  obtain ⟨p,hp,hpQ⟩ := (hg.symm ▸ hQE : Q∈edgeImage Γ x g)
  exact openSide_not_vertex Γ x g p hp (hpQ.symm ▸ hQV)

end Bolza.ThinPartCellGluing
