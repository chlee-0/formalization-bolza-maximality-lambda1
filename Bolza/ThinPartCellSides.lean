/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThinPartSideInterior

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Bolza.ThinPartCellSides
open Topology Set Metric
open scoped UpperHalfPlane ContDiff Manifold
open ThinPartFermiPaths ThinPartHyperbolicDistance ThinPartBisectorGeodesics
open ThinPartNativeHalfspaces ThinPartCellSegments ThinPartSideInterior
open ThinPartEmbeddedCollar ThinPartAmbientCharts ThinPartBisectorIntersections
open ThinPartBisectorMeasure
local notation "R" => 𝓘(ℝ, ℝ)
local notation "C" => 𝓘(ℝ, ℂ)

/-- Genuine sides are literal nonidentity overlaps containing two distinct upstairs points. -/
def sides (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (x : ℍ) : Set Γ :=
  {g | g≠1 ∧ ∃ p q : ℍ, p∈cellOverlap Γ x g ∧ q∈cellOverlap Γ x g ∧ p≠q}

/-- The portion of an actual overlap after removing the actual double-active junctions. -/
def openSide (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (x : ℍ) (g : Γ) : Set ℍ :=
  cellOverlap Γ x g \ junctions Γ x

/-- Literal genuine side incidence at an upstairs point, with no valence condition assumed. -/
def incident (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (x p : ℍ) : Set Γ :=
  {g | g∈sides Γ x ∧ p∈cellOverlap Γ x g}

/-- Only finitely many genuine sides occur for a compact native quotient. -/
theorem sides_finite (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ)
    [CompactSpace (Ambient Γ)] (x : ℍ) : (sides Γ x).Finite := by
  apply (ThinPartNativeDirichlet.active_finite Γ h x).subset
  rintro g ⟨_,p,q,hp,_,_⟩
  rw [cellOverlap_eq] at hp
  exact ⟨p,hp.1,hp.2⟩

/-- A genuine side has a positive minimizing interval and exactly its two endpoint junctions. -/
theorem side_interval (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ)
    [CompactSpace (Ambient Γ)] (x : ℍ) (g : Γ) (hg : g∈sides Γ x) :
    ∃ (G : ℝ → ℍ) (a b : ℝ), Isometry G ∧ ContMDiff R C ω G ∧
      range G={p | dist p x=dist p ((g : ℍ ≃ᵢ ℍ) x)} ∧ a<b ∧
      parameters Γ x G=Icc a b ∧ cellOverlap Γ x g=G '' Icc a b ∧
      (∀ s t : ℝ, conformalPathLength (fun u => G ((1-u)*s+u*t))=edist (G s) (G t)) ∧
      (∀ r∈Icc a b, G r∈junctions Γ x ↔ r=a ∨ r=b) ∧
      junctions Γ x ∩ cellOverlap Γ x g={G a,G b} := by
  obtain ⟨hg1,p,q,hp,hq,hpq⟩ := hg
  obtain ⟨G,a,b,hG,hGa,hr,hab,he,him,hlen,hj,hJ⟩ :=
    overlap_endpoint_incidence Γ h x g hg1 ⟨p,hp⟩
  have hne : a≠b := by
    intro hab'
    have hs : cellOverlap Γ x g={G b} := by simpa only [hab',Icc_self,image_singleton] using him
    rw [hs,mem_singleton_iff] at hp hq
    exact hpq (hp.trans hq.symm)
  exact ⟨G,a,b,hG,hGa,hr,lt_of_le_of_ne hab hne,he,him,hlen,hj,hJ⟩

/-- A nonidentity overlap is a genuine side exactly when it has a nonjunction point. -/
theorem side_iff_open_nonempty (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ)
    [CompactSpace (Ambient Γ)] (x : ℍ) (g : Γ) :
    g∈sides Γ x ↔ g≠1 ∧ (openSide Γ x g).Nonempty := by
  constructor
  · intro hg
    have hg1 := hg.1
    obtain ⟨G,a,b,hG,_,_,hab,_,him,_,hj,_⟩ := side_interval Γ h x g hg
    have hl : a<(a+b)/2 := by linarith
    have hu : (a+b)/2<b := by linarith
    refine ⟨hg1,G ((a+b)/2),?_,?_⟩
    · rw [him]
      exact mem_image_of_mem G ⟨hl.le,hu.le⟩
    · intro hh
      rcases (hj _ ⟨hl.le,hu.le⟩).mp hh with he | he <;> linarith
  · rintro ⟨hg, p,hp,hn⟩
    by_contra hs
    have hsub : (cellOverlap Γ x g).Subsingleton := by
      intro u hu v hv
      by_contra huv
      exact hs ⟨hg,u,v,hu,hv,huv⟩
    obtain ⟨G,a,b,hG,_,_,hab,_,him,_,hj,_⟩ := overlap_endpoint_incidence Γ h x g hg ⟨p,hp⟩
    have ha : G a∈cellOverlap Γ x g := him.symm ▸ mem_image_of_mem G ⟨le_rfl,hab⟩
    have hja : G a∈junctions Γ x := (hj a ⟨le_rfl,hab⟩).mpr (Or.inl rfl)
    exact hn ((hsub ha hp) ▸ hja)

/-- The whole nonjunction part of a genuine side is its actual open parameter interval. -/
theorem side_open_interval (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ)
    [CompactSpace (Ambient Γ)] (x : ℍ) (g : Γ) (hg : g∈sides Γ x) :
    ∃ (G : ℝ → ℍ) (a b : ℝ), Isometry G ∧ a<b ∧
      cellOverlap Γ x g=G '' Icc a b ∧ openSide Γ x g=G '' Ioo a b ∧
      junctions Γ x ∩ cellOverlap Γ x g={G a,G b} := by
  obtain ⟨G,a,b,hG,_,_,hab,_,him,_,hj,hJ⟩ := side_interval Γ h x g hg
  refine ⟨G,a,b,hG,hab,him,?_,hJ⟩
  ext p
  constructor
  · rintro ⟨hp,hn⟩
    obtain ⟨r,hr,rfl⟩ := him ▸ hp
    have hne := not_or.mp (mt (hj r hr).mpr hn)
    exact ⟨r,⟨lt_of_le_of_ne hr.1 (Ne.symm hne.1),lt_of_le_of_ne hr.2 hne.2⟩,rfl⟩
  · rintro ⟨r,hr,rfl⟩
    refine ⟨him.symm ▸ mem_image_of_mem G ⟨hr.1.le,hr.2.le⟩,?_⟩
    intro hh
    rcases (hj r ⟨hr.1.le,hr.2.le⟩).mp hh with he | he <;> linarith [hr.1,hr.2]

/-- The two endpoint junctions of a genuine side are distinct. -/
theorem side_two_junctions (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ)
    [CompactSpace (Ambient Γ)] (x : ℍ) (g : Γ) (hg : g∈sides Γ x) :
    ∃ p q : ℍ, p≠q ∧ junctions Γ x ∩ cellOverlap Γ x g={p,q} := by
  obtain ⟨G,a,b,hG,hab,_,_,hJ⟩ := side_open_interval Γ h x g hg
  exact ⟨G a,G b,fun he => (ne_of_lt hab) (hG.injective he),hJ⟩

/-- Actual inverse motion preserves genuine positive sides. -/
theorem side_inverse (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (x : ℍ) (g : Γ) (hg : g∈sides Γ x) :
    g⁻¹∈sides Γ x := by
  obtain ⟨hg1,p,q,hp,hq,hpq⟩ := hg
  refine ⟨by simpa only [ne_eq,inv_eq_one] using hg1,
    (g : ℍ ≃ᵢ ℍ).symm p,(g : ℍ ≃ᵢ ℍ).symm q,?_,?_,?_⟩
  · rw [← cellOverlap_paired]
    exact mem_image_of_mem _ hp
  · rw [← cellOverlap_paired]
    exact mem_image_of_mem _ hq
  · exact fun he => hpq ((g : ℍ ≃ᵢ ℍ).symm.injective he)

theorem side_inverse_iff (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (x : ℍ) (g : Γ) :
    g⁻¹∈sides Γ x ↔ g∈sides Γ x := by
  constructor
  · intro hg
    simpa only [inv_inv] using side_inverse Γ x g⁻¹ hg
  · exact side_inverse Γ x g

/-- Pairwise disjointness concerns actual open side portions, not their endpoints. -/
theorem openSides_disjoint (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (x : ℍ) (g k : Γ)
    (hg : g∈sides Γ x) (hk : k∈sides Γ x) (hgk : g≠k) :
    Disjoint (openSide Γ x g) (openSide Γ x k) :=
  overlap_interiors_disjoint Γ x g k hg.1 hk.1 hgk

/-- Inverse motion pairs the actual open intervals as well as the closed sides. -/
theorem openSide_paired (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (x : ℍ) (g : Γ) (hg : g∈sides Γ x) :
    (g : ℍ ≃ᵢ ℍ).symm '' openSide Γ x g=openSide Γ x g⁻¹ :=
  overlap_interior_paired Γ x g hg.1

theorem incident_finite (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ)
    [CompactSpace (Ambient Γ)] (x p : ℍ) : (incident Γ x p).Finite :=
  (sides_finite Γ h x).subset (fun _ hg => hg.1)

/-- An active nonidentity equality cannot be an ambient interior point of the cell. -/
theorem active_not_interior (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (x p : ℍ) (g : Γ)
    (hgx : (g : ℍ ≃ᵢ ℍ) x≠x) (hp : dist p x=dist p ((g : ℍ ≃ᵢ ℍ) x)) :
    p∉interior (ThinPartNativeDirichlet.cell Γ x) := by
  intro hi
  let y := (g : ℍ ≃ᵢ ℍ) x
  let z0 : Icc (0:ℝ) 1 := ⟨0,by constructor <;> norm_num⟩
  have hz0 : pathPoint p y z0=p := pathPoint_start p y
  have ho : IsOpen (pathPoint p y ⁻¹' interior (ThinPartNativeDirichlet.cell Γ x)) :=
    isOpen_interior.preimage (pathPoint_continuous p y)
  obtain ⟨e,he,hball⟩ := Metric.isOpen_iff.mp ho z0 (by simpa only [mem_preimage,hz0] using hi)
  let t : ℝ := min (e/2) (1/2)
  have ht : 0<t := lt_min (half_pos he) (by norm_num)
  have ht1 : t≤1 := (min_le_right _ _).trans (by norm_num)
  have hte : t<e := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  let zt : Icc (0:ℝ) 1 := ⟨t,ht.le,ht1⟩
  have hzt : zt∈ball z0 e := by
    change dist t 0<e
    simpa only [Real.dist_eq,sub_zero,abs_of_pos ht] using hte
  have hD : pathPoint p y zt∈ThinPartNativeDirichlet.cell Γ x := interior_subset (hball hzt)
  have hpos : 0<cut x y (coordinates y) := by
    apply lt_of_not_ge
    intro hc
    have hh := (distance_le_iff_cut y x y).mpr hc
    have hd : 0<dist y x := dist_pos.mpr hgx
    simp only [dist_self] at hh
    linarith
  have hp0 := (distance_eq_iff_cut p x y).mp hp
  have hcut := (distance_le_iff_cut (pathPoint p y zt) x y).mp (hD g)
  rw [coordinates_pathPoint,cut_segment,hp0] at hcut
  have hm : 0<t*cut x y (coordinates y) := mul_pos ht hpos
  change (1-t)*0+t*cut x y (coordinates y)≤0 at hcut
  linarith

/-- Every nonidentity actual cell overlap lies in the actual topological frontier. -/
theorem overlap_subset_frontier (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ)
    (x : ℍ) (g : Γ) (hg : g≠1) :
    cellOverlap Γ x g ⊆ frontier (ThinPartNativeDirichlet.cell Γ x) := by
  intro p hp
  rw [cellOverlap_eq] at hp
  change p∈closure (ThinPartNativeDirichlet.cell Γ x) \ interior (ThinPartNativeDirichlet.cell Γ x)
  exact ⟨subset_closure hp.1,active_not_interior Γ x p g (orbit_anchor_ne Γ h x g hg) hp.2⟩

/-- Compact native cell frontiers are exactly their nonidentity active overlaps. -/
theorem frontier_iff_overlap (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ)
    [CompactSpace (Ambient Γ)] (x p : ℍ) :
    p∈frontier (ThinPartNativeDirichlet.cell Γ x) ↔ ∃ g : Γ, g≠1 ∧ p∈cellOverlap Γ x g := by
  constructor
  · intro hp
    obtain ⟨boundRadius,_,hS,hd⟩ := whole_finite_constraints Γ h x
    let S : Finset Γ := hS.toFinset
    have hd' : ThinPartNativeDirichlet.cell Γ x=
        {u | ∀ g∈S, dist u x≤dist u ((g : ℍ ≃ᵢ ℍ) x)} := by
      simpa only [S,Set.Finite.mem_toFinset] using hd
    obtain ⟨g,hg⟩ := mem_iUnion.mp (frontier_subset_finiteBisectors Γ x S hd' hp)
    obtain ⟨hg1,he⟩ := mem_iUnion.mp hg
    refine ⟨g,hg1,?_⟩
    rw [cellOverlap_eq]
    have hpD : p∈ThinPartNativeDirichlet.cell Γ x := by
      rw [← (ThinPartNativeDirichlet.cell_closed Γ x).closure_eq]
      exact frontier_subset_closure hp
    exact ⟨hpD,he⟩
  · rintro ⟨g,hg,hp⟩
    exact overlap_subset_frontier Γ h x g hg hp

/-- The frontier is the finite junction set together with the disjoint genuine open side intervals. -/
theorem frontier_decomposition (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ)
    [CompactSpace (Ambient Γ)] (x : ℍ) :
    frontier (ThinPartNativeDirichlet.cell Γ x)=junctions Γ x ∪ ⋃ g∈sides Γ x, openSide Γ x g := by
  ext p
  constructor
  · intro hp
    by_cases hj : p∈junctions Γ x
    · exact Or.inl hj
    · obtain ⟨g,hg,ho⟩ := (frontier_iff_overlap Γ h x p).mp hp
      exact Or.inr (mem_iUnion.mpr ⟨g,mem_iUnion.mpr
        ⟨(side_iff_open_nonempty Γ h x g).mpr ⟨hg,p,ho,hj⟩,ho,hj⟩⟩)
  · rintro (⟨hpD,g,k,hg,hk,hgk,he⟩ | hp)
    · apply overlap_subset_frontier Γ h x g hg
      rw [cellOverlap_eq]
      exact ⟨hpD,he.1⟩
    · obtain ⟨g,hg⟩ := mem_iUnion.mp hp
      obtain ⟨hgs,hp⟩ := mem_iUnion.mp hg
      exact overlap_subset_frontier Γ h x g hgs.1 hp.1

/-- Every finite exact distance-cut description must include every genuine side element. -/
theorem sides_subset_description (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ)
    [CompactSpace (Ambient Γ)] (x : ℍ) (S : Finset Γ)
    (hd : ThinPartNativeDirichlet.cell Γ x=
      {u | ∀ g∈S, dist u x≤dist u ((g : ℍ ≃ᵢ ℍ) x)}) : sides Γ x ⊆ (S : Set Γ) := by
  intro g hg
  obtain ⟨hg1,p,hp,hn⟩ := (side_iff_open_nonempty Γ h x g).mp hg
  by_contra hgn
  have hi := strict_interior Γ x p S hd (fun k hk hk1 =>
    overlap_nonjunction_strict Γ x p g hg1 hp hn k hk1 (fun he => hgn (he ▸ hk)))
  rw [cellOverlap_eq] at hp
  exact active_not_interior Γ x p g (orbit_anchor_ne Γ h x g hg1) hp.2 hi

/-- A genuine cyclic midpoint is on an actual overlap and frontier, without compactness. -/
theorem genuine_cyclic_frontier :
    ∃ g : periodGroup 1, g≠1 ∧
      verticalLine 0 (1/2)∈cellOverlap (periodGroup 1) (verticalLine 0 0) g ∧
      verticalLine 0 (1/2)∈frontier (ThinPartNativeDirichlet.cell (periodGroup 1) (verticalLine 0 0)) := by
  let g : periodGroup 1 := ⟨shiftEquiv 1 1,(periodGroup_iff 1 _).mpr ⟨1,by norm_num⟩⟩
  have he (n : ℤ) : shiftEquiv 1 n (verticalLine 0 0)=verticalLine 0 n := by
    simp only [verticalLine,zero_vadd,shiftEquiv_apply]
    simpa only [zero_add] using (ThinPartFermiQuotient.lift_add 1 0 0 n).symm
  have hG := (verticalLine_laws 0).1
  have hg : g≠1 := by
    intro hh
    have hx := congrArg (fun k : periodGroup 1 => (k : ℍ ≃ᵢ ℍ) (verticalLine 0 0)) hh
    change shiftEquiv 1 1 (verticalLine 0 0)=verticalLine 0 0 at hx
    rw [show shiftEquiv 1 1 (verticalLine 0 0)=verticalLine 0 1 by simpa using he 1] at hx
    have hn := hG.injective hx
    norm_num at hn
  have hpD : verticalLine 0 (1/2)∈ThinPartNativeDirichlet.cell (periodGroup 1) (verticalLine 0 0) := by
    intro k
    obtain ⟨n,hn⟩ := (periodGroup_iff 1 (k : ℍ ≃ᵢ ℍ)).mp k.property
    rw [hn,he,hG.dist_eq,hG.dist_eq,Real.dist_eq,Real.dist_eq]
    norm_num only [sub_zero,abs_of_pos (by norm_num : (0:ℝ)<1/2)]
    have hint : n≤0 ∨ 1≤n := by omega
    rcases hint with hn | hn
    · have hn' : (n:ℝ)≤0 := by exact_mod_cast hn
      rw [abs_of_nonneg (by linarith)]
      linarith
    · have hn' : (1:ℝ)≤n := by exact_mod_cast hn
      rw [abs_of_nonpos (by linarith)]
      linarith
  have hp : verticalLine 0 (1/2)∈cellOverlap (periodGroup 1) (verticalLine 0 0) g := by
    rw [cellOverlap_eq]
    refine ⟨hpD,?_⟩
    change dist (verticalLine 0 (1/2)) (verticalLine 0 0)=
      dist (verticalLine 0 (1/2)) (shiftEquiv 1 1 (verticalLine 0 0))
    rw [show shiftEquiv 1 1 (verticalLine 0 0)=verticalLine 0 1 by simpa using he 1,
      hG.dist_eq,hG.dist_eq]
    norm_num [Real.dist_eq]
  exact ⟨g,hg,hp,overlap_subset_frontier (periodGroup 1) (cyclic_localDisjoint 1)
    (verticalLine 0 0) g hg hp⟩

end Bolza.ThinPartCellSides
