/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThinPartJunctionNormals

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Bolza.ThinPartJunctionIncidence
open Topology Set Metric
open scoped UpperHalfPlane
open ThinPartNativeHalfspaces ThinPartCellSegments ThinPartCellSides ThinPartSideInterior
open ThinPartEmbeddedCollar ThinPartAmbientCharts ThinPartBisectorIntersections
open ThinPartBisectorMeasure ThinPartJunctionNormals

/-- The selected actual extremes imply all active distance inequalities, at every upstairs point. -/
theorem two_cuts_imply_active (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ) (x p : ℍ)
    (g k : Γ) (hg : g∈active Γ x p) (hk : k∈active Γ x p)
    (hkey : key x p ((g : ℍ ≃ᵢ ℍ) x)<key x p ((k : ℍ ≃ᵢ ℍ) x))
    (hb : ∀ a∈active Γ x p, key x p ((g : ℍ ≃ᵢ ℍ) x)≤key x p ((a : ℍ ≃ᵢ ℍ) x) ∧
      key x p ((a : ℍ ≃ᵢ ℍ) x)≤key x p ((k : ℍ ≃ᵢ ℍ) x))
    (q : ℍ) (hqg : dist q x≤dist q ((g : ℍ ≃ᵢ ℍ) x))
    (hqk : dist q x≤dist q ((k : ℍ ≃ᵢ ℍ) x)) :
    ∀ a∈active Γ x p, dist q x≤dist q ((a : ℍ ≃ᵢ ℍ) x) := by
  intro a ha
  have hy := orbit_anchor_ne Γ h x g hg.1
  have hz := orbit_anchor_ne Γ h x k hk.1
  have hw := orbit_anchor_ne Γ h x a ha.1
  obtain ⟨t,ht,ht',_,_,he⟩ := cut_between x p _ _ _ hy hz hw hg.2 hk.2 ha.2 hkey (hb a ha).1 (hb a ha).2
  have hFg : cut x ((g : ℍ ≃ᵢ ℍ) x) (coordinates q)/weight x ((g : ℍ ≃ᵢ ℍ) x)≤0 :=
    div_nonpos_of_nonpos_of_nonneg ((distance_le_iff_cut q x _).mp hqg) (weight_pos x _ hy).le
  have hFk : cut x ((k : ℍ ≃ᵢ ℍ) x) (coordinates q)/weight x ((k : ℍ ≃ᵢ ℍ) x)≤0 :=
    div_nonpos_of_nonpos_of_nonneg ((distance_le_iff_cut q x _).mp hqk) (weight_pos x _ hz).le
  have hFa : cut x ((a : ℍ ≃ᵢ ℍ) x) (coordinates q)/weight x ((a : ℍ ≃ᵢ ℍ) x)≤0 := by
    rw [he q]
    exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ht') hFg)
      (mul_nonpos_of_nonneg_of_nonpos ht hFk)
  have hh := mul_nonpos_of_nonpos_of_nonneg hFa (weight_pos x _ hw).le
  rw [div_mul_cancel₀ _ (ne_of_gt (weight_pos x _ hw))] at hh
  exact (distance_le_iff_cut q x _).mpr hh

/-- On the full actual bisector line, arbitrarily near a common point one direction strictly
satisfies the distinct second cut. Strict coordinate betweenness supplies the sign change. -/
theorem line_near_negative (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ) (x p : ℍ)
    (g k : Γ) (hg : g∈active Γ x p) (hk : k∈active Γ x p) (hgk : g≠k)
    (e : ℝ) (he : 0<e) :
    ∃ q : ℍ, q∈ball p e ∧ q≠p ∧ dist q x=dist q ((g : ℍ ≃ᵢ ℍ) x) ∧
      cut x ((k : ℍ ≃ᵢ ℍ) x) (coordinates q)<0 := by
  obtain ⟨G,hG,_,hr,_,_,ho⟩ := bisector_ordered_model Γ x ((g : ℍ ≃ᵢ ℍ) x)
    (orbit_anchor_ne Γ h x g hg.1)
  obtain ⟨r,hrp⟩ := (show p∈range G by rw [hr]; exact hg.2)
  have hline (s : ℝ) : dist (G s) x=dist (G s) ((g : ℍ ≃ᵢ ℍ) x) := by
    have hh : G s∈range G := mem_range_self s
    rwa [hr] at hh
  have hl : r-e/2<r := by linarith
  have hu : r<r+e/2 := by linarith
  have hnearL : G (r-e/2)∈ball p e := by
    rw [← hrp]
    change dist (G (r-e/2)) (G r)<e
    rw [hG.dist_eq,Real.dist_eq,show r-e/2-r= -e/2 by ring,
      abs_of_neg (by linarith : -e/2<0)]
    linarith
  have hnearR : G (r+e/2)∈ball p e := by
    rw [← hrp]
    change dist (G (r+e/2)) (G r)<e
    rw [hG.dist_eq,Real.dist_eq,show r+e/2-r=e/2 by ring,abs_of_pos (half_pos he)]
    linarith
  have hneL : G (r-e/2)≠p := by
    rw [← hrp]
    exact fun hh => (ne_of_lt hl) (hG.injective hh)
  have hneR : G (r+e/2)≠p := by
    rw [← hrp]
    exact fun hh => (ne_of_gt hu) (hG.injective hh)
  by_cases hL : cut x ((k : ℍ ≃ᵢ ℍ) x) (coordinates (G (r-e/2)))<0
  · exact ⟨_,hnearL,hneL,hline _,hL⟩
  by_cases hR : cut x ((k : ℍ ≃ᵢ ℍ) x) (coordinates (G (r+e/2)))<0
  · exact ⟨_,hnearR,hneR,hline _,hR⟩
  have hL0 : cut x ((k : ℍ ≃ᵢ ℍ) x) (coordinates (G (r-e/2)))≠0 := by
    intro hh
    exact hneL (native_pair_subsingleton Γ h x g k hg.1 hk.1 hgk
      ⟨hline _,(distance_eq_iff_cut _ x _).mpr hh⟩ ⟨hg.2,hk.2⟩)
  have hLpos : 0<cut x ((k : ℍ ≃ᵢ ℍ) x) (coordinates (G (r-e/2))) :=
    lt_of_le_of_ne (le_of_not_gt hL) (Ne.symm hL0)
  obtain ⟨a,b,ha,hb,hab,hcomb⟩ := ho (r-e/2) r (r+e/2) hl hu
  have hb' : b<1 := by linarith
  have hh := congrArg (cut x ((k : ℍ ≃ᵢ ℍ) x)) hcomb
  rw [show a=1-b by linarith,cut_segment,hrp,(distance_eq_iff_cut p x _).mp hk.2] at hh
  have hpos := mul_pos (sub_pos.mpr hb') hLpos
  have hnonneg := mul_nonneg hb.le (le_of_not_gt hR)
  linarith

/-- If two actual active cuts imply all active constraints, each bounds a genuine side.
Inactive constraints are controlled by the proved finite strict-comparison ball. -/
theorem two_cuts_genuine (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ)
    [CompactSpace (Ambient Γ)] (x p : ℍ) (hpD : p∈ThinPartNativeDirichlet.cell Γ x)
    (g k : Γ) (hg : g∈active Γ x p) (hk : k∈active Γ x p) (hgk : g≠k)
    (hcone : ∀ q : ℍ, dist q x≤dist q ((g : ℍ ≃ᵢ ℍ) x) →
      dist q x≤dist q ((k : ℍ ≃ᵢ ℍ) x) →
      ∀ a∈active Γ x p, dist q x≤dist q ((a : ℍ ≃ᵢ ℍ) x)) : g∈sides Γ x := by
  classical
  obtain ⟨boundRadius,_,hS,hd⟩ := whole_finite_constraints Γ h x
  let S : Finset Γ := hS.toFinset
  let T : Finset Γ := S.filter (fun a => a∉active Γ x p)
  have hd' : ThinPartNativeDirichlet.cell Γ x=
      {q | ∀ a∈S, dist q x≤dist q ((a : ℍ ≃ᵢ ℍ) x)} := by
    simpa only [S,Set.Finite.mem_toFinset] using hd
  have hstrict : ∀ a∈T, a≠1 → dist p x<dist p ((a : ℍ ≃ᵢ ℍ) x) := by
    intro a ha ha1
    have hna : a∉active Γ x p := (Finset.mem_filter.mp ha).2
    exact lt_of_le_of_ne (hpD a) (fun he => hna ⟨ha1,he⟩)
  obtain ⟨e,he,hball⟩ := finite_strict_ball Γ x p T hstrict
  obtain ⟨q,hqnear,hqp,hqg,hqk⟩ := line_near_negative Γ h x p g k hg hk hgk e he
  have hqk' : dist q x≤dist q ((k : ℍ ≃ᵢ ℍ) x) := (distance_le_iff_cut q x _).mpr hqk.le
  have hqD : q∈ThinPartNativeDirichlet.cell Γ x := by
    rw [hd']
    intro a haS
    by_cases ha1 : a=1
    · subst a
      simp
    by_cases haa : a∈active Γ x p
    · exact hcone q hqg.le hqk' a haa
    · exact (hball q hqnear a (Finset.mem_filter.mpr ⟨haS,haa⟩) ha1).le
  refine ⟨hg.1,p,q,?_,?_,Ne.symm hqp⟩
  · rw [cellOverlap_eq]
    exact ⟨hpD,hg.2⟩
  · rw [cellOverlap_eq]
    exact ⟨hqD,hqg⟩

/-- Each actual junction has exactly two distinct incident genuine sides, with no valence assumption. -/
theorem junction_exactly_two (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ)
    [CompactSpace (Ambient Γ)] (x p : ℍ) (hp : p∈junctions Γ x) :
    ∃ g k : Γ, g≠k ∧ incident Γ x p={g,k} := by
  obtain ⟨g,k,hg,hk,hgk,hkey,hbounds⟩ := extreme_active Γ h x p hp
  have hcone := two_cuts_imply_active Γ h x p g k hg hk hkey hbounds
  have hgs := two_cuts_genuine Γ h x p hp.1 g k hg hk hgk hcone
  have hks := two_cuts_genuine Γ h x p hp.1 k g hk hg (Ne.symm hgk)
    (fun q hqk hqg => hcone q hqg hqk)
  have hsub : incident Γ x p ⊆ {g,k} := by
    intro a ha
    by_contra hn
    have hne : a≠g ∧ a≠k := by simpa only [mem_insert_iff,mem_singleton_iff,not_or] using hn
    have hpa := ha.2
    rw [cellOverlap_eq] at hpa
    have hap : a∈active Γ x p := ⟨ha.1.1,hpa.2⟩
    have hs := nonextreme_singleton Γ h x p hp.1 g k a hg hk hap hkey
      (hbounds a hap).1 (hbounds a hap).2 hne.1 hne.2
    obtain ⟨_,u,v,hu,hv,huv⟩ := ha.1
    rw [hs,mem_singleton_iff] at hu hv
    exact huv (hu.trans hv.symm)
  refine ⟨g,k,hgk,Subset.antisymm hsub ?_⟩
  intro a ha
  rcases (show a=g ∨ a=k by simpa only [mem_insert_iff,mem_singleton_iff] using ha) with rfl | rfl
  · refine ⟨hgs,?_⟩
    rw [cellOverlap_eq]
    exact ⟨hp.1,hg.2⟩
  · refine ⟨hks,?_⟩
    rw [cellOverlap_eq]
    exact ⟨hp.1,hk.2⟩

/-- The finite frontier decomposition has no junction left unattached to a positive side. -/
theorem junction_on_side (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ)
    [CompactSpace (Ambient Γ)] (x p : ℍ) (hp : p∈junctions Γ x) :
    ∃ g∈sides Γ x, p∈cellOverlap Γ x g := by
  obtain ⟨g,k,_,he⟩ := junction_exactly_two Γ h x p hp
  have hg : g∈incident Γ x p := by rw [he]; simp
  exact ⟨g,hg.1,hg.2⟩

/-- The entire actual frontier is the finite union of genuine closed sides. -/
theorem frontier_eq_sides (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ)
    [CompactSpace (Ambient Γ)] (x : ℍ) :
    frontier (ThinPartNativeDirichlet.cell Γ x)=⋃ g∈sides Γ x, cellOverlap Γ x g := by
  ext p
  constructor
  · intro hp
    rw [frontier_decomposition Γ h x] at hp
    rcases hp with hj | ho
    · obtain ⟨g,hg,hp⟩ := junction_on_side Γ h x p hj
      exact mem_iUnion.mpr ⟨g,mem_iUnion.mpr ⟨hg,hp⟩⟩
    · obtain ⟨g,hg⟩ := mem_iUnion.mp ho
      obtain ⟨hgs,hp⟩ := mem_iUnion.mp hg
      exact mem_iUnion.mpr ⟨g,mem_iUnion.mpr ⟨hgs,hp.1⟩⟩
  · intro hp
    obtain ⟨g,hg⟩ := mem_iUnion.mp hp
    obtain ⟨hgs,hp⟩ := mem_iUnion.mp hg
    exact overlap_subset_frontier Γ h x g hgs.1 hp

end Bolza.ThinPartJunctionIncidence
