/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThinPartCellSides

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Bolza.ThinPartJunctionNormals
open Topology Set Metric
open scoped UpperHalfPlane
open ThinPartFermi (Plane)
open ThinPartNativeHalfspaces ThinPartCellSegments ThinPartCellSides
open ThinPartEmbeddedCollar ThinPartAmbientCharts ThinPartBisectorIntersections
open ThinPartBisectorMeasure

/-- Literal pairing of real plane coordinates. -/
def dot (n v : Plane) : ℝ := n.1*v.1+n.2*v.2

/-- The second coordinate relative to a direction, without selecting a chart or angle. -/
def cross (n v : Plane) : ℝ := n.1*v.2-n.2*v.1

/-- Actual coefficients of the two variable terms of the distance cut. -/
def normal (x y : ℍ) : Plane := (2*(x.im*y.re-y.im*x.re),y.im-x.im)

/-- The negative of the actual cut at its center; it is positive for distinct anchors. -/
def weight (x y : ℍ) : ℝ := -cut x y (coordinates x)

/-- Actual cut coefficients normalized by the strictly positive center weight. -/
def unitNormal (x y : ℍ) : Plane := ((normal x y).1/weight x y,(normal x y).2/weight x y)

def centerDirection (x p : ℍ) : Plane := coordinates x-coordinates p

def key (x p y : ℍ) : ℝ := cross (unitNormal x y) (centerDirection x p)

/-- Actual nonidentity cuts active at the specified upstairs point. -/
def active (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (x p : ℍ) : Set Γ :=
  {g | g≠1 ∧ dist p x=dist p ((g : ℍ ≃ᵢ ℍ) x)}

theorem cut_difference (x y : ℍ) (P Q : Plane) :
    cut x y Q-cut x y P=dot (normal x y) (Q-P) := by
  dsimp [cut,dot,normal]
  ring

theorem weight_pos (x y : ℍ) (hy : y≠x) : 0<weight x y := by
  have hle : cut x y (coordinates x)≤0 := (distance_le_iff_cut x x y).mp (by simp)
  have hne : cut x y (coordinates x)≠0 := by
    intro he
    have hh := (distance_eq_iff_cut x x y).mpr he
    have hz : dist x y=0 := by simpa only [dist_self] using hh.symm
    exact hy (dist_eq_zero.mp hz).symm
  exact neg_pos.mpr (lt_of_le_of_ne hle hne)

theorem normalized_cut (x y p : ℍ) (hp : dist p x=dist p y) (Q : Plane) :
    cut x y Q/weight x y=dot (unitNormal x y) (Q-coordinates p) := by
  have hh := cut_difference x y (coordinates p) Q
  rw [(distance_eq_iff_cut p x y).mp hp,sub_zero] at hh
  rw [hh]
  dsimp [dot,unitNormal]
  ring

/-- Every actual normalized active normal has value -1 toward the actual center. -/
theorem normalized_center (x y p : ℍ) (hy : y≠x) (hp : dist p x=dist p y) :
    dot (unitNormal x y) (centerDirection x p) = -1 := by
  dsimp only [centerDirection]
  rw [← normalized_cut x y p hp]
  have hw : weight x y≠0 := ne_of_gt (weight_pos x y hy)
  change cut x y (coordinates x)/(-cut x y (coordinates x)) = -1
  have hc : cut x y (coordinates x)≠0 := neg_ne_zero.mp hw
  field_simp [hc]

theorem centerDirection_ne (x y p : ℍ) (hy : y≠x) (hp : dist p x=dist p y) :
    centerDirection x p≠0 := by
  intro he
  have hh := normalized_center x y p hy hp
  rw [he] at hh
  norm_num [dot] at hh

theorem dot_segment (n m v : Plane) (t : ℝ) :
    dot ((1-t) • n+t • m) v=(1-t)*dot n v+t*dot m v := by dsimp [dot]; ring

theorem cross_segment (n m v : Plane) (t : ℝ) :
    cross ((1-t) • n+t • m) v=(1-t)*cross n v+t*cross m v := by dsimp [cross]; ring

/-- Pairing and cross coordinate determine the actual normal when the center direction is nonzero. -/
theorem normal_ext (n m v : Plane) (hv : v≠0)
    (hd : dot n v=dot m v) (hc : cross n v=cross m v) : n=m := by
  have hn : v.1^2+v.2^2≠0 := by
    intro he
    have h1 : v.1=0 := by nlinarith [sq_nonneg v.1,sq_nonneg v.2]
    have h2 : v.2=0 := by nlinarith [sq_nonneg v.1,sq_nonneg v.2]
    exact hv (Prod.ext h1 h2)
  have h1 : (n.1-m.1)*(v.1^2+v.2^2)=0 := by
    dsimp [dot,cross] at hd hc
    linear_combination v.1*hd+v.2*hc
  have h2 : (n.2-m.2)*(v.1^2+v.2^2)=0 := by
    dsimp [dot,cross] at hd hc
    linear_combination v.2*hd-v.1*hc
  exact Prod.ext (sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_right hn))
    (sub_eq_zero.mp ((mul_eq_zero.mp h2).resolve_right hn))

/-- Equal normalized actual active normals give the same full actual bisector. -/
theorem equal_normal_bisectors (x y z p : ℍ) (hy : y≠x) (hz : z≠x)
    (hpy : dist p x=dist p y) (hpz : dist p x=dist p z)
    (he : unitNormal x y=unitNormal x z) :
    {q : ℍ | dist q x=dist q y}={q : ℍ | dist q x=dist q z} := by
  ext q
  rw [mem_setOf_eq,mem_setOf_eq,distance_eq_iff_cut,distance_eq_iff_cut]
  have hh : cut x y (coordinates q)/weight x y=cut x z (coordinates q)/weight x z := by
    rw [normalized_cut x y p hpy,normalized_cut x z p hpz,he]
  constructor
  · intro hc
    rw [hc,zero_div] at hh
    exact (div_eq_zero_iff.mp hh.symm).resolve_right (ne_of_gt (weight_pos x z hz))
  · intro hc
    rw [hc,zero_div] at hh
    exact (div_eq_zero_iff.mp hh).resolve_right (ne_of_gt (weight_pos x y hy))

/-- Distinct native active elements have distinct scalar coordinates on the normalized affine line. -/
theorem key_injOn (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ) (x p : ℍ) :
    InjOn (fun g : Γ => key x p ((g : ℍ ≃ᵢ ℍ) x)) (active Γ x p) := by
  intro g hg k hk he
  have hy := orbit_anchor_ne Γ h x g hg.1
  have hz := orbit_anchor_ne Γ h x k hk.1
  have hv := centerDirection_ne x ((g : ℍ ≃ᵢ ℍ) x) p hy hg.2
  have hn := normal_ext (unitNormal x ((g : ℍ ≃ᵢ ℍ) x))
    (unitNormal x ((k : ℍ ≃ᵢ ℍ) x)) (centerDirection x p) hv
    ((normalized_center x _ p hy hg.2).trans (normalized_center x _ p hz hk.2).symm) he
  by_contra hne
  exact native_bisectors_ne Γ h x g k hg.1 hk.1 hne
    (equal_normal_bisectors x _ _ p hy hz hg.2 hk.2 hn)

theorem active_finite (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ)
    [CompactSpace (Ambient Γ)] (x p : ℍ) (hp : p∈ThinPartNativeDirichlet.cell Γ x) :
    (active Γ x p).Finite :=
  (ThinPartNativeDirichlet.active_finite Γ h x).subset (fun g hg => ⟨p,hp,hg.2⟩)

/-- Every actual junction supplies two distinct extreme active cuts, obtained from finite scalar order. -/
theorem extreme_active (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ)
    [CompactSpace (Ambient Γ)] (x p : ℍ) (hp : p∈junctions Γ x) :
    ∃ g k : Γ, g∈active Γ x p ∧ k∈active Γ x p ∧ g≠k ∧
      key x p ((g : ℍ ≃ᵢ ℍ) x)<key x p ((k : ℍ ≃ᵢ ℍ) x) ∧
      ∀ a∈active Γ x p, key x p ((g : ℍ ≃ᵢ ℍ) x)≤key x p ((a : ℍ ≃ᵢ ℍ) x) ∧
        key x p ((a : ℍ ≃ᵢ ℍ) x)≤key x p ((k : ℍ ≃ᵢ ℍ) x) := by
  obtain ⟨hpD,a,b,ha,hb,hab,he⟩ := hp
  have ha' : a∈active Γ x p := ⟨ha,he.1⟩
  have hb' : b∈active Γ x p := ⟨hb,he.2⟩
  have hf := active_finite Γ h x p hpD
  obtain ⟨g,hg,hmin⟩ := Set.exists_min_image (active Γ x p) (fun g : Γ => key x p ((g : ℍ ≃ᵢ ℍ) x)) hf ⟨a,ha'⟩
  obtain ⟨k,hk,hmax⟩ := Set.exists_max_image (active Γ x p) (fun g : Γ => key x p ((g : ℍ ≃ᵢ ℍ) x)) hf ⟨a,ha'⟩
  have hne : g≠k := by
    intro hgk
    have heq : key x p ((a : ℍ ≃ᵢ ℍ) x)=key x p ((b : ℍ ≃ᵢ ℍ) x) := by
      have h1 := hmin a ha'; have h2 := hmin b hb'
      have h3 := hmax a ha'; have h4 := hmax b hb'
      rw [hgk] at h1 h2
      linarith
    exact hab (key_injOn Γ h x p ha' hb' heq)
  refine ⟨g,k,hg,hk,hne,lt_of_le_of_ne (hmin k hk) ?_,fun a ha => ⟨hmin a ha,hmax a ha⟩⟩
  exact fun heq => hne (key_injOn Γ h x p hg hk heq)

/-- All intermediate active normalized normals are actual convex combinations of the extremes. -/
theorem normal_between (x p y z w : ℍ) (hy : y≠x) (hz : z≠x) (hw : w≠x)
    (hpy : dist p x=dist p y) (hpz : dist p x=dist p z) (hpw : dist p x=dist p w)
    (hyz : key x p y<key x p z) (hl : key x p y≤key x p w) (hu : key x p w≤key x p z) :
    ∃ t : ℝ, 0≤t ∧ t≤1 ∧ (key x p y<key x p w → 0<t) ∧
      (key x p w<key x p z → t<1) ∧
      unitNormal x w=(1-t) • unitNormal x y+t • unitNormal x z := by
  let t := (key x p w-key x p y)/(key x p z-key x p y)
  have hd : 0<key x p z-key x p y := sub_pos.mpr hyz
  refine ⟨t,div_nonneg (sub_nonneg.mpr hl) hd.le,
    (div_le_one hd).mpr (by linarith),?_,?_,?_⟩
  · intro hh; exact div_pos (sub_pos.mpr hh) hd
  · intro hh; exact (div_lt_one hd).mpr (by linarith)
  · apply normal_ext _ _ (centerDirection x p) (centerDirection_ne x y p hy hpy)
    · rw [dot_segment,normalized_center x w p hw hpw,normalized_center x y p hy hpy,
        normalized_center x z p hz hpz]
      ring
    · rw [cross_segment]
      change key x p w=(1-t)*key x p y+t*key x p z
      dsimp [t]
      field_simp
      <;> ring

/-- The same normalized combination holds for the actual distance cuts at every upstairs point. -/
theorem cut_between (x p y z w : ℍ) (hy : y≠x) (hz : z≠x) (hw : w≠x)
    (hpy : dist p x=dist p y) (hpz : dist p x=dist p z) (hpw : dist p x=dist p w)
    (hyz : key x p y<key x p z) (hl : key x p y≤key x p w) (hu : key x p w≤key x p z) :
    ∃ t : ℝ, 0≤t ∧ t≤1 ∧ (key x p y<key x p w → 0<t) ∧
      (key x p w<key x p z → t<1) ∧ ∀ q : ℍ,
      cut x w (coordinates q)/weight x w=
        (1-t)*(cut x y (coordinates q)/weight x y)+t*(cut x z (coordinates q)/weight x z) := by
  obtain ⟨t,ht,ht',hl',hu',he⟩ := normal_between x p y z w hy hz hw hpy hpz hpw hyz hl hu
  refine ⟨t,ht,ht',hl',hu',fun q => ?_⟩
  rw [normalized_cut x w p hpw,normalized_cut x y p hpy,normalized_cut x z p hpz,he,dot_segment]

/-- A nonextreme active overlap is the literal singleton junction, not a genuine side. -/
theorem nonextreme_singleton (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ) (x p : ℍ)
    (hpD : p∈ThinPartNativeDirichlet.cell Γ x) (g k a : Γ)
    (hg : g∈active Γ x p) (hk : k∈active Γ x p) (ha : a∈active Γ x p)
    (hkey : key x p ((g : ℍ ≃ᵢ ℍ) x)<key x p ((k : ℍ ≃ᵢ ℍ) x))
    (hl : key x p ((g : ℍ ≃ᵢ ℍ) x)≤key x p ((a : ℍ ≃ᵢ ℍ) x))
    (hu : key x p ((a : ℍ ≃ᵢ ℍ) x)≤key x p ((k : ℍ ≃ᵢ ℍ) x))
    (hag : a≠g) (hak : a≠k) : cellOverlap Γ x a={p} := by
  have hy := orbit_anchor_ne Γ h x g hg.1
  have hz := orbit_anchor_ne Γ h x k hk.1
  have hw := orbit_anchor_ne Γ h x a ha.1
  have hl' : key x p ((g : ℍ ≃ᵢ ℍ) x)<key x p ((a : ℍ ≃ᵢ ℍ) x) :=
    lt_of_le_of_ne hl (fun he => hag (key_injOn Γ h x p ha hg he.symm))
  have hu' : key x p ((a : ℍ ≃ᵢ ℍ) x)<key x p ((k : ℍ ≃ᵢ ℍ) x) :=
    lt_of_le_of_ne hu (fun he => hak (key_injOn Γ h x p ha hk he))
  obtain ⟨t,ht,ht',hlt,hupp,he⟩ := cut_between x p _ _ _ hy hz hw hg.2 hk.2 ha.2 hkey hl hu
  have htpos := hlt hl'
  have hton := hupp hu'
  ext q
  rw [cellOverlap_eq,mem_inter_iff,mem_setOf_eq,mem_singleton_iff]
  constructor
  · rintro ⟨hqD,hqa⟩
    have hf := he q
    rw [(distance_eq_iff_cut q x _).mp hqa,zero_div] at hf
    have hFg : cut x ((g : ℍ ≃ᵢ ℍ) x) (coordinates q)/weight x ((g : ℍ ≃ᵢ ℍ) x)≤0 :=
      div_nonpos_of_nonpos_of_nonneg ((distance_le_iff_cut q x _).mp (hqD g)) (weight_pos x _ hy).le
    have hFk : cut x ((k : ℍ ≃ᵢ ℍ) x) (coordinates q)/weight x ((k : ℍ ≃ᵢ ℍ) x)≤0 :=
      div_nonpos_of_nonpos_of_nonneg ((distance_le_iff_cut q x _).mp (hqD k)) (weight_pos x _ hz).le
    have hmg := mul_nonpos_of_nonneg_of_nonpos (sub_pos.mpr hton).le hFg
    have hmk := mul_nonpos_of_nonneg_of_nonpos htpos.le hFk
    have hzg : cut x ((g : ℍ ≃ᵢ ℍ) x) (coordinates q)/weight x ((g : ℍ ≃ᵢ ℍ) x)=0 := by
      have hh : (1-t)*(cut x ((g : ℍ ≃ᵢ ℍ) x) (coordinates q)/weight x ((g : ℍ ≃ᵢ ℍ) x))=0 := by linarith
      exact (mul_eq_zero.mp hh).resolve_left (ne_of_gt (sub_pos.mpr hton))
    have hzk : cut x ((k : ℍ ≃ᵢ ℍ) x) (coordinates q)/weight x ((k : ℍ ≃ᵢ ℍ) x)=0 := by
      have hh : t*(cut x ((k : ℍ ≃ᵢ ℍ) x) (coordinates q)/weight x ((k : ℍ ≃ᵢ ℍ) x))=0 := by linarith
      exact (mul_eq_zero.mp hh).resolve_left (ne_of_gt htpos)
    have hqg := (distance_eq_iff_cut q x _).mpr
      ((div_eq_zero_iff.mp hzg).resolve_right (ne_of_gt (weight_pos x _ hy)))
    have hqk := (distance_eq_iff_cut q x _).mpr
      ((div_eq_zero_iff.mp hzk).resolve_right (ne_of_gt (weight_pos x _ hz)))
    have hgk : g≠k := by intro hh; subst k; exact (lt_irrefl _ hkey)
    exact native_pair_subsingleton Γ h x g k hg.1 hk.1 hgk ⟨hqg,hqk⟩ ⟨hg.2,hk.2⟩
  · rintro rfl
    exact ⟨hpD,ha.2⟩

/-- At most the two extreme active native cuts can be genuine sides incident at a junction. -/
theorem junction_incident_subset_two (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ)
    [CompactSpace (Ambient Γ)] (x p : ℍ) (hp : p∈junctions Γ x) :
    ∃ g k : Γ, g∈active Γ x p ∧ k∈active Γ x p ∧ g≠k ∧ incident Γ x p ⊆ {g,k} := by
  have hpD := hp.1
  obtain ⟨g,k,hg,hk,hgk,hkey,hbounds⟩ := extreme_active Γ h x p hp
  refine ⟨g,k,hg,hk,hgk,?_⟩
  intro a ha
  by_contra hn
  have hne : a≠g ∧ a≠k := by simpa only [mem_insert_iff,mem_singleton_iff,not_or] using hn
  have hap : a∈active Γ x p := by
    have hpa := ha.2
    rw [cellOverlap_eq] at hpa
    exact ⟨ha.1.1,hpa.2⟩
  have hs := nonextreme_singleton Γ h x p hpD g k a hg hk hap hkey
    (hbounds a hap).1 (hbounds a hap).2 hne.1 hne.2
  obtain ⟨_,u,v,hu,hv,huv⟩ := ha.1
  rw [hs,mem_singleton_iff] at hu hv
  exact huv (hu.trans hv.symm)

/-- An actual rational anchor strictly between the previous lower and right normalized normals. -/
def middleAnchor : ℍ := ⟨⟨3/5,4/5⟩,by norm_num⟩

/-- Actual equal-distance rational anchors instantiate both extreme keys and a strict middle normal. -/
theorem genuine_normal_interval :
    key upperAnchor UpperHalfPlane.I lowerAnchor=0 ∧
      key upperAnchor UpperHalfPlane.I middleAnchor=2 ∧
      key upperAnchor UpperHalfPlane.I rightAnchor=4 ∧
      cut upperAnchor middleAnchor (coordinates UpperHalfPlane.I)=0 ∧
      unitNormal upperAnchor middleAnchor=
        (1/2:ℝ) • unitNormal upperAnchor lowerAnchor+(1/2:ℝ) • unitNormal upperAnchor rightAnchor := by
  norm_num [key,cross,unitNormal,weight,normal,centerDirection,coordinates,cut,
    upperAnchor,lowerAnchor,middleAnchor,rightAnchor,UpperHalfPlane.I]

end Bolza.ThinPartJunctionNormals
