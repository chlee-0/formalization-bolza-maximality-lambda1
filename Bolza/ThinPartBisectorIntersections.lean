/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThinPartCellSegments

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Bolza.ThinPartBisectorIntersections
open Topology Set Metric
open scoped UpperHalfPlane
open ThinPartFermi ThinPartEmbeddedCollar ThinPartAmbientCharts ThinPartNativeHalfspaces

/-- Positive upper heights make the real coordinate injective on each actual real-center circle. -/
theorem circle_same_re_unique (u v : ℍ) (a radiusSq : ℝ) (hre : u.re=v.re)
    (hu : (u.re-a)^2+u.im^2=radiusSq) (hv : (v.re-a)^2+v.im^2=radiusSq) : u=v := by
  have hs : u.im^2=v.im^2 := by rw [hre] at hu; linarith
  exact UpperHalfPlane.ext (Complex.ext hre ((sq_eq_sq₀ u.im_pos.le v.im_pos.le).mp hs))

/-- Two real-center circles with different centers meet upstairs in at most one point. -/
theorem circle_intersection_unique (u v : ℍ) (a b radiusSq otherSq : ℝ) (hab : a≠b)
    (hu : (u.re-a)^2+u.im^2=radiusSq) (hv : (v.re-a)^2+v.im^2=radiusSq)
    (hu' : (u.re-b)^2+u.im^2=otherSq) (hv' : (v.re-b)^2+v.im^2=otherSq) : u=v := by
  have hp : (b-a)*(u.re-v.re)=0 := by nlinarith
  have hre : u.re=v.re := sub_eq_zero.mp ((mul_eq_zero.mp hp).resolve_left (sub_ne_zero.mpr hab.symm))
  exact circle_same_re_unique u v a radiusSq hre hu hv

/-- The checked literal center encodes the two anchor coordinates. -/
theorem circle_center_anchor (x y : ℍ) (hy : y.im≠x.im) :
    x.im*(y.re-circleCenter x y)=y.im*(x.re-circleCenter x y) := by
  dsimp [circleCenter]
  field_simp [sub_ne_zero.mpr hy]
  <;> ring

/-- The checked literal radius identifies the positive reflected-anchor scale. -/
theorem circle_radius_anchor (x y : ℍ) (hy : y.im≠x.im) :
    circleRadiusSq x y*x.im=y.im*((x.re-circleCenter x y)^2+x.im^2) := by
  dsimp [circleRadiusSq,circleCenter]
  field_simp [sub_ne_zero.mpr hy]
  <;> ring

/-- For a fixed first anchor, one circle center and radius determine the second anchor. -/
theorem circle_anchor_injective (x y z : ℍ) (hy : y.im≠x.im) (hz : z.im≠x.im)
    (hc : circleCenter x y=circleCenter x z) (hr : circleRadiusSq x y=circleRadiusSq x z) : y=z := by
  have hD : 0<(x.re-circleCenter x z)^2+x.im^2 := by positivity
  have hyR := circle_radius_anchor x y hy
  have hzR := circle_radius_anchor x z hz
  rw [hc,hr] at hyR
  have him : y.im=z.im := mul_right_cancel₀ (ne_of_gt hD) (hyR.symm.trans hzR)
  have hyC := circle_center_anchor x y hy
  have hzC := circle_center_anchor x z hz
  rw [hc,him] at hyC
  have hre : y.re=z.re := mul_left_cancel₀ x.im_ne_zero (by nlinarith [hyC,hzC])
  exact UpperHalfPlane.ext (Complex.ext hre him)

/-- Distinct common-anchor hyperbolic bisectors meet in at most one actual upstairs point.
Coincident anchors are excluded explicitly; no generic-position premise is imposed. -/
theorem bisector_intersection_subsingleton (x y z : ℍ) (hy : y≠x) (hz : z≠x) (hyz : y≠z) :
    {p : ℍ | dist p x=dist p y ∧ dist p x=dist p z}.Subsingleton := by
  intro u hu v hv
  by_cases hyh : y.im=x.im
  · have hyr : y.re≠x.re := fun he => hy (UpperHalfPlane.ext (Complex.ext he hyh))
    have huV := (bisector_vertical u x y hyh hyr).mp hu.1
    have hvV := (bisector_vertical v x y hyh hyr).mp hv.1
    by_cases hzh : z.im=x.im
    · have hzr : z.re≠x.re := fun he => hz (UpperHalfPlane.ext (Complex.ext he hzh))
      have hzV := (bisector_vertical u x z hzh hzr).mp hu.2
      have hre : y.re=z.re := by linarith [huV,hzV]
      exact False.elim (hyz (UpperHalfPlane.ext (Complex.ext hre (hyh.trans hzh.symm))))
    · exact circle_same_re_unique u v (circleCenter x z) (circleRadiusSq x z)
        (huV.trans hvV.symm) ((bisector_circle u x z hzh).mp hu.2) ((bisector_circle v x z hzh).mp hv.2)
  · have huC := (bisector_circle u x y hyh).mp hu.1
    have hvC := (bisector_circle v x y hyh).mp hv.1
    by_cases hzh : z.im=x.im
    · have hzr : z.re≠x.re := fun he => hz (UpperHalfPlane.ext (Complex.ext he hzh))
      have huV := (bisector_vertical u x z hzh hzr).mp hu.2
      have hvV := (bisector_vertical v x z hzh hzr).mp hv.2
      exact circle_same_re_unique u v (circleCenter x y) (circleRadiusSq x y) (huV.trans hvV.symm) huC hvC
    · have huC' := (bisector_circle u x z hzh).mp hu.2
      have hvC' := (bisector_circle v x z hzh).mp hv.2
      by_cases hc : circleCenter x y=circleCenter x z
      · have hr : circleRadiusSq x y=circleRadiusSq x z := by rw [hc] at huC; linarith
        exact False.elim (hyz (circle_anchor_injective x y z hyh hzh hc hr))
      · exact circle_intersection_unique u v _ _ _ _ hc huC hvC huC' hvC'

/-- Distinct common-anchor bisectors are genuinely different full geodesic loci. -/
theorem bisectors_ne (x y z : ℍ) (hy : y≠x) (hz : z≠x) (hyz : y≠z) :
    {p : ℍ | dist p x=dist p y}≠{p : ℍ | dist p x=dist p z} := by
  intro he
  obtain ⟨G,hG,_,hrange,_⟩ := ThinPartBisectorGeodesics.bisector_parametrization x y hy
  have hp (t : ℝ) : G t∈{p : ℍ | dist p x=dist p y ∧ dist p x=dist p z} := by
    have ht : G t∈{p : ℍ | dist p x=dist p y} := hrange ▸ mem_range_self t
    exact ⟨ht,Eq.mp (congrArg (fun S : Set ℍ => G t∈S) he) ht⟩
  have ht := bisector_intersection_subsingleton x y z hy hz hyz (hp 0) (hp 1)
  have hn := hG.injective ht
  norm_num at hn

/-- Local disjointness makes the actual native orbit map injective. -/
theorem orbit_injective (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ) (x : ℍ) :
    Function.Injective (fun g : Γ => (g : ℍ ≃ᵢ ℍ) x) := by
  obtain ⟨r,hr,hsep⟩ := ThinPartNativeMinimum.orbit_separation Γ h x
  intro g k he
  by_contra hn
  have hs := hsep g k hn
  change (g : ℍ ≃ᵢ ℍ) x=(k : ℍ ≃ᵢ ℍ) x at he
  rw [he,dist_self] at hs
  linarith

/-- Literal intersection of the two actual common-center native bisectors. -/
def pairLocus (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (x : ℍ) (g k : Γ) : Set ℍ :=
  {p | dist p x=dist p ((g : ℍ ≃ᵢ ℍ) x) ∧ dist p x=dist p ((k : ℍ ≃ᵢ ℍ) x)}

theorem native_pair_subsingleton (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ) (x : ℍ)
    (g k : Γ) (hg : g≠1) (hk : k≠1) (hgk : g≠k) : (pairLocus Γ x g k).Subsingleton := by
  apply bisector_intersection_subsingleton x ((g : ℍ ≃ᵢ ℍ) x) ((k : ℍ ≃ᵢ ℍ) x)
  · exact ThinPartCellSegments.orbit_anchor_ne Γ h x g hg
  · exact ThinPartCellSegments.orbit_anchor_ne Γ h x k hk
  · exact fun he => hgk (orbit_injective Γ h x he)

/-- Different nonidentity native neighbors define different full bisectors. -/
theorem native_bisectors_ne (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ) (x : ℍ)
    (g k : Γ) (hg : g≠1) (hk : k≠1) (hgk : g≠k) :
    {p : ℍ | dist p x=dist p ((g : ℍ ≃ᵢ ℍ) x)}≠
      {p : ℍ | dist p x=dist p ((k : ℍ ≃ᵢ ℍ) x)} :=
  bisectors_ne x _ _ (ThinPartCellSegments.orbit_anchor_ne Γ h x g hg)
    (ThinPartCellSegments.orbit_anchor_ne Γ h x k hk) (fun he => hgk (orbit_injective Γ h x he))

/-- Actual two-neighbor cell junctions, with distinct nonidentity motions retained. -/
def junctions (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (x : ℍ) : Set ℍ :=
  {p | p∈ThinPartNativeDirichlet.cell Γ x ∧
    ∃ g k : Γ, g≠1 ∧ k≠1 ∧ g≠k ∧ p∈pairLocus Γ x g k}

/-- Finite actual active neighbors and singleton pair intersections give finitely many junctions. -/
theorem junctions_finite (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ)
    [CompactSpace (Ambient Γ)] (x : ℍ) : (junctions Γ x).Finite := by
  let S := {g : Γ | g≠1 ∧ ∃ p∈ThinPartNativeDirichlet.cell Γ x,
    dist p x=dist p ((g : ℍ ≃ᵢ ℍ) x)}
  have hs : S.Finite := (ThinPartNativeDirichlet.active_finite Γ h x).subset (fun _ hg => hg.2)
  have hf : (⋃ g∈S, ⋃ k∈S, {p : ℍ | g≠k ∧ p∈pairLocus Γ x g k}).Finite := by
    apply hs.biUnion
    intro g hg
    apply hs.biUnion
    intro k hk
    by_cases he : g=k
    · subst k
      simp
    · have hp : {p : ℍ | g≠k ∧ p∈pairLocus Γ x g k}.Subsingleton := by
        intro u hu v hv
        exact native_pair_subsingleton Γ h x g k hg.1 hk.1 he hu.2 hv.2
      exact hp.finite
  apply hf.subset
  rintro p ⟨hp,g,k,hg,hk,hgk,he⟩
  exact mem_iUnion.mpr ⟨g,mem_iUnion.mpr ⟨⟨hg,p,hp,he.1⟩,
    mem_iUnion.mpr ⟨k,mem_iUnion.mpr ⟨⟨hk,p,hp,he.2⟩,hgk,he⟩⟩⟩⟩

/-- Endpoints of every positive native cell side lie in the actual finite junction set. -/
theorem segment_endpoints_junctions (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ)
    [CompactSpace (Ambient Γ)] (x : ℍ) (g : Γ) (hg : g≠1) (G : ℝ → ℍ) (hG : Isometry G)
    (hrange : range G={p | dist p x=dist p ((g : ℍ ≃ᵢ ℍ) x)})
    (a b : ℝ) (hab : a≤b) (he : ThinPartCellSegments.parameters Γ x G=Icc a b) :
    G a∈junctions Γ x ∧ G b∈junctions Γ x := by
  have ht := ThinPartCellSegments.segment_endpoints_other_active Γ h x g G hG hrange a b hab he
  have hpoint (t : ℝ) (ht : t∈Icc a b) :
      G t∈ThinPartNativeDirichlet.cell Γ x ∧ dist (G t) x=dist (G t) ((g : ℍ ≃ᵢ ℍ) x) := by
    constructor
    · change t∈ThinPartCellSegments.parameters Γ x G
      rwa [he]
    · have hmem := mem_range_self t (f := G)
      rwa [hrange] at hmem
  obtain ⟨ka,hka,hkag,hea⟩ := ht.1
  obtain ⟨kb,hkb,hkbg,heb⟩ := ht.2
  exact ⟨⟨(hpoint a ⟨le_rfl,hab⟩).1,g,ka,hg,hka,Ne.symm hkag,(hpoint a ⟨le_rfl,hab⟩).2,hea⟩,
    ⟨(hpoint b ⟨hab,le_rfl⟩).1,g,kb,hg,hkb,Ne.symm hkbg,(hpoint b ⟨hab,le_rfl⟩).2,heb⟩⟩

/-- At a nonidentity cell overlap, a junction is exactly another distinct active motion. -/
theorem junction_iff_other_active (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (x p : ℍ) (g : Γ) (hg : g≠1)
    (hp : p∈ThinPartBisectorMeasure.cellOverlap Γ x g) :
    p∈junctions Γ x ↔ ∃ k : Γ, k≠1 ∧ k≠g ∧ dist p x=dist p ((k : ℍ ≃ᵢ ℍ) x) := by
  rw [ThinPartBisectorMeasure.cellOverlap_eq] at hp
  constructor
  · rintro ⟨_,a,b,ha,hb,hab,he⟩
    by_cases hag : a=g
    · subst a
      exact ⟨b,hb,Ne.symm hab,he.2⟩
    · exact ⟨a,ha,hag,he.1⟩
  · rintro ⟨k,hk,hkg,he⟩
    exact ⟨hp.1,g,k,hg,hk,Ne.symm hkg,hp.2,he⟩

/-- The actual inverse native motion sends an overlap junction to a junction on the paired overlap. -/
theorem junction_inverse (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (x p : ℍ) (g : Γ) (hg : g≠1)
    (hp : p∈junctions Γ x) (ho : p∈ThinPartBisectorMeasure.cellOverlap Γ x g) :
    (g : ℍ ≃ᵢ ℍ).symm p∈junctions Γ x := by
  obtain ⟨k,hk,hkg,hke⟩ := (junction_iff_other_active Γ x p g hg ho).mp hp
  rw [ThinPartBisectorMeasure.cellOverlap_eq] at ho
  let q := (g : ℍ ≃ᵢ ℍ).symm p
  have hq : q∈ThinPartNativeDirichlet.cell Γ x :=
    (ThinPartBisectorMeasure.inverse_cell_iff_equal Γ x p g ho.1).mpr ho.2
  have hd (a : Γ) : dist q (((g⁻¹*a : Γ) : ℍ ≃ᵢ ℍ) x)=dist p ((a : ℍ ≃ᵢ ℍ) x) := by
    have ht := (g : ℍ ≃ᵢ ℍ).dist_eq q (((g⁻¹*a : Γ) : ℍ ≃ᵢ ℍ) x)
    change dist ((g : ℍ ≃ᵢ ℍ) ((g : ℍ ≃ᵢ ℍ).symm p))
      ((g : ℍ ≃ᵢ ℍ) ((g : ℍ ≃ᵢ ℍ).symm ((a : ℍ ≃ᵢ ℍ) x))) = _ at ht
    rw [(g : ℍ ≃ᵢ ℍ).apply_symm_apply,(g : ℍ ≃ᵢ ℍ).apply_symm_apply] at ht
    exact ht.symm
  have hzero : dist q x=dist p x := by
    have ht : dist q x=dist p ((g : ℍ ≃ᵢ ℍ) x) := by
      simpa only [inv_mul_cancel,OneMemClass.coe_one,IsometryEquiv.coe_one,id_eq] using hd g
    exact ht.trans ho.2.symm
  have hfirst : dist q x=dist q (((g⁻¹ : Γ) : ℍ ≃ᵢ ℍ) x) := by
    have ht := hd 1
    simpa only [mul_one,OneMemClass.coe_one,IsometryEquiv.coe_one,id_eq,← hzero] using ht.symm
  have hsecond : dist q x=dist q (((g⁻¹*k : Γ) : ℍ ≃ᵢ ℍ) x) :=
    hzero.trans (hke.trans (hd k).symm)
  have hgi : g⁻¹≠1 := by simpa only [ne_eq,inv_eq_one] using hg
  have hki : g⁻¹*k≠1 := by simpa only [ne_eq,inv_mul_eq_one] using Ne.symm hkg
  have hdif : g⁻¹≠g⁻¹*k := by
    intro he
    apply hk
    exact (mul_left_cancel (show g⁻¹*k=g⁻¹*1 by simpa only [mul_one] using he.symm))
  exact ⟨hq,g⁻¹,g⁻¹*k,hgi,hki,hdif,hfirst,hsecond⟩

/-- Whole actual junction-overlap sets pair by the same inverse motion as their full cell overlaps. -/
theorem junction_overlap_paired (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (x : ℍ) (g : Γ) (hg : g≠1) :
    (g : ℍ ≃ᵢ ℍ).symm '' (junctions Γ x ∩ ThinPartBisectorMeasure.cellOverlap Γ x g)=
      junctions Γ x ∩ ThinPartBisectorMeasure.cellOverlap Γ x g⁻¹ := by
  ext q
  constructor
  · rintro ⟨p,⟨hp,ho⟩,rfl⟩
    refine ⟨junction_inverse Γ x p g hg hp ho,?_⟩
    rw [← ThinPartBisectorMeasure.cellOverlap_paired]
    exact mem_image_of_mem _ ho
  · rintro ⟨hq,ho⟩
    have hj := junction_inverse Γ x q g⁻¹ (by simpa only [ne_eq,inv_eq_one] using hg) hq ho
    change (g : ℍ ≃ᵢ ℍ) q∈junctions Γ x at hj
    have hi := mem_image_of_mem ((g⁻¹ : Γ) : ℍ ≃ᵢ ℍ).symm ho
    rw [ThinPartBisectorMeasure.cellOverlap_paired,inv_inv] at hi
    change (g : ℍ ≃ᵢ ℍ) q∈ThinPartBisectorMeasure.cellOverlap Γ x g at hi
    exact ⟨(g : ℍ ≃ᵢ ℍ) q,⟨hj,hi⟩,(g : ℍ ≃ᵢ ℍ).symm_apply_apply q⟩

/-- Three explicit distinct rational anchors on one actual hyperbolic sphere about i. -/
def upperAnchor : ℍ := ⟨⟨0,2⟩,by norm_num⟩
def lowerAnchor : ℍ := ⟨⟨0,1/2⟩,by norm_num⟩
def rightAnchor : ℍ := ⟨⟨3/4,5/4⟩,by norm_num⟩

/-- A genuine nonempty common-bisector intersection is exactly the upstairs point i. -/
theorem genuine_triple_intersection :
    {p : ℍ | dist p upperAnchor=dist p lowerAnchor ∧ dist p upperAnchor=dist p rightAnchor}=
      {UpperHalfPlane.I} := by
  have hne₁ : lowerAnchor≠upperAnchor := by
    intro h
    have he := congrArg UpperHalfPlane.im h
    norm_num [upperAnchor,lowerAnchor] at he
  have hne₂ : rightAnchor≠upperAnchor := by
    intro h
    have he := congrArg UpperHalfPlane.re h
    norm_num [upperAnchor,rightAnchor] at he
  have hne₃ : lowerAnchor≠rightAnchor := by
    intro h
    have he := congrArg UpperHalfPlane.re h
    norm_num [lowerAnchor,rightAnchor] at he
  have hi : UpperHalfPlane.I∈{p : ℍ | dist p upperAnchor=dist p lowerAnchor ∧
      dist p upperAnchor=dist p rightAnchor} := by
    constructor <;> rw [distance_eq_iff_cut] <;>
      norm_num [cut,ThinPartNativeHalfspaces.coordinates,upperAnchor,lowerAnchor,rightAnchor]
  ext p
  constructor
  · intro hp
    exact mem_singleton_iff.mpr (bisector_intersection_subsingleton _ _ _ hne₁ hne₂ hne₃ hp hi)
  · intro hp
    exact (mem_singleton_iff.mp hp) ▸ hi

end Bolza.ThinPartBisectorIntersections
