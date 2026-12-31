/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThinBalancedCut.CuffGeometry
public import Bolza.ThinBalancedCut.CutSideTopology
public import Bolza.ThinBalancedCut.RadialGeometry

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.ThinBalancedCut.NearestNormal

open PaperSkeleton.Model PaperSkeleton.Geodesics PaperSkeleton.ClosedGeodesicsLoops
open ThinPartFermi ThinPartUniformizingAction
open SurfaceArea Distance CuffGeometry CutSideTopology RadialGeometry Set
open scoped UpperHalfPlane MatrixGroups

/-- Transport a minimizing lift on the projected axis to its perpendicular foot. -/
theorem normal_of_nearest_axis_lift {X : Surface} {A : Set X.carrier}
    (ell : ℝ) (hell : ell ≠ 0) (M : SL(2, ℝ)) (z w : ℍ) (s : ℝ)
    (hs : normalMap X ell M (0, s) = X.projection w)
    (haxis : ∀ v : ℝ, normalMap X ell M (0, v) ∈ A)
    (hd : setDistance A (X.projection z) = dist z w) :
    ∃ r t : ℝ, normalMap X ell M (r, t) = X.projection z ∧
      setDistance A (X.projection z) = |r| := by
  obtain ⟨g, hg⟩ := exists_deck_of_projection_eq X (normalLift ell M (0, s)) w hs
  let u := (g : ℍ ≃ᵢ ℍ).symm z
  let e := (homeomorph ell hell).trans (nativeSL2 M).toHomeomorph
  obtain ⟨⟨r, t⟩, hu⟩ := e.surjective u
  change normalLift ell M (r, t) = u at hu
  have hx : normalMap X ell M (r, t) = X.projection z := by
    change X.projection (normalLift ell M (r, t)) = _
    rw [hu, ← projection_invariant X g u]
    exact congrArg X.projection ((g : ℍ ≃ᵢ ℍ).apply_symm_apply z)
  have hc : setDistance A (normalMap X ell M (r, t)) =
      dist (normalLift ell M (r, t)) (normalLift ell M (0, s)) := calc
    _ = dist z w := by rw [hx, hd]
    _ = dist ((g : ℍ ≃ᵢ ℍ) u) ((g : ℍ ≃ᵢ ℍ) (normalLift ell M (0, s))) := by
      rw [hg]
      exact congrArg (fun v => dist v w) ((g : ℍ ≃ᵢ ℍ).apply_symm_apply z).symm
    _ = dist u (normalLift ell M (0, s)) := (g : ℍ ≃ᵢ ℍ).dist_eq _ _
    _ = _ := by rw [hu]
  have hrad := (closest_axis_radius_of_set A ell hell M r t s haxis hc).1
  rw [hx] at hrad
  exact ⟨r, t, hx, hrad⟩

/-- Bring the chosen nearest lift to the fixed normalized cuff using its deck
translate, then identify the perpendicular foot and its signed coordinates. -/
theorem exists_nearest_normal {X : Surface} (c : BalancedCut X)
    (m : Fin c.count → SL(2, ℝ))
    (haxis : ∀ i : Fin c.count,
      range (fun t : ℝ => normalMap X (c.curves i).length (m i) (0, t)) =
        range (c.curves i).path) (x : X.carrier) :
    ∃ (i : Fin c.count) (r t : ℝ),
      normalMap X (c.curves i).length (m i) (r, t) = x ∧ cutDistance c x = |r| := by
  obtain ⟨z, hz⟩ := projection_surjective X x
  obtain ⟨w, hw, hd⟩ := exists_nearest_lift c z
  obtain ⟨i, hi⟩ := mem_iUnion.mp hw
  rw [← haxis i] at hi
  obtain ⟨s, hs⟩ := hi
  let ell := (c.curves i).length
  let M := m i
  have hcut (v : ℝ) : normalMap X ell M (0, v) ∈ cutSet c := by
    refine mem_iUnion.mpr ⟨i, ?_⟩
    rw [← haxis i]
    exact mem_range_self v
  obtain ⟨r, t, hp, hr⟩ :=
    normal_of_nearest_axis_lift ell (c.curves i).positive.ne' M z w s hs hcut hd
  refine ⟨i, r, t, hp.trans hz, ?_⟩
  rw [← hz]
  exact hr

/-- The distance to an individual simple closed geodesic is the absolute
normal radius at some projected normal foot at every point. -/
theorem exists_normal_of_geodesic {X : Surface} (c : SimpleGeodesic X) (m : SL(2, ℝ))
    (hm : ∀ t : ℝ, normalMap X c.length m (0, t) = c.periodicExtension t)
    (x : X.carrier) :
    ∃ r t : ℝ, normalMap X c.length m (r, t) = x ∧
      setDistance (range c.path) x = |r| := by
  obtain ⟨z, rfl⟩ := projection_surjective X x
  have haxis := cuff_axis_range c m hm
  obtain ⟨w, hw, hd⟩ := exists_nearest_lift_in_set
    (isCompact_range c.path.continuous) (range_nonempty c.path) z
  rw [← haxis] at hw
  obtain ⟨s, hs⟩ := hw
  refine normal_of_nearest_axis_lift c.length c.positive.ne' m z w s hs ?_ hd
  intro v
  rw [← haxis]
  exact mem_range_self v

/-- The open-at-the-foot subsegment of a minimizing normal segment remains
off the cut and projects into the side containing its endpoint. -/
theorem normal_segment_same_side {X : Surface} (c : BalancedCut X) (b : Bool)
    (ell : ℝ) (m : SL(2, ℝ)) (r t : ℝ)
    (hx : normalMap X ell m (r, t) ∈ c.side b)
    (hd : cutDistance c (normalMap X ell m (r, t)) = |r|) :
    ∀ u ∈ Ioc (0 : ℝ) 1, normalMap X ell m (r * u, t) ∈ c.side b := by
  have hr : 0 < |r| := by
    rw [← hd]
    exact cutDistance_pos c b hx
  let F := fun u : ℝ => normalMap X ell m (r * u, t)
  have hF : Continuous F := (projection_continuous X).comp ((nativeSL2 m).continuous.comp
    ((lift_continuous ell).comp ((continuous_const.mul continuous_id).prodMk continuous_const)))
  have hout : ∀ u ∈ Ioc (0 : ℝ) 1, F u ∉ cutSet c := by
    intro u hu hcut
    have hnear := cutDistance_le_lift_dist c (normalLift ell m (r, t))
      (normalLift ell m (r * u, t)) hcut
    change cutDistance c (normalMap X ell m (r, t)) ≤
      dist (nativeSL2 m (lift ell (r, t))) (nativeSL2 m (lift ell (r * u, t))) at hnear
    rw [hd, (nativeSL2 m).dist_eq, radial_dist,
      show r - r * u = r * (1 - u) by ring, abs_mul,
      abs_of_nonneg (sub_nonneg.mpr hu.2)] at hnear
    exact (not_le_of_gt (by
      simpa only [mul_one] using mul_lt_mul_of_pos_left
        (show (1 : ℝ) - u < 1 by linarith [hu.1]) hr)) hnear
  obtain ⟨k, hk⟩ := mapsTo_one_side c (Ioc (0 : ℝ) 1) isPreconnected_Ioc F hF hout
  have h1 : (1 : ℝ) ∈ Ioc (0 : ℝ) 1 := ⟨zero_lt_one, le_rfl⟩
  have he : k = b := sides_eq_of_mem c
    (show normalMap X ell m (r, t) ∈ c.side k by simpa only [F, mul_one] using hk h1) hx
  exact fun u hu => he ▸ hk hu

private theorem exists_short_fraction (r δ : ℝ) (hr : r ≠ 0) (hδ : 0 < δ) :
    ∃ u ∈ Ioc (0 : ℝ) 1, |r * u| < δ := by
  have hp : 0 < |r| := abs_pos.mpr hr
  let d := min 1 (δ / |r|)
  have hd : 0 < d := lt_min zero_lt_one (div_pos hδ hp)
  let u := d / 2
  have hu : 0 < u := half_pos hd
  have hu' : u < d := half_lt_self hd
  refine ⟨u, ⟨hu, hu'.le.trans (min_le_left _ _)⟩, ?_⟩
  rw [abs_mul, abs_of_pos hu, mul_comm]
  exact (lt_div_iff₀ hp).mp (hu'.trans_le (min_le_right _ _))

/-- A nearest normal representation on a chosen side has positive radius
when the negative local normals along the cuff point to the other side. -/
theorem nearest_normal_radius_pos {X : Surface} (c : BalancedCut X) (b : Bool)
    (ell : ℝ) (m : SL(2, ℝ)) (r t : ℝ)
    (hx : normalMap X ell m (r, t) ∈ c.side b)
    (hd : cutDistance c (normalMap X ell m (r, t)) = |r|)
    (hneg : ∃ δ > 0, ∀ s ∈ Ioo (-δ) 0, normalMap X ell m (s, t) ∈ c.side (!b)) :
    0 < r := by
  have hr : r ≠ 0 := abs_pos.mp (by
    rw [← hd]
    exact cutDistance_pos c b hx)
  by_contra h
  have hr' : r < 0 := lt_of_le_of_ne (le_of_not_gt h) hr
  obtain ⟨δ, hδ, hside⟩ := hneg
  obtain ⟨u, hu, hu'⟩ := exists_short_fraction r δ hr hδ
  have hru : r * u < 0 := mul_neg_of_neg_of_pos hr' hu.1
  have hs : r * u ∈ Ioo (-δ) 0 := ⟨(abs_lt.mp hu').1, hru⟩
  have he := sides_eq_of_mem c (normal_segment_same_side c b ell m r t hx hd u hu) (hside _ hs)
  cases b <;> simp at he

end Bolza.ThinBalancedCut.NearestNormal

#print axioms Bolza.ThinBalancedCut.NearestNormal.normal_of_nearest_axis_lift
#print axioms Bolza.ThinBalancedCut.NearestNormal.exists_nearest_normal
#print axioms Bolza.ThinBalancedCut.NearestNormal.exists_normal_of_geodesic
