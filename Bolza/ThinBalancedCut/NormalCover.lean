/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThinBalancedCut.CuffNeighborhood
public import Bolza.ThinBalancedCut.NearestNormal

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.ThinBalancedCut.NormalCover

open PaperSkeleton.Model PaperSkeleton.Geodesics PaperSkeleton.ClosedGeodesicsLoops
open ThinPartFermi ThinPartUniformizingAction
open SurfaceArea Distance FermiArea CuffGeometry CuffNeighborhood
open CutSideTopology RadialGeometry NearestNormal Set
open scoped MatrixGroups

private theorem reversed_range (X : Surface) (ell : ℝ) (m : SL(2, ℝ)) :
    range (fun t : ℝ => normalMap X ell (m * normalReverse) (0, t)) =
      range (fun t : ℝ => normalMap X ell m (0, t)) := by
  ext x
  constructor
  · rintro ⟨t, rfl⟩
    exact ⟨-t, by
      have h := (normalMap_reverse X ell m 0 t).symm
      simpa only [neg_zero] using h⟩
  · rintro ⟨t, rfl⟩
    exact ⟨-t, by
      simpa only [neg_zero, neg_neg] using normalMap_reverse X ell m 0 (-t)⟩

private theorem reversed_periodic (X : Surface) (ell : ℝ) (m : SL(2, ℝ))
    (hp : ∀ r : ℝ, Function.Periodic (fun t => normalMap X ell m (r, t)) 1)
    (r : ℝ) : Function.Periodic (fun t => normalMap X ell (m * normalReverse) (r, t)) 1 := by
  intro t
  change normalMap X ell (m * normalReverse) (r, t + 1) =
    normalMap X ell (m * normalReverse) (r, t)
  simpa only [normalMap_reverse, show -(t + 1) = -t - 1 by ring] using
    (hp (-r)).sub_eq (-t)

/-- For each cuff, choose one angular orientation whose positive normals
point into the specified side along the whole cuff. -/
theorem exists_inward_cuff_chart {X : Surface} (c : BalancedCut X) (b : Bool)
    (i : Fin c.count) :
    ∃ m : SL(2, ℝ),
      range (fun t : ℝ => normalMap X (c.curves i).length m (0, t)) =
        range (c.curves i).path ∧
      (∀ r : ℝ, Function.Periodic (fun t => normalMap X (c.curves i).length m (r, t)) 1) ∧
      ∀ t : ℝ, ∃ δ > 0,
        (∀ r ∈ Ioo 0 δ, normalMap X (c.curves i).length m (r, t) ∈ c.side b) ∧
        (∀ r ∈ Ioo (-δ) 0, normalMap X (c.curves i).length m (r, t) ∈ c.side (!b)) := by
  let a := c.curves i
  obtain ⟨m, hm⟩ := exists_cuff_axis a
  have hA := cuff_axis_range a m hm
  have hperiod := cuff_angular_periodic a m hm
  have hF : Continuous (normalMap X a.length m) :=
    (projection_continuous X).comp ((nativeSL2 m).continuous.comp (lift_continuous a.length))
  obtain ⟨k, hk⟩ := coherent_half_labels c _ hF (isOpenMap_normalMap X a.length a.positive m)
    (cut_preimage_locally_axis c i m hm)
  by_cases he : k = b
  · rw [he] at hk
    exact ⟨m, hA, hperiod, hk⟩
  · have hkb : k = !b := by cases k <;> cases b <;> simp_all
    have hbk : Bool.not k = b := by rw [hkb] <;> cases b <;> rfl
    refine ⟨m * normalReverse, (reversed_range X a.length m).trans hA,
      reversed_periodic X a.length m hperiod, fun t => ?_⟩
    obtain ⟨δ, hδ, hpos, hneg⟩ := hk (-t)
    refine ⟨δ, hδ, ?_, ?_⟩
    · intro r hr
      rw [normalMap_reverse, ← hbk]
      exact hneg (-r) ⟨neg_lt_neg hr.2, neg_neg_of_pos hr.1⟩
    · intro r hr
      rw [normalMap_reverse, ← hkb]
      exact hpos (-r) ⟨neg_pos.mpr hr.2, by linarith [hr.1]⟩

/-- Every point on a balanced-cut side is represented by one inward normal
chart at its actual cut distance and within a single angular period. -/
theorem normal_cover (X : GenusTwo) (c : BalancedCut X.val) (b : Bool) :
    ∃ m : Fin c.count → SL(2, ℝ),
      ∀ x ∈ c.side b, ∃ (i : Fin c.count) (p : Plane), p ∈ halfStrip ∧
        normalMap X.val (c.curves i).length (m i) p = x ∧ cutDistance c x = p.1 := by
  choose m haxis hperiod hside using exists_inward_cuff_chart c b
  refine ⟨m, fun x hx => ?_⟩
  obtain ⟨i, r, t, ht, hd⟩ := exists_nearest_normal c m haxis x
  have hr := nearest_normal_radius_pos c b (c.curves i).length (m i) r t
    (by rwa [ht]) (by rwa [ht]) (by
      obtain ⟨δ, hδ, _, hneg⟩ := hside i t
      exact ⟨δ, hδ, hneg⟩)
  obtain ⟨u, hu, he⟩ := (hperiod i r).exists_mem_Ioc
    (zero_lt_one : (0 : ℝ) < 1) t 0
  exact ⟨i, (r, u), ⟨hr, by simpa only [zero_add] using hu⟩, he.symm.trans ht,
    hd.trans (abs_of_pos hr)⟩

/-- The normal cover supplies the THIN1 radial area bound on each actual
balanced-cut side. -/
theorem side_area_bound (X : GenusTwo) (c : BalancedCut X.val) (b : Bool) :
    SideAreaBound c b := by
  obtain ⟨m, hm⟩ := normal_cover X c b
  exact side_area_bound_of_normal_cover c b m hm

end Bolza.ThinBalancedCut.NormalCover
