/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThinBalancedCut.CuffGeometry
public import Mathlib.Topology.MetricSpace.Pseudo.Constructions

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.ThinBalancedCut.CuffNeighborhood

open PaperSkeleton.Model PaperSkeleton.Geodesics PaperSkeleton.ClosedGeodesicsLoops
open ThinPartFermi ThinPartUniformizingAction
open SurfaceArea Distance CuffGeometry Set Metric Topology
open scoped MatrixGroups UpperHalfPlane

private theorem continuous_normalLift (ell : ℝ) (m : SL(2, ℝ)) :
    Continuous (normalLift ell m) :=
  (nativeSL2 m).continuous.comp (lift_continuous ell)

/-- The actual normal map sends open sets to open sets. -/
theorem isOpenMap_normalMap (X : Surface) (ell : ℝ) (hell : 0 < ell) (m : SL(2, ℝ)) :
    IsOpenMap (normalMap X ell m) :=
  (projection_covering X).isOpenMap.comp
    ((nativeSL2 m).toHomeomorph.isOpenMap.comp (homeomorph ell hell.ne').isOpenMap)

private theorem local_injOn_normalMap (X : Surface) (ell : ℝ) (hell : 0 < ell)
    (m : SL(2, ℝ)) (p : Plane) :
    ∃ δ > 0, InjOn (normalMap X ell m) (ball p δ) := by
  obtain ⟨R, hR, hdist⟩ := projection_local_distance X (normalLift ell m p)
  have hn := (continuous_normalLift ell m).continuousAt.preimage_mem_nhds
    (ball_mem_nhds (normalLift ell m p) hR)
  obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhds_iff.mp hn
  refine ⟨δ, hδ, fun q hq u hu he => ?_⟩
  have h := hdist _ (hsub hq) _ (hsub hu)
  change X.projection (normalLift ell m q) = X.projection (normalLift ell m u) at he
  rw [he, (intrinsicPseudoMetric X).edist_self] at h
  exact (homeomorph ell hell.ne').injective
    ((nativeSL2 m).injective (edist_eq_zero.mp h.symm))

private theorem angular_middle_excludes {X : Surface} (a : SimpleGeodesic X) (t δ : ℝ)
    (hδ : 0 < δ) :
    a.periodicExtension t ∉ a.periodicExtension '' Icc (t + δ) (t + 1 - δ) := by
  rintro ⟨u, hu, he⟩
  obtain ⟨k, hk⟩ := (cuff_eq_iff_integer a t u).mp he.symm
  have hpos : (0 : ℝ) < (k : ℝ) := by linarith [hu.1]
  have hlt : (k : ℝ) < 1 := by linarith [hu.2]
  have hpos' : (0 : ℤ) < k := by exact_mod_cast hpos
  have hlt' : k < 1 := by exact_mod_cast hlt
  omega

private theorem angular_near_of_not_middle {X : Surface} (a : SimpleGeodesic X)
    (t δ u : ℝ) (hδ : 0 < δ)
    (hu : a.periodicExtension u ∉ a.periodicExtension '' Icc (t + δ) (t + 1 - δ)) :
    ∃ v ∈ ball t δ, a.periodicExtension v = a.periodicExtension u := by
  obtain ⟨s, hs, he⟩ :=
    a.periodic.exists_mem_Ico (zero_lt_one : (0 : ℝ) < 1) u t
  have hout : s ∉ Icc (t + δ) (t + 1 - δ) := fun h => hu ⟨s, h, he.symm⟩
  by_cases hlow : s < t + δ
  · refine ⟨s, mem_ball.mpr ?_, he.symm⟩
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hs.1)]
    linarith
  · have hhigh : t + 1 - δ < s := lt_of_not_ge (fun hh => hout ⟨le_of_not_gt hlow, hh⟩)
    refine ⟨s - 1, mem_ball.mpr ?_, (a.periodic.sub_eq s).trans he.symm⟩
    rw [Real.dist_eq, abs_of_neg (by linarith [hs.2] : s - 1 - t < 0)]
    linarith

private theorem exists_open_avoiding_other_cuffs {X : Surface} (c : BalancedCut X)
    (i : Fin c.count) (y : X.carrier) (hy : y ∈ range (c.curves i).path) :
    ∃ U : Set X.carrier, IsOpen U ∧ y ∈ U ∧
      ∀ j : Fin c.count, j ≠ i → Disjoint U (range (c.curves j).path) := by
  let K : Fin c.count → Set X.carrier :=
    fun j => if j = i then ∅ else range (c.curves j).path
  have hK (j : Fin c.count) : IsCompact (K j) := by
    by_cases hj : j = i
    · simp [K, hj]
    · simpa only [K, if_neg hj] using isCompact_range (c.curves j).path.continuous
  refine ⟨(⋃ j, K j)ᶜ, (isCompact_iUnion hK).isClosed.isOpen_compl, ?_, ?_⟩
  · intro hh
    obtain ⟨j, hj⟩ := mem_iUnion.mp hh
    by_cases he : j = i
    · simpa [K, he] using hj
    · exact Set.disjoint_left.mp (c.disjoint (Ne.symm he)) hy (by simpa [K, he] using hj)
  · intro j hj
    exact Set.disjoint_left.mpr (fun v hv hv' =>
      hv (mem_iUnion.mpr ⟨j, by simpa [K, hj] using hv'⟩))

/-- Near each point of a normalized cuff, the preimage of the whole cut
in the normal coordinates consists of the radius-zero line. -/
theorem cut_preimage_locally_axis {X : Surface} (c : BalancedCut X) (i : Fin c.count)
    (m : SL(2, ℝ)) (hm : ∀ t : ℝ,
      normalMap X (c.curves i).length m (0, t) = (c.curves i).periodicExtension t)
    (t : ℝ) :
    ∃ δ > 0, ∀ p ∈ ball ((0 : ℝ), t) δ,
      normalMap X (c.curves i).length m p ∈ cutSet c ↔ p.1 = 0 := by
  let a := c.curves i
  let F := normalMap X a.length m
  have haxis : range (fun u : ℝ => F (0, u)) = range a.path := cuff_axis_range a m hm
  have hmem (u : ℝ) : F (0, u) ∈ range a.path := by
    rw [← haxis]
    exact mem_range_self u
  obtain ⟨R, hR, hinj⟩ := local_injOn_normalMap X a.length a.positive m (0, t)
  obtain ⟨U, hU, htU, hother⟩ := exists_open_avoiding_other_cuffs c i (F (0, t)) (hmem t)
  let K := a.periodicExtension '' Icc (t + R) (t + 1 - R)
  have hcont : Continuous F := (projection_continuous X).comp (continuous_normalLift a.length m)
  have haxisCont : Continuous (fun t : ℝ => F (0, t)) :=
    hcont.comp (continuous_const.prodMk continuous_id)
  have hK : IsClosed K := (isCompact_Icc.image (haxisCont.congr hm)).isClosed
  have htK : F (0, t) ∉ K := by
    change normalMap X (c.curves i).length m (0, t) ∉ K
    rw [hm t]
    exact angular_middle_excludes a t R hR
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp
    (hcont.continuousAt.preimage_mem_nhds ((hU.inter hK.isOpen_compl).mem_nhds ⟨htU, htK⟩))
  refine ⟨min R δ, lt_min hR hδ, fun p hp => ⟨?_, ?_⟩⟩
  · intro hpCut
    have hp' := lt_min_iff.mp (mem_ball.mp hp)
    have hpU : F p ∈ U ∩ Kᶜ := hball hp'.2
    obtain ⟨j, hj⟩ := mem_iUnion.mp hpCut
    have hji : j = i := by by_contra hn; exact Set.disjoint_left.mp (hother j hn) hpU.1 hj
    subst j
    rw [← haxis] at hj
    obtain ⟨u, hu⟩ := hj
    have hu' : a.periodicExtension u = F p := (hm u).symm.trans hu
    have huK : a.periodicExtension u ∉ K := by
      rw [hu']
      exact hpU.2
    obtain ⟨v, hv, he⟩ := angular_near_of_not_middle a t R u hR huK
    have hv' : (0, v) ∈ ball ((0 : ℝ), t) R := by
      rw [← ball_prod_same]
      exact ⟨mem_ball_self hR, hv⟩
    have eq := hinj hp'.1 hv' (hu.symm.trans ((hm u).trans (he.symm.trans (hm v).symm)))
    exact congrArg Prod.fst eq
  · rintro hp₀
    have he : p = (0, p.2) := Prod.ext hp₀ rfl
    rw [he]
    exact mem_iUnion.mpr ⟨i, hmem p.2⟩

end Bolza.ThinBalancedCut.CuffNeighborhood
