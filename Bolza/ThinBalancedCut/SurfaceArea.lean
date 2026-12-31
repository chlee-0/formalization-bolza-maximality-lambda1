/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThinBalancedCut.Distance
public import Bolza.ThinBalancedCut.FermiArea
public import Bolza.ThinBalancedCut.NormalFeet
public import Bolza.ThinPartConjugatedGeometry

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.ThinBalancedCut.SurfaceArea
open MeasureTheory Set Topology
open scoped ENNReal UpperHalfPlane MatrixGroups
open PaperSkeleton.Model PaperSkeleton.Geodesics
open ThinPartFermi ThinPartEmbeddedCollar ThinPartAmbientCharts ThinPartUniformizingAction
open Bolza.ThinBalancedCut.Distance Bolza.ThinBalancedCut.FermiArea

/-- A Fermi chart before projection, with the angular direction chosen so
positive radius points into the chosen side at the axis. -/
def normalLift (ell : ℝ) (m : SL(2, ℝ)) (p : Plane) : ℍ :=
  nativeSL2 m (lift ell p)

def normalMap (X : Surface) (ell : ℝ) (m : SL(2, ℝ)) : Plane → X.carrier :=
  X.projection ∘ normalLift ell m

/-- A closest lifted point on an axis is the perpendicular foot. -/
theorem closest_axis_radius_of_set {X : Surface} (A : Set X.carrier)
    (ell : ℝ) (hell : ell ≠ 0) (m : SL(2, ℝ)) (r t s : ℝ)
    (haxis : ∀ a : ℝ, normalMap X ell m (0, a) ∈ A)
    (hclosest : setDistance A (normalMap X ell m (r, t)) =
      dist (normalLift ell m (r, t)) (normalLift ell m (0, s))) :
    setDistance A (normalMap X ell m (r, t)) = |r| ∧ s = t := by
  have hd (a : ℝ) : dist (normalLift ell m (r, t)) (normalLift ell m (0, a)) =
      dist (lift ell (r, t)) (lift ell (0, a)) :=
    (nativeSL2 m).dist_eq _ _
  have hupper := setDistance_le_lift_dist (normalLift ell m (r, t))
    (normalLift ell m (0, t)) (haxis t)
  rw [hd t, NormalFeet.radial_foot_dist ell r t] at hupper
  rw [hd s] at hclosest
  have he : setDistance A (normalMap X ell m (r, t)) = |r| :=
    le_antisymm hupper ((NormalFeet.radial_foot_min ell r t s).trans_eq hclosest.symm)
  exact ⟨he, NormalFeet.radial_foot_unique ell r t s hell (hclosest.symm.trans he)⟩

/-- A closest lifted point on a cuff lies at the perpendicular foot on its Fermi axis. -/
theorem closest_axis_radius {X : Surface} (c : BalancedCut X)
    (ell : ℝ) (hell : ell ≠ 0) (m : SL(2, ℝ)) (r t s : ℝ)
    (haxis : ∀ a : ℝ, normalMap X ell m (0, a) ∈ cutSet c)
    (hclosest : cutDistance c (normalMap X ell m (r, t)) =
      dist (normalLift ell m (r, t)) (normalLift ell m (0, s))) :
    cutDistance c (normalMap X ell m (r, t)) = |r| ∧ s = t :=
  closest_axis_radius_of_set (cutSet c) ell hell m r t s haxis hclosest

private def normalHomeomorph (ell : ℝ) (m : SL(2, ℝ)) (hell : 0 < ell) : Plane ≃ₜ ℍ :=
  (homeomorph ell hell.ne').trans (nativeSL2 m).toHomeomorph

private theorem normalLift_preserving (ell : ℝ) (m : SL(2, ℝ)) (hell : 0 < ell) :
    MeasurePreserving (normalLift ell m) (ThinPartFermiVolume.area ell) MeasureTheory.volume :=
  (ThinPartConjugatedGeometry.native_measurePreserving m).comp
    (ThinPartFermiVolume.lift_measurePreserving ell hell)

theorem normalMap_measurable (X : Surface) (ell : ℝ) (m : SL(2, ℝ)) (hell : 0 < ell) :
    Measurable (normalMap X ell m) :=
  X.localDiffeo.contMDiff.continuous.measurable.comp (normalLift_preserving ell m hell).measurable

/-- On an injective upstairs branch the actual normal map transports
the literal Fermi measure to the installed atlas measure. -/
theorem normal_patch_map (X : Surface) (ell : ℝ) (m : SL(2, ℝ)) (hell : 0 < ell)
    (z : ℍ) (A : Set Plane) (hA : MeasurableSet A)
    (hsub : normalLift ell m '' A ⊆ (branch X.group X.disjoint z).target) :
    Measure.map (normalMap X ell m) ((ThinPartFermiVolume.area ell).restrict A) =
      (PaperSkeleton.Model.volume X).restrict (normalMap X ell m '' A) := by
  let B := normalLift ell m '' A
  let q := ambientProjection X.group
  let c := (branch X.group X.disjoint z).symm
  have he : (c : ℍ → Ambient X.group) = q := branch_symm X.group X.disjoint z
  have hmB : MeasurableSet B :=
    (normalHomeomorph ell m hell).toMeasurableEquiv.measurableEmbedding.measurableSet_image.mpr hA
  have hmQ : MeasurableSet (q '' B) := by
    classical
    rw [← he, c.image_eq_target_inter_inv_preimage hsub]
    let f := c.target.piecewise c.symm (fun _ => z)
    have hf : Measurable f :=
      c.symm.continuousOn.measurable_piecewise continuous_const.continuousOn c.open_target.measurableSet
    have hpre : c.target ∩ c.symm ⁻¹' B = c.target ∩ f ⁻¹' B := by
      ext y
      simp only [mem_inter_iff, mem_preimage]
      exact and_congr_right (fun hy => by simp [f, hy])
    rw [hpre]
    exact c.open_target.measurableSet.inter (hf hmB)
  have hq := ThinPartCollarVolume.restrict_injective_image q MeasureTheory.volume
    (ThinPartAmbientVolume.metricVolume X.group X.disjoint) c.source B c.target
    (ambientProjection_continuous X.group).measurable (he ▸ c.injOn)
    (he ▸ c.image_source_eq_target)
    (ThinPartAmbientVolume.projection_branch_measurePreserving X.group X.disjoint
      (ThinPartIsometryAnalytic.groups_analytic X.group) z) hsub hmQ
  have hl := (normalLift_preserving ell m hell).restrict_image_emb
    (normalHomeomorph ell m hell).toMeasurableEquiv.measurableEmbedding A
  have hv : PaperSkeleton.Model.volume X = ThinPartSourceVolume.metricVolume X.group X.disjoint X.quotient :=
    ThinPartSourceAtlasVolume.atlasVolume_eq X.group X.disjoint X.projection X.quotient
      X.projection_eq X.localDiffeo X.pullback
  have hp := (ThinPartSourceVolume.measurePreserving X.group X.disjoint X.projection X.quotient
    X.projection_eq X.localDiffeo X.pullback).restrict_image_emb
      X.quotient.toMeasurableEquiv.measurableEmbedding (q '' B)
  have hc := hp.comp (hq.comp hl)
  have hf : X.quotient ∘ (q ∘ normalLift ell m) = normalMap X ell m :=
    funext fun p => X.projection_eq (normalLift ell m p)
  have himage : X.quotient '' (q '' B) = normalMap X ell m '' A := by
    change X.quotient '' (q '' (normalLift ell m '' A)) = _
    rw [← hf, Set.image_comp, Set.image_comp]
  rw [hf, himage, ← hv] at hc
  exact hc.map_eq

/-- Pointwise coverage and closest-radius identification are the geometric
inputs to the Fermi area-formula estimate for the actual balanced-cut side. -/
theorem side_area_bound_of_patches {X : Surface} (c : BalancedCut X) (b : Bool)
    (m : Fin c.count → SL(2, ℝ)) (A : Fin c.count → ℕ → Set Plane)
    (z : Fin c.count → ℕ → ℍ)
    (hA : ∀ i n, MeasurableSet (A i n))
    (hdisj : ∀ i, Pairwise (fun j k => Disjoint (A i j) (A i k)))
    (hstrip : ∀ i n, A i n ⊆ halfStrip)
    (hcover : c.side b ⊆ ⋃ i, ⋃ n, normalMap X (c.curves i).length (m i) '' A i n)
    (hbranch : ∀ i n, normalLift (c.curves i).length (m i) '' A i n ⊆
      (branch X.group X.disjoint (z i n)).target)
    (hrad : ∀ i n p, p ∈ A i n →
      cutDistance c (normalMap X (c.curves i).length (m i) p) = p.1) :
    SideAreaBound c b := by
  intro g hg
  exact normal_cover_lintegral_le (PaperSkeleton.Model.volume X)
    (fun i => (c.curves i).length) (fun i => (c.curves i).positive.le)
    (fun i => normalMap X (c.curves i).length (m i))
    (fun i => normalMap_measurable X _ _ (c.curves i).positive)
    (c.side b) A hA hdisj hstrip hcover
    (fun i n => normal_patch_map X _ _ (c.curves i).positive (z i n) (A i n) (hA i n) (hbranch i n))
    (cutDistance c) (cutDistance_measurable c) hrad g hg

private theorem countable_branches (X : Surface) :
    ∃ z : ℕ → ℍ, (⋃ n, (branch X.group X.disjoint (z n)).target) = univ := by
  let B := fun z : ℍ => (branch X.group X.disjoint z).target
  have hself (z : ℍ) : z ∈ B z :=
    (projection_localHomeomorph X.group X.disjoint).self_mem_localInverseAt_target
  have hcov : univ ⊆ ⋃ z, B z := fun y _ => mem_iUnion.mpr ⟨y, hself y⟩
  obtain ⟨S, hS, hsub⟩ := isLindelof_univ.elim_countable_subcover B
    (fun z => (branch X.group X.disjoint z).open_target) hcov
  have hn : S.Nonempty := by
    have hi : UpperHalfPlane.I ∈ ⋃ z ∈ S, B z := hsub (mem_univ _)
    obtain ⟨z, hz⟩ := mem_iUnion.mp hi
    obtain ⟨hzS, _⟩ := mem_iUnion.mp hz
    exact ⟨z, hzS⟩
  obtain ⟨z, rfl⟩ := hS.exists_eq_range hn
  refine ⟨z, eq_univ_of_forall fun y => ?_⟩
  obtain ⟨w, hw⟩ := mem_iUnion.mp (hsub (mem_univ y))
  obtain ⟨hwz, hy⟩ := mem_iUnion.mp hw
  obtain ⟨n, rfl⟩ := hwz
  exact mem_iUnion.mpr ⟨n, hy⟩

/-- Pointwise coverage by one inward chart per cuff suffices for the actual side area inequality. -/
theorem side_area_bound_of_normal_cover {X : Surface} (c : BalancedCut X) (b : Bool)
    (m : Fin c.count → SL(2, ℝ))
    (hcover : ∀ x ∈ c.side b, ∃ (i : Fin c.count) (p : Plane), p ∈ halfStrip ∧
      normalMap X (c.curves i).length (m i) p = x ∧ cutDistance c x = p.1) :
    SideAreaBound c b := by
  let F := fun i : Fin c.count => normalMap X (c.curves i).length (m i)
  let G := fun i : Fin c.count => normalLift (c.curves i).length (m i)
  let R := fun i : Fin c.count => halfStrip ∩ {p | cutDistance c (F i p) = p.1}
  obtain ⟨z, hz⟩ := countable_branches X
  let B := fun (i : Fin c.count) (n : ℕ) => R i ∩ G i ⁻¹' (branch X.group X.disjoint (z n)).target
  have hB (i : Fin c.count) (n : ℕ) : MeasurableSet (B i n) := by
    have hF : Measurable (F i) := normalMap_measurable X _ _ (c.curves i).positive
    have hG : Measurable (G i) := (normalLift_preserving _ _ (c.curves i).positive).measurable
    exact ((measurableSet_Ioi.prod measurableSet_Ioc).inter
      (measurableSet_eq_fun ((cutDistance_measurable c).comp hF) measurable_fst)).inter
      (hG (branch X.group X.disjoint (z n)).open_target.measurableSet)
  let A := fun i => disjointed (B i)
  apply side_area_bound_of_patches c b m A (fun _ => z)
    (fun i => MeasurableSet.disjointed (hB i)) (fun i => disjoint_disjointed (B i))
  · exact fun i n p hp => ((disjointed_le (B i) n hp).1).1
  · intro x hx
    obtain ⟨i, p, hp, hx', hr⟩ := hcover x hx
    have hGp : G i p ∈ ⋃ n, (branch X.group X.disjoint (z n)).target := by
      rw [hz]
      exact mem_univ _
    obtain ⟨n, hn⟩ := mem_iUnion.mp hGp
    have hBp : p ∈ ⋃ j, A i j := by
      change p ∈ ⋃ j, disjointed (B i) j
      rw [iUnion_disjointed]
      exact mem_iUnion.mpr ⟨n, ⟨⟨hp, (congrArg (cutDistance c) hx').trans hr⟩, hn⟩⟩
    obtain ⟨j, hj⟩ := mem_iUnion.mp hBp
    exact mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨j, ⟨p, hj, hx'⟩⟩⟩
  · intro i n _ hp
    obtain ⟨p, hp, rfl⟩ := hp
    exact (disjointed_le (B i) n hp).2
  · exact fun i n p hp => ((disjointed_le (B i) n hp).1).2

end Bolza.ThinBalancedCut.SurfaceArea

#print axioms Bolza.ThinBalancedCut.SurfaceArea.closest_axis_radius_of_set
#print axioms Bolza.ThinBalancedCut.SurfaceArea.closest_axis_radius
