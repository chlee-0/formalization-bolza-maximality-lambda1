/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PeakTriple.AnnularHull
public import Bolza.HyperbolicPants.DiskExtension
import TauCeti.Analysis.Complex.Conformal.Jordan.Approach

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PeakTriple.SectorDisk

open Set Metric TauCeti
open Bolza.PaperSkeleton.MetricPants.PlanarCrosscutExhaustion.Domain

abbrev Ball := closedBall (0 : ℂ) 1
abbrev Circle := sphere (0 : ℂ) 1

/-- A closed disk chart that records precisely its frontier. -/
structure MarkedDisk (K R : Set ℂ) where
  chart : K ≃ₜ Ball
  rim_subset : R ⊆ K
  boundary : ∀ p : K, (chart p).val ∈ Circle ↔ p.val ∈ R

private def rimChart {K R : Set ℂ} (A : MarkedDisk K R) : R ≃ₜ Circle :=
  { toFun := fun p => ⟨(A.chart ⟨p.val, A.rim_subset p.property⟩).val, (A.boundary _).mpr p.property⟩
    invFun := fun q => ⟨(A.chart.symm ⟨q.val, sphere_subset_closedBall q.property⟩).val,
      (A.boundary _).mp (by rw [A.chart.apply_symm_apply]; exact q.property)⟩
    left_inv := by
      intro p
      apply Subtype.ext
      let x : K := ⟨p.val, A.rim_subset p.property⟩
      change (A.chart.symm (A.chart x)).val = x.val
      exact congrArg (fun z : K => z.val) (A.chart.symm_apply_apply x)
    right_inv := by
      intro q
      apply Subtype.ext
      let x : Ball := ⟨q.val, sphere_subset_closedBall q.property⟩
      change (A.chart (A.chart.symm x)).val = x.val
      exact congrArg (fun z : Ball => z.val) (A.chart.apply_symm_apply x)
    continuous_toFun := (continuous_subtypeVal.comp
      (A.chart.continuous.comp (continuous_subtypeVal.subtype_mk _))).subtype_mk _
    continuous_invFun := (continuous_subtypeVal.comp
      (A.chart.symm.continuous.comp (continuous_subtypeVal.subtype_mk _))).subtype_mk _ }

private theorem rimChart_val {K R : Set ℂ} (A : MarkedDisk K R) (p : R) :
    (rimChart A p).val = (A.chart ⟨p.val, A.rim_subset p.property⟩).val := rfl

/-- Extend a prescribed matching of the marked rims across the disks. -/
theorem extend_rim {K L R S : Set ℂ} (A : MarkedDisk K R) (B : MarkedDisk L S) (f : R ≃ₜ S) :
    ∃ G : K ≃ₜ L, ∀ p : R, (G ⟨p.val, A.rim_subset p.property⟩).val = (f p).val := by
  let c := (rimChart A).symm.trans (f.trans (rimChart B))
  let e := Bolza.HyperbolicPants.DiskExtension.extend c
  let G := A.chart.trans (e.trans B.chart.symm)
  refine ⟨G, fun p => ?_⟩
  have he := Bolza.HyperbolicPants.DiskExtension.extend_boundary c (rimChart A p)
  have ha : (⟨(rimChart A p).val, sphere_subset_closedBall (rimChart A p).property⟩ : Ball) =
      A.chart ⟨p.val, A.rim_subset p.property⟩ := Subtype.ext (rimChart_val A p)
  have hv : e (A.chart ⟨p.val, A.rim_subset p.property⟩) =
      B.chart ⟨(f p).val, B.rim_subset (f p).property⟩ := by
    apply Subtype.ext
    rw [← ha]
    exact he.trans (by change (rimChart B (f ((rimChart A).symm (rimChart A p)))).val = _
                       rw [Homeomorph.symm_apply_apply, rimChart_val])
  change (B.chart.symm (e (A.chart ⟨p.val, A.rim_subset p.property⟩))).val = _
  rw [hv, B.chart.symm_apply_apply]

/-- The closed Jordan chart supplied by TauCeti keeps the native rim. -/
theorem jordan_disk {J : Set ℂ} (hJ : IsJordanCurve J) : Nonempty (MarkedDisk (filledHull J) J) := by
  have hf : frontier (inside J) = J := hJ.frontier_filledHull_sdiff
  have hc : closure (inside J) = filledHull J := hJ.closure_filledHull_sdiff
  obtain ⟨g, _, _, hg, e, he⟩ := exists_homeomorph_closedBall_closure_of_isJordanCurve_frontier
    (inside_open hJ) hJ.isConnected_filledHull_sdiff (inside_bounded hJ) (hf.symm ▸ hJ)
  let d := e.trans (Homeomorph.setCongr hc)
  have hd (p : Ball) : (d p).val = g p.val := he p
  have hball (p : Ball) : p.val ∈ ball (0 : ℂ) 1 ↔ (d p).val ∈ inside J := by
    constructor
    · intro hp
      rw [hd]
      exact hg.mapsTo hp
    · intro hp
      obtain ⟨q, hq, heq⟩ := hg.surjOn hp
      let q' : Ball := ⟨q, ball_subset_closedBall hq⟩
      have hh : d q' = d p := Subtype.ext ((hd q').trans heq)
      exact (congrArg (fun z : Ball => z.val) (d.injective hh)) ▸ hq
  refine ⟨⟨d.symm, subset_filledHull, fun y => ?_⟩⟩
  have hp := (d.symm y).property
  have hmem := hball (d.symm y)
  rw [d.apply_symm_apply] at hmem
  rw [mem_sphere_zero_iff_norm]
  rw [mem_closedBall_zero_iff] at hp
  have hn : ¬ ‖(d.symm y).val‖ < 1 ↔ y.val ∈ J := by
    rw [← mem_ball_zero_iff, hmem]
    constructor
    · intro h
      by_contra hy
      exact h ⟨y.property, hy⟩
    · exact fun h h' => h'.2 h
  exact ⟨fun h => hn.mp (not_lt_of_ge h.ge), fun h => le_antisymm hp (le_of_not_gt (hn.mpr h))⟩

end Bolza.PeakTriple.SectorDisk
