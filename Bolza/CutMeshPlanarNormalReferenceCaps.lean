/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.CutMeshPlanarNormalPlaneInSphere
public import Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsPlanarComparison
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.CutMeshPlanarNormalReferenceCaps

open Set Metric Topology
open ThinPartFermi (Plane)
open PaperSkeleton.Theta (pantsRegion)
open ThetaFamily.DoublePlanarCollar (cuffRadius cuffRadius_pos)
open PaperSkeleton.BersDraft.CutMeshEqualityPantsPlanarComparison (modelCuff)
open CutMeshPlanarNormalPlaneInSphere

/-- The three closed complementary caps of the fixed planar model.
Label zero is the exterior cap, including the point at infinity. -/
def refCap (i : Fin 3) : Set (OnePoint Plane) :=
  if i = 0 then (includePlane '' ball (ThetaFamily.DoublePlanarCollar.center i) (cuffRadius i))ᶜ
  else includePlane '' closedBall (ThetaFamily.DoublePlanarCollar.center i) (cuffRadius i)

theorem refCap_interior (i : Fin 3) :
    interior (refCap i) =
      if i = 0 then (includePlane '' closedBall (ThetaFamily.DoublePlanarCollar.center i) (cuffRadius i))ᶜ
      else includePlane '' ball (ThetaFamily.DoublePlanarCollar.center i) (cuffRadius i) := by
  by_cases h : i = 0
  · simp only [refCap, h, if_pos, interior_compl]
    rw [closure_includePlane_ball _ (cuffRadius_pos 0).ne']
  · simp only [refCap, if_neg h]
    rw [interior_includePlane_image, interior_closedBall _ (cuffRadius_pos i).ne']

theorem refCap_frontier (i : Fin 3) :
    frontier (refCap i) = includePlane '' sphere (ThetaFamily.DoublePlanarCollar.center i) (cuffRadius i) := by
  by_cases h : i = 0
  · rw [refCap, if_pos h, frontier_compl, frontier_includePlane_ball _ (cuffRadius_pos i).ne']
  · rw [refCap, if_neg h, frontier_includePlane_closedBall _ (cuffRadius_pos i).ne']

private theorem finite_avoids_refCap_interior (p : Plane) :
    (∀ i : Fin 3, includePlane p ∉ interior (refCap i)) ↔ p ∈ pantsRegion := by
  have h0 : includePlane p ∉ interior (refCap 0) ↔ ‖p‖ ≤ 3 := by
    simp [refCap_interior, ThetaFamily.DoublePlanarCollar.center, cuffRadius, includePlane_mem_image_iff,
      mem_closedBall_zero_iff]
  have h1 : includePlane p ∉ interior (refCap 1) ↔ (1 / 2 : ℝ) ≤ ‖p - (-1, 0)‖ := by
    have hne : (1 : Fin 3) ≠ 0 := by decide +kernel
    simp [refCap_interior, hne, ThetaFamily.DoublePlanarCollar.center, cuffRadius,
      includePlane_mem_image_iff, mem_ball, dist_eq_norm]
  have h2 : includePlane p ∉ interior (refCap 2) ↔ (1 / 2 : ℝ) ≤ ‖p - (1, 0)‖ := by
    have hne : (2 : Fin 3) ≠ 0 := by decide +kernel
    have hne' : (2 : Fin 3) ≠ 1 := by decide +kernel
    simp [refCap_interior, hne, hne', ThetaFamily.DoublePlanarCollar.center, cuffRadius,
      includePlane_mem_image_iff, mem_ball, dist_eq_norm]
  constructor
  · intro h
    exact ⟨h0.mp (h 0), h2.mp (h 2), h1.mp (h 1)⟩
  · intro hp i
    fin_cases i
    · exact h0.mpr hp.1
    · exact h1.mpr hp.2.2
    · exact h2.mpr hp.2.1

/-- The complement of the three open cap interiors is exactly the
existing compact planar pants in the finite chart. -/
theorem refCap_complement_interiors :
    (⋃ i, interior (refCap i))ᶜ = includePlane '' pantsRegion := by
  ext z
  induction z using OnePoint.rec with
  | infty =>
    have hi : (OnePoint.infty : OnePoint Plane) ∈ interior (refCap 0) := by
      rw [refCap_interior, if_pos rfl]
      rintro ⟨p, _, hp⟩
      exact OnePoint.coe_ne_infty p hp
    constructor
    · intro h
      exact (h (mem_iUnion.mpr ⟨0, hi⟩)).elim
    · rintro ⟨p, _, hp⟩
      exact (OnePoint.coe_ne_infty p hp).elim
  | coe p =>
    rw [includePlane_mem_image_iff]
    simpa only [mem_compl_iff, mem_iUnion, not_exists] using finite_avoids_refCap_interior p

/-- The reference cap frontiers restrict to the three existing model cuffs. -/
theorem refCap_frontier_on_pants (i : Fin 3) :
    (fun p : pantsRegion => includePlane p.val) ⁻¹' frontier (refCap i) = modelCuff i := by
  ext p
  change includePlane p.val ∈ frontier (refCap i) ↔
    p.val ∈ sphere (ThetaFamily.DoublePlanarCollar.center i) (cuffRadius i)
  rw [refCap_frontier, includePlane_mem_image_iff]

end Bolza.CutMeshPlanarNormalReferenceCaps
