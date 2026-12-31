/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.Model
public import Mathlib.Topology.Instances.AddCircle.Real
import Bolza.ThetaFamily.DoubleRadial
import Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsRoundRim
import TauCeti.AlgebraicTopology.Singular.InvarianceOfDomain
import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.G4AnnulusRadial

open Set Metric Bolza.PaperSkeleton.Model
open ThinPartFermi (Plane)
open Bolza.ThetaFamily.DoubleRadial
open Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsRoundRim (rimCircle)

private def planeChart : (unitInterval × UnitAddCircle) ≃ₜ annulus (0 : Plane) 1 2 :=
  (Homeomorph.prodComm unitInterval UnitAddCircle).trans
    ((rimCircle.symm.prodCongr (Homeomorph.refl unitInterval)).trans
      (radialAnnulus 0 (by norm_num) (by norm_num) (by norm_num)))

private theorem planeChart_norm (p : unitInterval × UnitAddCircle) :
    ‖(planeChart p).val‖ = 1 + (p.1 : ℝ) := by
  have h := radialAnnulus_norm (0 : Plane) (r := 1) (b := 2)
    (by norm_num) (by norm_num) (by norm_num) (rimCircle.symm p.2, p.1)
  change ‖(planeChart p).val - 0‖ = radius 1 2 p.1 at h
  rw [sub_zero] at h
  norm_num [h, radius]

private theorem planeAnnulus_interior :
    interior (annulus (0 : Plane) 1 2) = ball (0 : Plane) 2 \ closedBall (0 : Plane) 1 := by
  have ha : annulus (0 : Plane) 1 2 = closedBall 0 2 \ ball 0 1 := by
    ext z
    simp only [annulus, mem_setOf_eq, sub_zero, min_eq_left (by norm_num : (1 : ℝ) ≤ 2),
      max_eq_right (by norm_num : (1 : ℝ) ≤ 2), mem_Icc, mem_sdiff,
      mem_closedBall_zero_iff, mem_ball_zero_iff, not_lt, and_comm]
  rw [ha, sdiff_eq, interior_inter, interior_closedBall _ (by norm_num : (2 : ℝ) ≠ 0),
    interior_compl, closure_ball _ one_ne_zero, ← sdiff_eq]

private theorem planeChart_mem_interior (p : unitInterval × UnitAddCircle) :
    (planeChart p).val ∈ interior (annulus (0 : Plane) 1 2) ↔ p.1 ≠ 0 ∧ p.1 ≠ 1 := by
  rw [planeAnnulus_interior, mem_sdiff, mem_ball_zero_iff, mem_closedBall_zero_iff, not_le,
    planeChart_norm]
  constructor
  · rintro ⟨h₁, h₀⟩
    exact ⟨fun h => by rw [h] at h₀; norm_num at h₀,
      fun h => by rw [h] at h₁; norm_num at h₁⟩
  · rintro ⟨h₀, h₁⟩
    have hp₀ := lt_of_le_of_ne p.1.property.1 (fun h => h₀ (Subtype.ext h.symm))
    have hp₁ := lt_of_le_of_ne p.1.property.2 (fun h => h₁ (Subtype.ext h))
    exact ⟨by linarith, by linarith⟩

/-- Invariance of domain identifies the actual ambient frontier of a closed
embedded annulus with the two end circles of any annulus parametrization. -/
theorem mem_frontier_iff_on_bank {X : Surface} {A : Set X.carrier} (hA : IsClosed A)
    (E : unitInterval × UnitAddCircle ≃ₜ A) (z : A) :
    z.val ∈ frontier A ↔ (E.symm z).1 = 0 ∨ (E.symm z).1 = 1 := by
  classical
  let F := E.symm.trans planeChart
  have hi := F.coe_apply_mem_interior_iff (E := Plane) (F := Plane) rfl z
  have hx : z.val ∈ interior A ↔ (E.symm z).1 ≠ 0 ∧ (E.symm z).1 ≠ 1 :=
    hi.symm.trans (planeChart_mem_interior (E.symm z))
  simp only [hA.frontier_eq, mem_sdiff, z.property, true_and, hx, not_and_or, not_not]

end Bolza.G4AnnulusRadial
