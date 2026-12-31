/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.CutMeshPlanarNormalReferenceCaps
public import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.CutMeshPlanarNormalTargetCapSupports

open Set Topology Metric
open ThinPartFermi (Plane)
open ThetaFamily.DoublePlanarCollar (cuffRadius)
open CutMeshPlanarNormalPlaneInSphere CutMeshPlanarNormalReferenceCaps

local notation "cuffCenter" => ThetaFamily.DoublePlanarCollar.center

/-- Separate the exterior cap from the two finite cap neighborhoods. -/
def targetNeighborhood (i : Fin 3) : Set (OnePoint Plane) :=
  if i = 0 then (includePlane '' closedBall 0 2)ᶜ
  else includePlane '' ball (cuffCenter i) (3 / 4)

theorem targetNeighborhood_open (i : Fin 3) : IsOpen (targetNeighborhood i) := by
  by_cases hi : i = 0
  · rw [targetNeighborhood, if_pos hi]
    exact ((isCompact_closedBall (0 : Plane) 2).image includePlane_embedding.continuous).isClosed.isOpen_compl
  · rw [targetNeighborhood, if_neg hi]
    exact includePlane_embedding.isOpenMap _ isOpen_ball

/-- The planar supports in which to adjust the finite caps. -/
def innerSupport (i : Fin 3) : Set Plane := closedBall (cuffCenter i) (3 / 4)

theorem innerSupport_interior (i : Fin 3) :
    interior (innerSupport i) = ball (cuffCenter i) (3 / 4) :=
  interior_closedBall _ (by norm_num)

theorem innerSupport_core (i : Fin 3) (hi : i ≠ 0) :
    innerSupport i ⊆ closedBall (0 : Plane) 2 := by
  have hc : ‖cuffCenter i‖ = 1 := by
    by_cases h : i = 1
    · subst i
      norm_num [ThetaFamily.DoublePlanarCollar.center, Prod.norm_def, Real.norm_eq_abs, hi]
    · norm_num [ThetaFamily.DoublePlanarCollar.center, Prod.norm_def, Real.norm_eq_abs, hi, h]
  intro x hx
  have hd : dist x (cuffCenter i) ≤ 3 / 4 := mem_closedBall.mp hx
  have ht := dist_triangle x (cuffCenter i) (0 : Plane)
  rw [dist_zero_right, dist_zero_right, hc] at ht
  apply mem_closedBall_zero_iff.mpr
  linarith only [hd, ht]

theorem innerSupport_disjoint : Disjoint (innerSupport 1) (innerSupport 2) := by
  have h₁ : (1 : Fin 3) ≠ 0 := by decide +kernel
  have h₂ : (2 : Fin 3) ≠ 0 := by decide +kernel
  have h₂' : (2 : Fin 3) ≠ 1 := by decide +kernel
  have hd : dist (cuffCenter 1) (cuffCenter 2) = 2 := by
    norm_num [ThetaFamily.DoublePlanarCollar.center, h₁, h₂, h₂',
      dist_eq_norm, Prod.norm_def, Prod.fst_sub, Prod.snd_sub, Real.norm_eq_abs]
  apply Set.disjoint_left.mpr
  intro x hx hy
  have h₁x : dist x (cuffCenter 1) ≤ 3 / 4 := mem_closedBall.mp hx
  have h₂x : dist x (cuffCenter 2) ≤ 3 / 4 := mem_closedBall.mp hy
  have ht := dist_triangle (cuffCenter 1) x (cuffCenter 2)
  rw [hd, dist_comm (cuffCenter 1) x] at ht
  linarith only [ht, h₁x, h₂x]

theorem model_inner_in_support (i : Fin 3) (hi : i ≠ 0) :
    closedBall (cuffCenter i) (cuffRadius i) ⊆ interior (innerSupport i) := by
  rw [innerSupport_interior]
  apply closedBall_subset_ball
  norm_num [cuffRadius, hi]

end Bolza.CutMeshPlanarNormalTargetCapSupports
