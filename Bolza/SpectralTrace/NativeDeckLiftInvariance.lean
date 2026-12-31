/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.SpectralTrace.NativeDeckLiftCoordinates
public import Bolza.SpectralTrace.NativeDeckLiftCycleAlgebra
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Invariance of the literal degree-48 map under the native automorphisms. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.SpectralTrace.NativeDeckLiftInvariance

open Complex Topology GluedCurve GeneratorTransport
open BranchProjection (branch)
open ThinPartVertexDensityFactor (A E)
open ThinPartOctahedralRamification (D face)
open Bolza.SpectralTrace.BolzaTriangleGeometryInvariant
open Bolza.SpectralTrace.NativeDeckLiftCoordinates
open Bolza.SpectralTrace.NativeDeckLiftCycleAlgebra

theorem sphereInvariant_eq_of_fourth_power {z w : ℂ} (h : z ^ 4 = w ^ 4) :
    sphereInvariant (z : OnePoint ℂ) = sphereInvariant (w : OnePoint ℂ) := by
  have hA : A z = A w := by
    unfold A
    simp only [show (8 : ℕ) = 4 * 2 by norm_num, pow_mul, h]
  have hD : D z = D w := by simp only [D, E, h]
  by_cases hz : D z = 0
  · rw [sphereInvariant_at_pole hz, sphereInvariant_at_pole (hD.symm.trans hz)]
  · rw [sphereInvariant_at_finite hz, sphereInvariant_at_finite (hD ▸ hz)]
    simp only [face, hA, hD]

theorem sphereInvariant_negation (p : OnePoint ℂ) :
    sphereInvariant (OnePoint.map (fun z : ℂ => -z) p) = sphereInvariant p := by
  induction p using OnePoint.rec with
  | infty => rfl
  | coe z =>
    rw [OnePoint.map_some]
    exact sphereInvariant_eq_of_fourth_power (by ring : (-z) ^ 4 = z ^ 4)

theorem sphereInvariant_quarter (p : OnePoint ℂ) :
    sphereInvariant (OnePoint.map (fun z : ℂ => I * z) p) = sphereInvariant p := by
  induction p using OnePoint.rec with
  | infty => rfl
  | coe z =>
    rw [OnePoint.map_some]
    apply sphereInvariant_eq_of_fourth_power
    rw [mul_pow, show I ^ 4 = 1 by
      rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, I_sq]
      norm_num, one_mul]

theorem sphereInvariant_cycle (p : OnePoint ℂ) : sphereInvariant (cycleSphere p) = sphereInvariant p := by
  classical
  induction p using OnePoint.rec with
  | infty =>
    change sphereInvariant ((-1 : ℂ) : OnePoint ℂ) = sphereInvariant OnePoint.infty
    rw [sphereInvariant_at_pole (by norm_num [D, E]), sphereInvariant_infty]
  | coe z =>
    change sphereInvariant (if z + I = 0 then OnePoint.infty
      else (((-z + I) / (z + I) : ℂ) : OnePoint ℂ)) = sphereInvariant (z : OnePoint ℂ)
    by_cases h : z + I = 0
    · have hz : z = -I := eq_neg_of_add_eq_zero_left h
      rw [if_pos h, sphereInvariant_infty, sphereInvariant_at_pole]
      rw [hz]
      have hi : (-I) ^ 4 = 1 := by
        rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul]
        have hs : (-I) ^ 2 = -1 := by calc
          (-I) ^ 2 = I ^ 2 := by ring
          _ = -1 := I_sq
        rw [hs]
        norm_num
      simp [D, E, hi]
    · rw [if_neg h]
      change sphereInvariant ((GlobalCycle.n false z / GlobalCycle.d false z : ℂ) : OnePoint ℂ) =
        sphereInvariant (z : OnePoint ℂ)
      have hd : GlobalCycle.d false z ≠ 0 := h
      have hD := cycle_D z hd
      by_cases hz : D z = 0
      · rw [sphereInvariant_at_pole (hD.trans (by rw [hz, mul_zero, zero_div])),
          sphereInvariant_at_pole hz]
      · rw [sphereInvariant_at_finite (hD.symm ▸ div_ne_zero (mul_ne_zero (by norm_num) hz)
          (pow_ne_zero _ hd)), sphereInvariant_at_finite hz, OnePoint.coe_eq_coe]
        unfold face
        rw [cycle_A z hd, hD]
        generalize A z = a
        generalize D z = b at hz ⊢
        generalize GlobalCycle.d false z = v at hd ⊢
        field_simp [hd, hz] <;> ring

theorem generator_curveInvariant (g : Generator) :
    curveInvariant ∘ g.homeomorph = curveInvariant := by
  funext p
  change sphereInvariant (branch (g.homeomorph p)) = sphereInvariant (branch p)
  cases g
  · exact (congrArg sphereInvariant (reciprocal_branch p)).trans (sphereInvariant_inversion _)
  · exact (congrArg sphereInvariant (negation_branch p)).trans (sphereInvariant_negation _)
  · exact (congrArg sphereInvariant (cycle_branch p)).trans (sphereInvariant_cycle _)

theorem quarter_curveInvariant :
    curveInvariant ∘ GlobalQuarter.homeomorph = curveInvariant := by
  funext p
  exact (congrArg sphereInvariant (quarter_branch p)).trans (sphereInvariant_quarter _)

end Bolza.SpectralTrace.NativeDeckLiftInvariance
