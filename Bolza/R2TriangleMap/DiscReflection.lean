/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.R2EOctagonBelyiSide.SphereReciprocal
public import Bolza.R2TriangleMap.HalfSector

/-! Reflection in the unit circle on the compact target, with its exact overlap. -/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace Bolza.R2TriangleMap.DiscReflection

open Metric Set Topology
open scoped ComplexConjugate
open Bolza.R2EOctagonBelyiSide.SphereReciprocal
open Bolza.R2TriangleMap.HalfSector (ClosedDisk)

def circleReflection : OnePoint ℂ ≃ₜ OnePoint ℂ :=
  Complex.conjLIE.toHomeomorph.onePointCongr.trans reciprocal

private theorem conj_nonzero {w : ℂ} (hw : w ≠ 0) : conj w ≠ 0 :=
  (map_ne_zero (starRingEnd ℂ)).mpr hw

theorem circleReflection_zero : circleReflection ((0 : ℂ) : OnePoint ℂ) = OnePoint.infty := by
  change reciprocal ((conj (0 : ℂ) : ℂ) : OnePoint ℂ) = _
  rw [map_zero, reciprocal_zero]

theorem circleReflection_coe {w : ℂ} (hw : w ≠ 0) :
    circleReflection (w : OnePoint ℂ) = ((1 / conj w : ℂ) : OnePoint ℂ) := by
  change reciprocal ((conj w : ℂ) : OnePoint ℂ) = _
  exact reciprocal_coe (conj_nonzero hw)

theorem circleReflection_fixes {w : ℂ} (hw : w ∈ sphere (0 : ℂ) 1) :
    circleReflection (w : OnePoint ℂ) = (w : OnePoint ℂ) := by
  have hnorm := mem_sphere_zero_iff_norm.mp hw
  have hne : w ≠ 0 := by
    intro hz
    simp [hz] at hnorm
  rw [circleReflection_coe hne, OnePoint.coe_eq_coe]
  apply (div_eq_iff (conj_nonzero hne)).mpr
  rw [Complex.mul_conj', hnorm]
  norm_num

theorem coe_eq_circleReflection_iff (v w : ClosedDisk) :
    ((v : ℂ) : OnePoint ℂ) = circleReflection ((w : ℂ) : OnePoint ℂ) ↔
      v = w ∧ (w : ℂ) ∈ sphere (0 : ℂ) 1 := by
  constructor
  · intro he
    have hne : (w : ℂ) ≠ 0 := by
      intro h0
      rw [h0, circleReflection_zero] at he
      exact OnePoint.coe_ne_infty _ he
    have hv := mem_closedBall_zero_iff.mp v.property
    have hw := mem_closedBall_zero_iff.mp w.property
    have he' := he
    rw [circleReflection_coe hne, OnePoint.coe_eq_coe] at he'
    have hmul := (eq_div_iff (conj_nonzero hne)).mp he'
    have hn := congrArg norm hmul
    rw [norm_mul, Complex.norm_conj, norm_one] at hn
    have hone : 1 ≤ ‖(w : ℂ)‖ := by
      rw [← hn]
      exact mul_le_of_le_one_left (norm_nonneg _) hv
    have hcircle := mem_sphere_zero_iff_norm.mpr (le_antisymm hw hone)
    rw [circleReflection_fixes hcircle, OnePoint.coe_eq_coe] at he
    exact ⟨Subtype.ext he, hcircle⟩
  · rintro ⟨rfl, hw⟩
    exact (circleReflection_fixes hw).symm

end Bolza.R2TriangleMap.DiscReflection
