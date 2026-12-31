/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.CutTopologyHalfPatches
public import Bolza.PaperSkeleton.BersDraft.CutTopologyRadialCompression
import all Bolza.PaperSkeleton.BersDraft.CutTopologyRadialCompression
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.TorusSideHandleRadialCollapse

open Set Topology
open PaperSkeleton.BersDraft.CutTopologyCuffCylinder (Radial)
open PaperSkeleton.BersDraft.CutTopologyHalfPatches (halfRadius signedValue)
open PaperSkeleton.BersDraft.CutTopologyRadialCompression

private def positivePart (r : ℝ) : ℝ := max 0 (min r (3 * (r - 1)))

private theorem positivePart_of_nonpos {r : ℝ} (hr : r ≤ 0) : positivePart r = 0 :=
  max_eq_left ((min_le_left _ _).trans hr)

private theorem positivePart_of_one_le {r : ℝ} (hr : 1 ≤ r) :
    positivePart r = min r (3 * (r - 1)) :=
  max_eq_right (le_min (zero_le_one.trans hr) (mul_nonneg (by norm_num) (sub_nonneg.mpr hr)))

private theorem positivePart_fixed {r : ℝ} (hr : 3 / 2 ≤ r) : positivePart r = r := by
  rw [positivePart_of_one_le (by linarith only [hr]), min_eq_left (by linarith only [hr])]

private def signedCollapse (r : ℝ) : ℝ := positivePart r - positivePart (-r)

private theorem continuous_positivePart : Continuous positivePart :=
  continuous_const.max (continuous_id.min (continuous_const.mul (continuous_id.sub continuous_const)))

private theorem signedCollapse_mem (u : Radial) : signedCollapse u.val ∈ Radial := by
  have hb {r : ℝ} (h : r < 2) : 0 ≤ positivePart r ∧ positivePart r < 2 :=
    ⟨le_max_left _ _, max_lt (by norm_num) ((min_le_left _ _).trans_lt h)⟩
  have h₁ := hb u.property.2
  have h₂ := hb (neg_lt.mpr u.property.1)
  change -2 < positivePart u.val - positivePart (-u.val) ∧ positivePart u.val - positivePart (-u.val) < 2
  exact ⟨by linarith only [h₁.1, h₂.2], by linarith only [h₁.2, h₂.1]⟩

/-- The inverse radial formula extends across both retained banks. Both
inner halves collapse to radius zero and the far radii stay fixed. -/
@[no_expose] def collapseRadius : C(Radial, Radial) :=
  ⟨fun u => ⟨signedCollapse u.val, signedCollapse_mem u⟩,
    (((continuous_positivePart.sub (continuous_positivePart.comp continuous_neg)).comp
      continuous_subtypeVal).subtype_mk signedCollapse_mem)⟩

theorem collapseRadius_fixed (u : Radial) (h : 3 / 2 ≤ |u.val|) : collapseRadius u = u := by
  apply Subtype.ext
  change positivePart u.val - positivePart (-u.val) = u.val
  by_cases hu : 0 ≤ u.val
  · rw [abs_of_nonneg hu] at h
    rw [positivePart_fixed h, positivePart_of_nonpos (neg_nonpos.mpr hu), sub_zero]
  · have hn := lt_of_not_ge hu
    rw [abs_of_neg hn] at h
    rw [positivePart_of_nonpos hn.le, positivePart_fixed h, zero_sub, neg_neg]

/-- On the open retained half-tube the closed formula is the existing
inverse of the actual radial compression. -/
theorem collapseRadius_half (b : Bool) (s : Ioo (1 : ℝ) 2) :
    collapseRadius (halfRadius zero_le_one b s) =
      halfRadius (le_rfl : (0 : ℝ) ≤ 0) b (positiveCompression.symm s) := by
  apply Subtype.ext
  change positivePart (signedValue b s.val) - positivePart (-signedValue b s.val) =
    signedValue b ((positiveCompression.symm s).val)
  have hs : 0 ≤ s.val := zero_le_one.trans s.property.1.le
  have he : (positiveCompression.symm s).val = min s.val (3 * (s.val - 1)) := by
    rfl
  cases b
  · change positivePart (-s.val) - positivePart (- -s.val) = -(positiveCompression.symm s).val
    rw [neg_neg, positivePart_of_nonpos (neg_nonpos.mpr hs), positivePart_of_one_le s.property.1.le,
      he, zero_sub]
  · change positivePart s.val - positivePart (-s.val) = (positiveCompression.symm s).val
    rw [positivePart_of_nonpos (neg_nonpos.mpr hs), positivePart_of_one_le s.property.1.le, he, sub_zero]

end Bolza.TorusSideHandleRadialCollapse
