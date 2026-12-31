/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Homeomorph.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.CutTopologyClosedRadialCompression

open Set Topology

/-- The radial collar compression, defined also at the cuff radius zero. -/
def compressRadius (r : ℝ) : ℝ := max r (1 + r / 3)

private def uncompressRadius (s : ℝ) : ℝ := min s (3 * (s - 1))

theorem compressRadius_continuous : Continuous compressRadius :=
  continuous_id.max (continuous_const.add (continuous_id.div_const 3))

theorem compressRadius_zero : compressRadius 0 = 1 := by norm_num [compressRadius]

theorem compressRadius_fixed {r : ℝ} (hr : 3 / 2 ≤ r) : compressRadius r = r :=
  max_eq_left (by linarith only [hr])

theorem compressRadius_mem_closed {r : ℝ} (hr : r ∈ Ico (0 : ℝ) 2) :
    compressRadius r ∈ Ico (1 : ℝ) 2 :=
  ⟨(show 1 ≤ 1 + r / 3 by linarith only [hr.1]).trans (le_max_right _ _),
    max_lt hr.2 (by linarith only [hr.2])⟩

theorem compressRadius_mem_open {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 2) :
    compressRadius r ∈ Ioo (1 : ℝ) 2 :=
  ⟨lt_max_of_lt_right (by linarith only [hr.1]), max_lt hr.2 (by linarith only [hr.2])⟩

private theorem uncompress_mem {s : ℝ} (hs : s ∈ Ioo (1 : ℝ) 2) :
    uncompressRadius s ∈ Ioo (0 : ℝ) 2 :=
  ⟨lt_min (by linarith only [hs.1]) (by linarith only [hs.1]), (min_le_left _ _).trans_lt hs.2⟩

private theorem uncompress_compress (r : ℝ) : uncompressRadius (compressRadius r) = r := by
  by_cases h : r ≤ 3 / 2
  · have hmax : r ≤ 1 + r / 3 := by linarith only [h]
    have hmin : 3 * (1 + r / 3 - 1) ≤ 1 + r / 3 := by linarith only [h]
    rw [compressRadius, max_eq_right hmax, uncompressRadius, min_eq_right hmin]
    ring
  · have hr := le_of_not_ge h
    have hmax : 1 + r / 3 ≤ r := by linarith only [hr]
    have hmin : r ≤ 3 * (r - 1) := by linarith only [hr]
    rw [compressRadius, max_eq_left hmax, uncompressRadius, min_eq_left hmin]

private theorem compress_uncompress (s : ℝ) : compressRadius (uncompressRadius s) = s := by
  by_cases h : s ≤ 3 / 2
  · have hmin : 3 * (s - 1) ≤ s := by linarith only [h]
    have hmax : 3 * (s - 1) ≤ 1 + (3 * (s - 1)) / 3 := by linarith only [h]
    rw [uncompressRadius, min_eq_right hmin, compressRadius, max_eq_right hmax]
    ring
  · have hs := le_of_not_ge h
    have hmin : s ≤ 3 * (s - 1) := by linarith only [hs]
    have hmax : 1 + s / 3 ≤ s := by linarith only [hs]
    rw [uncompressRadius, min_eq_left hmin, compressRadius, max_eq_left hmax]

/-- The explicit radial formula restricts to a homeomorphism of the
open half-tube used by collar gluing. -/
@[no_expose] def radialInteriorEquiv : Ioo (0 : ℝ) 2 ≃ₜ Ioo (1 : ℝ) 2 where
  toFun r := ⟨compressRadius r.val, compressRadius_mem_open r.property⟩
  invFun s := ⟨uncompressRadius s.val, uncompress_mem s.property⟩
  left_inv r := Subtype.ext (uncompress_compress r.val)
  right_inv s := Subtype.ext (compress_uncompress s.val)
  continuous_toFun := (compressRadius_continuous.comp continuous_subtypeVal).subtype_mk _
  continuous_invFun := by
    have h : Continuous uncompressRadius :=
      continuous_id.min (continuous_const.mul (continuous_id.sub continuous_const))
    exact (h.comp continuous_subtypeVal).subtype_mk _

theorem radialInteriorEquiv_val (r : Ioo (0 : ℝ) 2) :
    (radialInteriorEquiv r).val = compressRadius r.val := by
  change compressRadius r.val = compressRadius r.val
  rfl

theorem radialInteriorEquiv_symm_fixed (s : Ioo (1 : ℝ) 2) (hs : 3 / 2 ≤ s.val) :
    (radialInteriorEquiv.symm s).val = s.val := by
  change min s.val (3 * (s.val - 1)) = s.val
  exact min_eq_left (by linarith only [hs])

end Bolza.PaperSkeleton.BersDraft.CutTopologyClosedRadialCompression
