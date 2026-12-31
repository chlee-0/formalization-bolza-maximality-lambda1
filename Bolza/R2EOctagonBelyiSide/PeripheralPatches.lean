/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.R2EOctagonBelyiSide.PuncturedPlaneGenerator
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Analysis.Complex.Convex
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Overlapping half-planes around the two finite punctures and their common strip. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.R2EOctagonBelyiSide.PeripheralPatches

open Set Topology
open Bolza.R2CCyclicCoverIdentification.Base (U puncturedPlane)
open Bolza.R2DCurvePeripheralMonodromy.Loops
open Bolza.R2EOctagonBelyiSide.PuncturedPlaneGenerator

def leftPatch : Set U := {z | (z : ℂ).re < 3 / 4}

def mirror : C(U, U) where
  toFun z := ⟨1 - (z : ℂ), sub_ne_zero.mpr z.property.2.symm, by
    intro h
    exact z.property.1 (by simpa only [sub_sub_cancel, sub_self] using congrArg (fun u : ℂ => 1 - u) h)⟩
  continuous_toFun := (continuous_const.sub continuous_subtypeVal).subtype_mk _

theorem mirror_involutive (z : U) : mirror (mirror z) = z :=
  Subtype.ext (sub_sub_cancel _ _)

theorem mirror_base : mirror basePt = basePt := by
  apply Subtype.ext
  change (1 : ℂ) - 1 / 2 = 1 / 2
  ring

def rightPatch : Set U := mirror ⁻¹' leftPatch

theorem mem_rightPatch (z : U) : z ∈ rightPatch ↔ 1 / 4 < (z : ℂ).re := by
  change ((1 : ℂ) - (z : ℂ)).re < 3 / 4 ↔ _
  rw [Complex.sub_re, Complex.one_re]
  constructor <;> intro h <;> linarith

theorem leftPatch_open : IsOpen leftPatch :=
  isOpen_lt (Complex.continuous_re.comp continuous_subtypeVal) continuous_const

theorem rightPatch_open : IsOpen rightPatch :=
  leftPatch_open.preimage mirror.continuous

theorem base_re : (basePt : ℂ).re = 1 / 2 := by
  change ((1 : ℂ) / 2).re = 1 / 2
  have he : (1 : ℂ) / 2 = ((1 / 2 : ℝ) : ℂ) := by norm_num
  rw [he, Complex.ofReal_re]

theorem base_left : basePt ∈ leftPatch := by
  change (basePt : ℂ).re < 3 / 4
  rw [base_re]
  norm_num

theorem base_right : basePt ∈ rightPatch := by
  change mirror basePt ∈ leftPatch
  rw [mirror_base]
  exact base_left

theorem patches_cover : leftPatch ∪ rightPatch = univ := by
  apply Set.eq_univ_of_forall
  intro z
  by_cases hz : (z : ℂ).re < 3 / 4
  · exact Or.inl hz
  · exact Or.inr ((mem_rightPatch z).2 (by linarith [le_of_not_gt hz]))

def compressed (c : ℝ) (w : ℂ) : ℂ := ⟨min w.re c, w.im⟩

theorem compressed_continuous (c : ℝ) : Continuous (compressed c) := by
  have h : (fun w : ℂ => (min w.re c, w.im)) = Complex.equivRealProdCLM ∘ compressed c := rfl
  have hc : Continuous (fun w : ℂ => (min w.re c, w.im)) :=
    (Complex.continuous_re.min continuous_const).prodMk Complex.continuous_im
  exact (Complex.equivRealProdCLM.toHomeomorph.isEmbedding.continuous_iff).mpr (h ▸ hc)

theorem compressed_eq (c : ℝ) (w : ℂ) (hw : w.re ≤ c) : compressed c w = w := by
  apply Complex.ext
  · exact min_eq_left hw
  · rfl

theorem compressed_nonzero {c : ℝ} (hc : 0 < c) (w : PuncturedZero) : compressed c w.val ≠ 0 := by
  by_cases h : (w : ℂ).re ≤ c
  · rw [compressed_eq c w h]
    exact w.property
  · intro he
    have hre := congrArg Complex.re he
    change min (w : ℂ).re c = 0 at hre
    rw [min_eq_right (le_of_not_ge h)] at hre
    exact hc.ne' hre

def compress (c : ℝ) (hc : 0 < c) (hlt : c < 3 / 4) : C(PuncturedZero, U) where
  toFun w := ⟨compressed c w.val, compressed_nonzero hc w, by
    intro he
    have hre := congrArg Complex.re he
    change min (w : ℂ).re c = 1 at hre
    have hh := (min_le_right (w : ℂ).re c).trans_lt hlt
    rw [hre] at hh
    norm_num at hh⟩
  continuous_toFun := ((compressed_continuous c).comp continuous_subtypeVal).subtype_mk _

theorem compress_left (c : ℝ) (hc : 0 < c) (hlt : c < 3 / 4) (w : PuncturedZero) :
    compress c hc hlt w ∈ leftPatch :=
  (min_le_right (w : ℂ).re c).trans_lt hlt

theorem compress_fixes (c : ℝ) (hc : 0 < c) (hlt : c < 3 / 4) (w : U)
    (hw : (w : ℂ).re ≤ c) : compress c hc hlt (forgetSecond w) = w :=
  Subtype.ext (compressed_eq c w hw)

theorem puncturedZero_pathConnected : PathConnectedSpace PuncturedZero := by
  have hr : 1 < Module.rank ℝ ℂ := by
    rw [Complex.rank_real_complex]
    exact Cardinal.one_lt_two
  exact isPathConnected_iff_pathConnectedSpace.mp
    (isPathConnected_compl_singleton_of_one_lt_rank hr (0 : ℂ))

theorem leftPatch_pathConnected : IsPathConnected leftPatch := by
  letI puncturedPathConnected := puncturedZero_pathConnected
  refine ⟨basePt, base_left, fun x hx => ?_⟩
  let c := max (basePt : ℂ).re (x : ℂ).re
  have hbase : 0 < (basePt : ℂ).re := by rw [base_re]; norm_num
  have hc : 0 < c := hbase.trans_le (le_max_left _ _)
  have hlt : c < 3 / 4 := max_lt base_left hx
  let F := compress c hc hlt
  let p := PathConnectedSpace.somePath halfPoint (forgetSecond x)
  have h0 : F halfPoint = basePt := compress_fixes c hc hlt basePt (le_max_left _ _)
  have h1 : F (forgetSecond x) = x := compress_fixes c hc hlt x (le_max_right _ _)
  refine ⟨(p.map F.continuous).cast h0.symm h1.symm, fun t => ?_⟩
  exact compress_left c hc hlt (p t)

theorem rightPatch_pathConnected : IsPathConnected rightPatch := by
  have he : mirror '' leftPatch = rightPatch := by
    ext z
    constructor
    · rintro ⟨w, hw, rfl⟩
      change mirror (mirror w) ∈ leftPatch
      rwa [mirror_involutive]
    · intro hz
      exact ⟨mirror z, hz, mirror_involutive z⟩
  rw [← he]
  exact leftPatch_pathConnected.image mirror.continuous

def strip : Set ℂ := {z | (1 / 4 : ℝ) < z.re ∧ z.re < 3 / 4}

theorem strip_convex : Convex ℝ strip :=
  (convex_halfSpace_re_gt _).inter (convex_halfSpace_re_lt _)

def stripToU (z : strip) : U := ⟨z.val, by
  have ⟨hl, hr⟩ := z.property
  exact ⟨fun h => by rw [h, Complex.zero_re] at hl; norm_num at hl,
    fun h => by rw [h, Complex.one_re] at hr; norm_num at hr⟩⟩

theorem patches_inter_pathConnected : IsPathConnected (leftPatch ∩ rightPatch) := by
  have hnonempty : strip.Nonempty := ⟨basePt.val, (mem_rightPatch basePt).mp base_right, base_left⟩
  letI stripPathConnected : PathConnectedSpace strip :=
    isPathConnected_iff_pathConnectedSpace.mp (strip_convex.isPathConnected hnonempty)
  have hc : Continuous stripToU := continuous_subtypeVal.subtype_mk _
  have he : range stripToU = leftPatch ∩ rightPatch := by
    ext z
    constructor
    · rintro ⟨w, rfl⟩
      exact ⟨w.property.2, (mem_rightPatch _).mpr w.property.1⟩
    · rintro ⟨hl, hr⟩
      exact ⟨⟨z.val, (mem_rightPatch z).mp hr, hl⟩, Subtype.ext rfl⟩
  rw [← he]
  exact isPathConnected_range hc

end Bolza.R2EOctagonBelyiSide.PeripheralPatches
