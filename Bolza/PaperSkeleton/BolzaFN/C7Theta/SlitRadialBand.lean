/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Mathlib.Topology.UnitInterval
import Mathlib.Topology.Algebra.GroupWithZero
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BolzaFN.C7Theta.SlitRadialBand

open Set

variable {Y : Type*} [TopologicalSpace Y]

def band (inner outer : Y → ℝ) : Set (Y × ℝ) :=
  {p | inner p.1 ≤ p.2 ∧ p.2 ≤ outer p.1}

private def forward (inner outer : Y → ℝ) (h : ∀ y, inner y < outer y)
    (p : Y × unitInterval) : band inner outer := by
  let d := outer p.1 - inner p.1
  have hd : 0 ≤ d := sub_nonneg.mpr (h p.1).le
  have hlo := mul_nonneg hd p.2.property.1
  have hhi : d * p.2.val ≤ d := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left p.2.property.2 hd
  exact ⟨(p.1, inner p.1 + d * p.2.val),
     show inner p.1 ≤ inner p.1 + d * p.2.val ∧ inner p.1 + d * p.2.val ≤ outer p.1 from
        ⟨by linarith only [hlo], by
          change (outer p.1 - inner p.1) * p.2.val ≤ outer p.1 - inner p.1 at hhi
          change inner p.1 + (outer p.1 - inner p.1) * p.2.val ≤ outer p.1
          linarith only [hhi]⟩⟩

private def backward (inner outer : Y → ℝ) (h : ∀ y, inner y < outer y)
    (p : band inner outer) : Y × unitInterval := by
  let d := outer p.val.1 - inner p.val.1
  have hd : 0 < d := sub_pos.mpr (h p.val.1)
  refine (p.val.1, ⟨(p.val.2 - inner p.val.1) / d,
    div_nonneg (sub_nonneg.mpr p.property.1) hd.le, (div_le_one₀ hd).mpr ?_⟩)
  exact sub_le_sub_right p.property.2 _

/-- Normalize a band with varying inner and outer radii to a product
with a closed interval. -/
def bandChart (inner outer : Y → ℝ) (hi : Continuous inner) (ho : Continuous outer)
    (h : ∀ y, inner y < outer y) : (Y × unitInterval) ≃ₜ band inner outer where
  toFun := forward inner outer h
  invFun := backward inner outer h
  left_inv p := by
    apply Prod.ext
    · rfl
    · apply Subtype.ext
      change (inner p.1 + (outer p.1 - inner p.1) * p.2.val - inner p.1) /
        (outer p.1 - inner p.1) = p.2.val
      rw [add_sub_cancel_left, mul_comm, mul_div_cancel_right₀ _ (sub_pos.mpr (h p.1)).ne']
  right_inv p := by
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · change inner p.val.1 + (outer p.val.1 - inner p.val.1) *
        ((p.val.2 - inner p.val.1) / (outer p.val.1 - inner p.val.1)) = p.val.2
      rw [mul_div_cancel₀ _ (sub_pos.mpr (h p.val.1)).ne']
      ring
  continuous_toFun := by
    have hF : Continuous (fun p : Y × unitInterval => p.1) := continuous_fst
    have hT : Continuous (fun p : Y × unitInterval => p.2.val) :=
      continuous_subtypeVal.comp continuous_snd
    exact (hF.prodMk ((hi.comp hF).add (((ho.sub hi).comp hF).mul hT))).subtype_mk _
  continuous_invFun := by
    have hp : Continuous (fun p : band inner outer => p.val) := continuous_subtypeVal
    have hD : Continuous (fun p : band inner outer => outer p.val.1 - inner p.val.1) :=
      (ho.sub hi).comp hp.fst
    have hT := (hp.snd.sub (hi.comp hp.fst)).div hD
      (fun p => (sub_pos.mpr (h p.val.1)).ne')
    exact hp.fst.prodMk (hT.subtype_mk _)

theorem bandChart_one (inner outer : Y → ℝ) (hi : Continuous inner) (ho : Continuous outer)
    (h : ∀ y, inner y < outer y) (y : Y) :
    (bandChart inner outer hi ho h (y, 1)).val = (y, outer y) := by
  apply Prod.ext
  · rfl
  · change inner y + (outer y - inner y) * 1 = outer y
    ring

/-- Push the zero boundary to the inner boundary while keeping the
outer boundary and the angular coordinate fixed. -/
def compress (inner outer : Y → ℝ) (hi : Continuous inner) (ho : Continuous outer)
    (h0 : ∀ y, 0 < outer y) (h : ∀ y, inner y < outer y) :
    band (fun _ => 0) outer ≃ₜ band inner outer :=
  (bandChart (fun _ => 0) outer continuous_const ho h0).symm.trans (bandChart inner outer hi ho h)

theorem compress_outer (inner outer : Y → ℝ) (hi : Continuous inner) (ho : Continuous outer)
    (h0 : ∀ y, 0 < outer y) (h : ∀ y, inner y < outer y)
    (p : band (fun _ => 0) outer) (hp : p.val.2 = outer p.val.1) :
    (compress inner outer hi ho h0 h p).val = p.val := by
  let F := bandChart (fun _ => 0) outer continuous_const ho h0
  let G := bandChart inner outer hi ho h
  have hF : F (p.val.1, 1) = p :=
    Subtype.ext ((bandChart_one _ _ continuous_const ho h0 _).trans (Prod.ext rfl hp.symm))
  have hF' : F.symm p = (p.val.1, 1) :=
    (congrArg F.symm hF).symm.trans (F.symm_apply_apply _)
  change (G (F.symm p)).val = p.val
  rw [hF']
  exact (bandChart_one _ _ hi ho h _).trans (Prod.ext rfl hp.symm)

end Bolza.PaperSkeleton.BolzaFN.C7Theta.SlitRadialBand
