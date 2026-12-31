/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.FrameRealizeGram
import Bolza.KYBall.FrameRealizeSmooth
import Bolza.KYBall.FrameRealizeRotations

/-! Frame realization from an explicitly supplied spanning intertwiner.
The antipodal oddness hypothesis applies to the entire first eigenspace. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Bolza.KYBall.FrameRealize

open GluedCurve MeasureTheory SpectralTrace MarkedFrameTypes
open FrameRealizeColumns FrameRealizeGram FrameRealizeSmooth FrameRealizeRotations
open scoped InnerProductSpace

private def kyToSector : Equiv.Perm (Fin 3) where
  toFun i := i + 1
  invFun i := i + 2
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private theorem span_scaled (A : Cover) (T : Intertwiner) (hspan : SpansFirst A T)
    (a : ℝ) (ha : a ≠ 0) :
    Submodule.span ℝ (Set.range fun i : Fin 3 => a • column T (i + 1)) =
      BolzaSpectralInput.eigenspace markedGeometry A := by
  change Submodule.span ℝ (Set.range (column T)) =
    BolzaSpectralInput.eigenspace markedGeometry A at hspan
  have hperm : Set.range (fun i : Fin 3 => a • column T (i + 1)) =
      Set.range (fun i : Fin 3 => a • column T i) :=
    kyToSector.surjective.range_comp (fun i => a • column T i)
  rw [hperm, ← hspan]
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact Submodule.smul_mem _ a (Submodule.subset_span ⟨i, rfl⟩)
  · apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    have hi : a • column T i ∈ Submodule.span ℝ
        (Set.range (fun j : Fin 3 => a • column T j)) := Submodule.subset_span ⟨i, rfl⟩
    have hback := Submodule.smul_mem _ a⁻¹ hi
    rw [smul_smul, inv_mul_cancel₀ ha, one_smul] at hback
    exact hback

/-- Completes the exact frame proposition from the antipodal action on the first eigenspace. -/
theorem frame_realization_of_antipodal (A : Cover) (hodd : AntipodalOddOnFirst A) :
    MarkedFrame.FrameRealization A := by
  intro T hT hspan
  obtain ⟨a, ha, hOrtho⟩ := exists_common_scale T hT
  have hm (i : Fin 3) : a • column T i ∈ BolzaSpectralInput.eigenspace markedGeometry A :=
    Submodule.smul_mem _ a (column_mem A T hspan i)
  choose f hf hrep using fun i => exists_smooth_representative A (a • column T i) (hm i)
  have hvalue (i : Fin 3) := lift_value_eq A (hf i) (hrep i)
  have hs : Orthonormal ℝ (fun i : Fin 3 => a • column T (i + 1)) :=
    hOrtho.comp kyToSector kyToSector.injective
  let P : Inputs.Frame markedGeometry A :=
    { phi := fun i => f (i + 1)
      smooth := fun i => hf (i + 1)
      ortho := by simpa only [hvalue] using hs
      span_eq := by simpa only [hvalue] using span_scaled A T hspan a ha.ne'
      rotation := fun g p i => (generator_rows T a f hf hrep g (i + 1) p).trans
        (generator_row_in_ky_order (fun j => f j p) g i).symm
      quarter := fun p i => by
        have hi : (NativeQuarterCovariance.framePerm (i + 1) + 2) + 1 =
            NativeQuarterCovariance.framePerm (i + 1) := by
          fin_cases i <;> rfl
        simpa only [hi] using quarter_rows T a f hf hrep (i + 1) p
      odd := fun p i => antipodal_rows A hodd T hspan a f hf hrep (i + 1) p }
  exact ⟨P, a, ha.ne', fun i => hvalue (i + 1)⟩

end Bolza.KYBall.FrameRealize

set_option pp.fullNames true in
#print axioms Bolza.KYBall.FrameRealize.frame_realization_of_antipodal
