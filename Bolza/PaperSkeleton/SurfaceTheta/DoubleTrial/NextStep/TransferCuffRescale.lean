/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.SurfaceTheta.DoubleTrial.PantsProducerHalfCuffs
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.SurfaceTheta.DoubleTrial.NextStep.TransferCuffRescale

open HyperbolicPolygons.Hexagon
open HyperbolicPants.Gluing HyperbolicPants.CuffPath
open ThetaFamily.CuffCircle ThetaFamily.Fold
open PantsProducerCuff PantsProducerHalfCuffs

/-! The cuff step of the theta transfer, with the signed producer arclength
convention. -/

/-- Rescale the oriented arclength circle by the target-to-source length ratio. -/
def rescale {L M : ℝ} (hL : 0 < L) (hM : 0 < M) : AddCircle L ≃ₜ AddCircle M :=
  AddCircle.homeomorphAddCircle L M hL.ne' hM.ne'

theorem rescale_coe {L M : ℝ} (hL : 0 < L) (hM : 0 < M) (s : ℝ) :
    rescale hL hM (s : AddCircle L) = (((M / L) * s : ℝ) : AddCircle M) := by
  have hs : s * (L⁻¹ * M) = M / L * s := by
    rw [div_eq_mul_inv]
    ring
  rw [rescale, AddCircle.homeomorphAddCircle_apply_mk, hs]

/-- The rescaling carries reflection at `t / 2` to reflection at `(M / L) * t / 2`. -/
theorem rescale_fold {L M : ℝ} (hL : 0 < L) (hM : 0 < M) (t : ℝ) (s : AddCircle L) :
    rescale hL hM (fold L t s) = fold M ((M / L) * t) (rescale hL hM s) := by
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective s
  simp only [fold_coe, rescale_coe, mul_sub]

private theorem scale_half {L M : ℝ} (hL : 0 < L) : (M / L) * (L / 2) = M / 2 := by
  rw [← mul_div_assoc, div_mul_cancel₀ _ hL.ne']

/-- Both fold points scale with the arclength, including the second point's half-period shift. -/
theorem rescale_fold_points {L M : ℝ} (hL : 0 < L) (hM : 0 < M) (t : ℝ) :
    rescale hL hM ((t / 2 : ℝ) : AddCircle L) =
      ((((M / L) * t) / 2 : ℝ) : AddCircle M) ∧
    rescale hL hM ((t / 2 + L / 2 : ℝ) : AddCircle L) =
      ((((M / L) * t) / 2 + M / 2 : ℝ) : AddCircle M) := by
  have ht : (M / L) * (t / 2) = ((M / L) * t) / 2 := (mul_div_assoc _ _ _).symm
  constructor
  · rw [rescale_coe, ht]
  · rw [rescale_coe, mul_add, ht, scale_half hL]

/-- The two seam-foot shifts (indices 0 and 2) and the middle-cuff reversal
commute with length transfer. -/
theorem rescale_nativeArclength {L M : ℝ} (hL : 0 < L) (hM : 0 < M)
    (i : Fin 3) (s : AddCircle L) :
    rescale hL hM (nativeArclength L i s) =
      nativeArclength M i (rescale hL hM s) := by
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective s
  by_cases hi : i = 1
  · simp only [nativeArclength, if_pos hi, ← AddCircle.coe_neg, rescale_coe, mul_neg]
  · simp only [nativeArclength, if_neg hi, ← AddCircle.coe_add, rescale_coe, mul_add,
      scale_half hL]

theorem rawTwist_rescale (L M : ℝ) (i : Fin 3) (t : ℝ) :
    rawTwist i ((M / L) * t) = (M / L) * rawTwist i t := by
  by_cases hi : i = 1
  · simp only [rawTwist, if_pos hi, mul_neg]
  · simp only [rawTwist, if_neg hi]

theorem rescale_producer_fold {L M : ℝ} (hL : 0 < L) (hM : 0 < M)
    (i : Fin 3) (t : ℝ) (s : AddCircle L) :
    rescale hL hM (fold L t (nativeArclength L i s)) =
      nativeArclength M i (fold M (rawTwist i ((M / L) * t)) (rescale hL hM s)) := by
  rw [rescale_fold, rescale_nativeArclength, fold_nativeArclength]

/-- Transfer between the actual cuff ranges of the two seam-double pants. -/
def cuffRescale (H K : RightAngledHexagon) (i : Fin 3) :
    Set.range (cuff H i) ≃ₜ Set.range (cuff K i) :=
  (cuffHomeomorph H i).symm.trans
    ((rescale (period_pos H i) (period_pos K i)).trans (cuffHomeomorph K i))

theorem cuffRescale_apply (H K : RightAngledHexagon) (i : Fin 3)
    (s : AddCircle (period H i)) :
    cuffRescale H K i (cuffHomeomorph H i s) =
      cuffHomeomorph K i (rescale (period_pos H i) (period_pos K i) s) := by
  simp only [cuffRescale, Homeomorph.trans_apply, Homeomorph.symm_apply_apply]

private theorem cuffFold_on_circle (H : RightAngledHexagon) (i : Fin 3)
    (t : ℝ) (s : AddCircle (period H i)) :
    cuffFold H i t (cuffHomeomorph H i s) =
      cuffHomeomorph H i (fold (period H i) t s) := by
  change cuffHomeomorph H i (fold (period H i) t
    ((cuffHomeomorph H i).symm (cuffHomeomorph H i s))) = _
  rw [Homeomorph.symm_apply_apply]

/-- The cuff rescaling intertwines the exact physical fold pairings. -/
theorem cuffRescale_fold (H K : RightAngledHexagon) (i : Fin 3) (t : ℝ)
    (x : Set.range (cuff H i)) :
    cuffRescale H K i (cuffFold H i t x) =
      cuffFold K i ((period K i / period H i) * t) (cuffRescale H K i x) := by
  obtain ⟨s, rfl⟩ := (cuffHomeomorph H i).surjective x
  simp only [cuffFold_on_circle, cuffRescale_apply, rescale_fold]

theorem cuffRescale_producer_apply (H K : RightAngledHexagon) (i : Fin 3)
    (s : AddCircle (period H i)) :
    cuffRescale H K i (cuffHomeomorph H i (nativeArclength (period H i) i s)) =
      cuffHomeomorph K i (nativeArclength (period K i) i
        (rescale (period_pos H i) (period_pos K i) s)) := by
  rw [cuffRescale_apply, rescale_nativeArclength]

private theorem scale_half_length (H K : RightAngledHexagon) (i : Fin 3) (u : ℝ) :
    (period K i / period H i) * (H.length (cuffIndex i) * u) =
      K.length (cuffIndex i) * u := by
  have h (J : RightAngledHexagon) : period J i / 2 = J.length (cuffIndex i) := by
    rw [period]
    ring
  rw [← h H, ← h K, ← mul_assoc, scale_half (period_pos H i)]

/-- At a fixed producer fraction the positive cuff half maps to the target right half. -/
theorem cuffRescale_producer_right (H K : RightAngledHexagon) (i : Fin 3) (u : unitInterval) :
    (cuffRescale H K i (cuffHomeomorph H i (nativeArclength (period H i) i
      ((H.length (cuffIndex i) * (u : ℝ) : ℝ) : AddCircle (period H i))))).val =
      right K (half K i (nativeHalfParam i u)) := by
  rw [cuffRescale_producer_apply, rescale_coe, scale_half_length, cuffHomeomorph_apply,
    cuffParam_producer_right]

/-- At a fixed producer fraction the negative cuff half maps to the target left half. -/
theorem cuffRescale_producer_left (H K : RightAngledHexagon) (i : Fin 3) (u : unitInterval) :
    (cuffRescale H K i (cuffHomeomorph H i (nativeArclength (period H i) i
      ((-(H.length (cuffIndex i) * (u : ℝ)) : ℝ) : AddCircle (period H i))))).val =
      left K (half K i (nativeHalfParam i u)) := by
  rw [cuffRescale_producer_apply, rescale_coe, mul_neg, scale_half_length, cuffHomeomorph_apply,
    cuffParam_producer_left]

end Bolza.PaperSkeleton.SurfaceTheta.DoubleTrial.NextStep.TransferCuffRescale
