/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.IntegratedChart.TrialPhysical.SquareValue
import Bolza.PaperSkeleton.SurfaceTheta.DoubleTrial.Descent
import Bolza.ThetaFamily.DoubleAtlasCuffFoot
import Bolza.ThetaFamily.DoubleCuffCoverage

/-! The actual cuff fold in the marking of the four-square length map. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.IntegratedChart.TrialPhysical.Cuff

open Set
open PaperSkeleton.Theta (Triple)
open KYFiniteReplay.Basic (Trial)
open HyperbolicPolygons.Hexagon (RightAngledHexagon)
open HyperbolicPants.Gluing HyperbolicPants.CuffPath
open ThetaFamily.CuffCircle ThetaFamily.Double
open ThetaFamily.DoubleAtlasBall (pieceInclusion)
open ThetaFamily.DoubleAtlasCuffArclength (cuffParam_left_half)
open ThetaFamily.DoubleAtlasCuffFoot (cuffParam_negative_half)
open ThetaFamily.DoubleCuffCoverage (cuff_range_pieces half_surj_side)
open SurfaceTheta.DoubleTrial.Descent (CuffCompatible)
open SquareValue (sheetSign constantTrace amplitude)

/-- Twist in full cuff-length units, using the start of the labelled half-path. -/
def twist (H : RightAngledHexagon) (u : Triple) : Triple := fun i => period H i * u i

private def trace (H : RightAngledHexagon) (u : Triple) (z : Trial) (i : Fin 3)
    (x : ℝ) : ℝ :=
  constantTrace z i + amplitude z i *
    Real.cos (Real.pi * (x / H.length (cuffIndex i) - u i))

private theorem trace_periodic (H : RightAngledHexagon) (u : Triple) (z : Trial)
    (i : Fin 3) : Function.Periodic (trace H u z i) (period H i) := by
  intro x
  have hd := (H.length_pos (cuffIndex i)).ne'
  have h : Real.pi * ((x + period H i) / H.length (cuffIndex i) - u i) =
      Real.pi * (x / H.length (cuffIndex i) - u i) + 2 * Real.pi := by
    rw [period]
    field_simp [hd] <;> ring
  rw [trace, trace, h, Real.cos_add_two_pi]

private theorem trace_fold (H : RightAngledHexagon) (u : Triple) (z : Trial)
    (i : Fin 3) (x : ℝ) :
    trace H u z i (twist H u i - x) = trace H u z i x := by
  have hd := (H.length_pos (cuffIndex i)).ne'
  have h : Real.pi * ((twist H u i - x) / H.length (cuffIndex i) - u i) =
      -(Real.pi * (x / H.length (cuffIndex i) - u i)) := by
    rw [twist, period]
    field_simp [hd] <;> ring
  rw [trace, trace, h, Real.cos_neg]

variable {H : RightAngledHexagon} (u : Triple) (z : Trial) (f : Pants H → ℝ)

private theorem trace_on_circle
    (hf : ∀ b i (r : unitInterval), f (pieceInclusion H b (half H i r)) =
      constantTrace z i + amplitude z i * Real.cos (Real.pi * (sheetSign b * (r : ℝ) - u i)))
    (i : Fin 3) (s : AddCircle (period H i)) :
    f (cuffParam H i s) = (trace_periodic H u z i).lift s := by
  have hmem : cuffParam H i s ∈ range (cuff H i) := by
    rw [← cuffParam_range]
    exact mem_range_self s
  rw [cuff_range_pieces] at hmem
  have hd := (H.length_pos (cuffIndex i)).ne'
  rcases hmem with ⟨p, hp, he⟩ | ⟨p, hp, he⟩
  · obtain ⟨r, rfl⟩ := half_surj_side H i p hp
    have h := cuffParam_left_half H i r
    have hs := cuffParam_injective H i (he.symm.trans h.symm)
    rw [hs, (trace_periodic H u z i).lift_coe, h]
    have harg : H.length (cuffIndex i) * (r : ℝ) / H.length (cuffIndex i) = r :=
      mul_div_cancel_left₀ _ hd
    rw [trace, harg]
    simpa [sheetSign, pieceInclusion] using hf false i r
  · obtain ⟨r, rfl⟩ := half_surj_side H i p hp
    have h := cuffParam_negative_half H i r
    have hs := cuffParam_injective H i (he.symm.trans h.symm)
    rw [hs, (trace_periodic H u z i).lift_coe, h]
    have harg : -(H.length (cuffIndex i) * (r : ℝ)) / H.length (cuffIndex i) = -(r : ℝ) := by
      rw [neg_div, mul_div_cancel_left₀ _ hd]
    rw [trace, harg]
    simpa [sheetSign, pieceInclusion] using hf true i r

/-- The exact two half-cuff traces give compatibility with the native
sewing on the full circle, including both seam feet. -/
theorem compatible_of_half_values
    (hf : ∀ b i (r : unitInterval), f (pieceInclusion H b (half H i r)) =
      constantTrace z i + amplitude z i * Real.cos (Real.pi * (sheetSign b * (r : ℝ) - u i))) :
    CuffCompatible (twist H u) f := by
  intro i s
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective s
  rw [paired, ThetaFamily.Fold.fold_coe, trace_on_circle u z f hf, trace_on_circle u z f hf,
    (trace_periodic H u z i).lift_coe, (trace_periodic H u z i).lift_coe, trace_fold]

end Bolza.PaperSkeleton.IntegratedChart.TrialPhysical.Cuff
