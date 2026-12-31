/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThetaFamily.Double

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.SurfaceTheta.DoubleTrial.PantsProducerCuff

open HyperbolicPolygons.Hexagon
open ThetaFamily.CuffCircle ThetaFamily.Double ThetaFamily.Fold

/-- The producer arclength origin and orientation, expressed on the native cuff circle.
The first and third cuffs use the other seam foot. -/
def nativeArclength (ℓ : ℝ) (i : Fin 3) (s : AddCircle ℓ) : AddCircle ℓ :=
  if i = 1 then -s else s + ((ℓ / 2 : ℝ) : AddCircle ℓ)

/-- The fold parameter in the raw producer coordinate. -/
def rawTwist (i : Fin 3) (t : ℝ) : ℝ := if i = 1 then -t else t

theorem fold_nativeArclength (ℓ t : ℝ) (i : Fin 3) (s : AddCircle ℓ) :
    fold ℓ t (nativeArclength ℓ i s) =
      nativeArclength ℓ i (fold ℓ (rawTwist i t) s) := by
  by_cases h : i = 1
  · simp only [nativeArclength, rawTwist, if_pos h]
    simpa only [neg_neg] using (neg_fold ℓ (-t) s).symm
  · simpa only [nativeArclength, rawTwist, if_neg h] using fold_change_foot ℓ t s

/-- The raw reflection with the signed twist is the actual native cuff pairing. -/
theorem glue_nativeArclength (H : RightAngledHexagon) (t : Fin 3 → ℝ)
    (i : Fin 3) (s : AddCircle (period H i)) :
    incl H t false (cuffParam H i (nativeArclength (period H i) i s)) =
      incl H t true (cuffParam H i
        (nativeArclength (period H i) i (fold (period H i) (rawTwist i (t i)) s))) := by
  rw [← fold_nativeArclength]
  exact glue_eq H t i (nativeArclength (period H i) i s)

#print axioms fold_nativeArclength
#print axioms glue_nativeArclength

end Bolza.PaperSkeleton.SurfaceTheta.DoubleTrial.PantsProducerCuff
