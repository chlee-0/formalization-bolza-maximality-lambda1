/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThetaFamily.Double

@[expose] public section
noncomputable section

namespace Bolza.PaperSkeleton.SurfaceTheta.DoubleTrial.Descent

open HyperbolicPolygons.Hexagon HyperbolicPants.Gluing
open ThetaFamily.CuffCircle ThetaFamily.Double

/-- The common pants function takes equal values at the two representatives
of every sewn cuff point. -/
def CuffCompatible {H : RightAngledHexagon} (t : Fin 3 → ℝ) (f : Pants H → ℝ) : Prop :=
  ∀ i s, f (cuffParam H i s) = f (paired H t i s)

/-- Use the same pants function on each copy of the sewn double. -/
def descend {H : RightAngledHexagon} {t : Fin 3 → ℝ} (f : Pants H → ℝ)
    (hf : CuffCompatible t f) : Double H t → ℝ :=
  lift (f ∘ Prod.snd) hf

theorem descend_incl {H : RightAngledHexagon} {t : Fin 3 → ℝ} (f : Pants H → ℝ)
    (hf : CuffCompatible t f) (b : Bool) (p : Pants H) :
    descend f hf (incl H t b p) = f p :=
  rfl

end Bolza.PaperSkeleton.SurfaceTheta.DoubleTrial.Descent
