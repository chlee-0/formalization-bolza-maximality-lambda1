/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.Model

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.ThetaFamily.Dumbbell.DistortionMetric

open PaperSkeleton.Model (Surface intrinsicPseudoMetric)
open scoped ENNReal

/-- The two distance bounds use the actual intrinsic metrics on the carriers. -/
def IntrinsicBilipschitz {X Y : Surface} (K : ℝ) (f : X.carrier → Y.carrier) : Prop :=
  ∀ x y,
    @edist X.carrier (intrinsicPseudoMetric X).toEDist x y ≤ ENNReal.ofReal K *
      @edist Y.carrier (intrinsicPseudoMetric Y).toEDist (f x) (f y) ∧
    @edist Y.carrier (intrinsicPseudoMetric Y).toEDist (f x) (f y) ≤ ENNReal.ofReal K *
      @edist X.carrier (intrinsicPseudoMetric X).toEDist x y

end Bolza.ThetaFamily.Dumbbell.DistortionMetric
