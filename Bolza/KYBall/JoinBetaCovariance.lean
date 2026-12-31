/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.JoinBetaMoments
import Bolza.KYBall.JoinBetaCovarianceGradient
import Bolza.KYBall.JoinBetaCovarianceScalar

namespace Bolza.KYBall.JoinBetaCovariance

open WPNativeBolzaEvaluation

/-- The KY β bounds on the native smooth frame and the literal round X,Y pair. -/
theorem beta_bounds {G : Geometry} {A : ThinPartAmbientL2.Cover G.group G.disjoint}
    (P : Inputs.Frame G A) (inp : Inputs.Bounds P) : Budgets.BetaBounds P :=
  JoinBeta.beta_bounds_of_upstream P inp
    (JoinBetaMoments.permutation_moments_of_upstream P
      (JoinBetaCovarianceScalar.S_generator A .cycle) JoinBetaCovarianceScalar.S_quarter
      (JoinBetaCovarianceGradient.gradient_cycle P) (JoinBetaCovarianceGradient.gradient_quarter P))

end Bolza.KYBall.JoinBetaCovariance
