/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.KleinResidualMomentLookup
import Bolza.KYBall.KleinResidualCheckInputs

/-! The finite products of the checked moment table give the literal wedge bound. -/

namespace Bolza.KYBall.KleinResidualExactSign

set_option autoImplicit false

open KleinResidualIntegerMoments (bilinear)
open KleinResidualMomentLookup (lookup commonDenominator commonDenominator_pos eval_lookup)
open KleinResidualCheckInputs
open KleinResidualPolynomialTable (q a b residualScale)
open MeasureTheory

theorem wedge_bound_of_integer_products
    (hQ : bilinear lookup q q = trialSquared)
    (hA : bilinear lookup a a = rationalLoadSquared)
    (hB : bilinear lookup b b = radicalLoadSquared)
    (hC : bilinear lookup a b = mixedLoad) :
    (∫ p in KleinResidualWedgeMoments.wedge KleinOctagonSquare.chi,
        KleinResidualSideLoad.sideLoad (3.83888726 : ℝ) p ^ 2) ≤
      (23 / 10 ^ 16 : ℝ) * ∫ p in KleinResidualWedgeMoments.wedge KleinOctagonSquare.chi,
        KleinResidualSideMass.sidePolynomial p ^ 2 := by
  apply KleinResidualCertificate.wedge_bound_of_pair_comparison
  apply KleinResidualIntegerComparison.comparison_of_gap lookup commonDenominator
    commonDenominator_pos _ (gap_checked lookup hQ hA hB hC)
  intro t ht u hu
  apply eval_lookup
  have ht' := coefficient_degree t ht
  have hu' := coefficient_degree u hu
  omega

end Bolza.KYBall.KleinResidualExactSign

#print axioms Bolza.KYBall.KleinResidualExactSign.wedge_bound_of_integer_products
