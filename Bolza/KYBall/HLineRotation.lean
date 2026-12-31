/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.SpectralTrace.RhoLiftBase
import Bolza.ThinPartRotationTriple

/-! The native deck representation in the coordinate basis of the Temple triple. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.KYBall.HLineRotation

open SpectralTrace ThinPartRotationTriple
open BolzaTriangleGeometryDeckAction (curveDeckAction)
open BolzaTriangleGeometryIndex (reduceDeck)
open BolzaTriangleGeometryQuotient (deckQuotient)
open GeneratorTransport (Generator)
open NativeOctahedralRowsRepresentation (rho hgen)
open SigmaLiftBase (markedComparison)

abbrev rhoDeck : Representation ℝ deckQuotient Triple :=
  (rho markedComparison).comp reduceDeck

def generatorMap : Generator → Module.End ℝ Triple
  | .reciprocal => halfXMap
  | .negation => halfZMap
  | .cycle => cycleMap

/-- The inverse deck lifts give the two coordinate half-turns and the cycle. -/
theorem generatorMap_eq (g : Generator) (d : deckQuotient)
    (hd : curveDeckAction markedComparison d = g.homeomorph) :
    rhoDeck d⁻¹ = generatorMap g := by
  let e := Pi.basisFun ℝ (Fin 3)
  apply e.ext
  intro i
  change rho markedComparison (reduceDeck d⁻¹) (e i) = generatorMap g (e i)
  rw [hgen markedComparison g d hd]
  cases g <;> fin_cases i <;> funext j <;> fin_cases j <;>
    norm_num [e, generatorMap, halfXMap, halfZMap, cycleMap, halfX, halfZ, cycle,
      NativeTraceCovariance.trialSign, NativeTraceCovariance.axes,
      SphereGeneratorAction.matrix, Octahedral.turnX, Octahedral.turnZ, Octahedral.cycle,
      Pi.basisFun_apply, Pi.single_apply, Pi.smul_apply, smul_eq_mul]

end Bolza.KYBall.HLineRotation
