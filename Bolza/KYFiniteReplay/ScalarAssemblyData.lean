/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYFiniteReplay.Analytic
import Bolza.KYFiniteReplay.HyperbolicLookup
import Bolza.KYFiniteReplay.PhaseGrid
import Bolza.KYFiniteReplay.ScalarLiterals

set_option autoImplicit false

namespace Bolza.KYFiniteReplay.ScalarAssembly

open Analytic (Scalars)
open ScalarConstants (piInterval ratioInterval)

/-- The replay uses the Taylor evaluator intervals in units of
`2^-96` for the hyperbolic functions and outward-rounded phases for
the leaf arithmetic, with pinned bounds for pi and the native Bolza ratio. -/
def scalars : Scalars where
  pi := piInterval
  bolzaRatio := ratioInterval
  cosh := HyperbolicLookup.cosh
  sinh := HyperbolicLookup.sinh
  phase := PhaseGrid.phase

end Bolza.KYFiniteReplay.ScalarAssembly
