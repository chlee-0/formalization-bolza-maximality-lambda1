/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.SpectralTrace.EigenRegularityDeck
import Batteries.Tactic.OpenPrivate

/-! The full support of hyperbolic volume used to compare representatives. -/

namespace Bolza.SpectralTrace.SigmaExclusionVolume

open MeasureTheory
open scoped UpperHalfPlane

open private upper_open_positive from Bolza.SpectralTrace.EigenRegularityDeck

/-- The hyperbolic volume is positive on every nonempty open set. -/
theorem hyperbolicVolume_isOpenPosMeasure :
    Measure.IsOpenPosMeasure (volume : Measure ℍ) :=
  upper_open_positive

end Bolza.SpectralTrace.SigmaExclusionVolume
