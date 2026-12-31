/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.HyperellipticQuotientG9SeparatorNeighborhood
public import Bolza.ThinPartSurfaceLift

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PeakMarkedChart.G5Periods

open Set PaperSkeleton.Model PaperSkeleton.ClosedGeodesics
open PaperSkeleton.Straightening.Carriers
open HyperellipticQuotientG9SeparatorCrossingPair HyperellipticQuotientG9SeparatorEmbeddedPeriods
open HyperellipticQuotientG9SeparatorDeckCommutator
open scoped UpperHalfPlane

/-- Embedded periods of the two ordered G5 curves, lifted from their common point. -/
structure Periods {X : GenusTwo} (P : CrossingPair X) where
  liftPoint : ℍ
  projects : X.val.projection liftPoint = P.center
  first : Path P.center P.center
  second : Path P.center P.center
  a : X.val.group
  b : X.val.group
  first_lift : BasedLift first liftPoint a
  second_lift : BasedLift second liftPoint b
  first_trace : range first = range P.first.path
  second_trace : range second = range P.second.path
  first_inj : InjOn first {t | (t : ℝ) < 1}
  second_inj : InjOn second {t | (t : ℝ) < 1}
  crossing : Crosses a b

variable {X : GenusTwo} {P : CrossingPair X}

theorem exists_periods (P : CrossingPair X) : Nonempty (Periods P) := by
  obtain ⟨z, hz⟩ := projection_surjective X.val P.center
  obtain ⟨g, p, hg, hgz, htg, hp, hpi, hpr⟩ :=
    exists_embedded_period_at P.first z (hz.symm ▸ P.center_mem.1)
  obtain ⟨k, q, hk, hkz, htk, hq, hqi, hqr⟩ :=
    exists_embedded_period_at P.second z (hz.symm ▸ P.center_mem.2)
  have hne : carrier g ≠ carrier k := by
    intro he
    exact P.traces_ne (htg.symm.trans ((congrArg (fun S : Set ℍ => X.val.projection '' S) he).trans htk))
  exact ⟨⟨z, hz, p.cast hz.symm hz.symm, q.cast hz.symm hz.symm, g, k,
    hp, hq, hpr, hqr, hpi, hqi, hg, hk, hne, z, hgz, hkz⟩⟩

def word (E : Periods P) : Path P.center P.center :=
  ((E.first.trans E.second).trans E.first.symm).trans E.second.symm

theorem word_lift (E : Periods P) :
    BasedLift (word E) E.liftPoint (ThinPartSurfaceLift.comm E.a E.b) :=
  ((E.first_lift.trans E.second_lift).trans E.first_lift.symm).trans E.second_lift.symm

end Bolza.PeakMarkedChart.G5Periods
