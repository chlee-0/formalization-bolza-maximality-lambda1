/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.SpectralTrace.SigmaLiftTileDomain
import Bolza.SpectralTrace.NativeFundamentalDomain
import Bolza.R2FMetricTransport.Base
import Mathlib.MeasureTheory.Group.FundamentalDomain

noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BolzaFN.C7Theta.OctagonCellVolume

open MeasureTheory
open scoped UpperHalfPlane
open R2EOctagonBelyiSide.Action (octagonGroup)
open ThinPartNativeDirichlet (cell)
open ThinPartAmbientCharts (action)
open SpectralTrace.SigmaLiftTiles (surfaceDomain)
open SpectralTrace.SigmaLiftTileDomain (surfaceDomain_fundamental)
open R2FMetricTransport.Base (disjoint analytic)

/-- The closed Dirichlet cell and the union of the 48 marked tiles have
the same native measure because both are fundamental domains. -/
theorem cell_volume_eq_domain (x : ℍ) :
    (volume : Measure ℍ) (cell octagonGroup x) = volume surfaceDomain := by
  letI : MulAction octagonGroup ℍ := action octagonGroup
  letI : Countable octagonGroup := SpectralTrace.NativeFundamentalDomain.countable octagonGroup disjoint
  letI : MeasurableConstSMul octagonGroup ℍ :=
    ⟨fun g => (SpectralTrace.NativeDeckVolume.measurePreserving octagonGroup disjoint analytic g).measurable⟩
  letI : SMulInvariantMeasure octagonGroup ℍ volume :=
    SpectralTrace.NativeDeckVolume.invariant octagonGroup disjoint analytic
  have hc := SpectralTrace.NativeFundamentalDomain.isFundamentalDomain octagonGroup disjoint analytic x
  exact (hc.covolume_eq_volume volume).symm.trans
    (surfaceDomain_fundamental.covolume_eq_volume volume)

end Bolza.PaperSkeleton.BolzaFN.C7Theta.OctagonCellVolume
