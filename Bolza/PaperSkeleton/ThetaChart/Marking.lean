/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.ThetaChart.Native
public import Bolza.LocalMaxChartMember
public import Bolza.LocalMaxTopComposeChart

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.ThetaChart.Marking

open Model Reference HarmonicModel Native LocalMaxChartMarked LocalMaxTopComponents
open WPNativeBolzaEvaluation (normedGroup)

/-- The marked class of a realized harmonic member on the fixed carrier. -/
def realizedPoint (B : BolzaWitness) {F : Field B}
    (M : RealizedMember B.geometry B.systoleInput F) : Marked :=
  LocalMaxChartMember.memberPoint B.geometry B.systoleInput
    (M.t • T3Corrector.DT M.xh, M.t • T3Corrector.DT M.yh) M.small M.cover

/-- The geometric readouts of the comparison deformation and the harmonic
family, with comparison of their marked classes left to the Bers input. -/
structure MarkedDeformation (B : BolzaWitness) where
  source : Coefficient B → Marked
  harmonic : Field B → Marked
  underlying : Marked → Surface
  harmonic_zero : harmonic 0 = basePoint B.geometry
  base_readout : Isometric (underlying (basePoint B.geometry)) (surface B)
  member_marking : ∀ (F : Field B) (M : RealizedMember B.geometry B.systoleInput F),
    wpNorm B F ≤ radius → harmonic F = realizedPoint B M
  member_readout : ∀ (F : Field B) (M : RealizedMember B.geometry B.systoleInput F)
      (o : MemberOrientation B M),
    wpNorm B F ≤ radius → Isometric (underlying (realizedPoint B M)) (memberSurface B M o)

/-- Family realization gives a member for each nonzero field in the ball
because production coordinates exhaust the native harmonic fields. -/
theorem realized_of_family (B : BolzaWitness)
    (family : FamilyRealization B.geometry B.systoleInput radius) (F : Field B)
    (hF : 0 < wpNorm B F) (hrad : wpNorm B F ≤ radius) :
    Nonempty (RealizedMember B.geometry B.systoleInput F) := by
  letI harmonicNorm := normedGroup B.systoleInput B.geometry
  have hpos : 0 < ‖F‖ := hF
  obtain ⟨x, y, hu, heq⟩ := LocalMaxTop.production_coordinates B.geometry B.systoleInput
    (LocalMaxTopComposeChart.chart_identification B.geometry) F hpos
  obtain ⟨hs, ⟨m⟩⟩ := family ‖F‖ x y hpos hrad hu
  exact ⟨⟨‖F‖, x, y, hpos, hu, heq, hs, m⟩⟩

end Bolza.PaperSkeleton.ThetaChart.Marking
