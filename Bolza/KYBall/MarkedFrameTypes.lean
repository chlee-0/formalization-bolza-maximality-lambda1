/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.Inputs
import Bolza.SpectralTrace.RhoLiftBase

noncomputable section

namespace Bolza.KYBall.MarkedFrameTypes

open GluedCurve MeasureTheory SpectralTrace

local notation "marked" => SigmaLiftBase.markedComparison

abbrev markedGeometry := R2FMetricTransport.geometry marked

abbrev Intertwiner := RhoLiftBase.Intertwiner marked

/-- A common native L2 scale, in KY's [X,Y,Z] order. The marked
intertwiner's input basis has order [Z,X,Y]. -/
def Realizes (A : ThinPartAmbientL2.Cover markedGeometry.group markedGeometry.disjoint)
    (T : Intertwiner) (P : Inputs.Frame markedGeometry A) (a : ℝ) : Prop :=
  ∀ i : Fin 3,
    Reference.value markedGeometry A (Reference.lift markedGeometry A (P.phi i) (P.smooth i)) =
      a • T (Pi.basisFun ℝ (Fin 3) (i + 1))

def SpansFirst (A : ThinPartAmbientL2.Cover markedGeometry.group markedGeometry.disjoint)
    (T : Intertwiner) : Prop :=
  Submodule.span ℝ (Set.range fun i => T (Pi.basisFun ℝ (Fin 3) i)) =
    BolzaSpectralInput.eigenspace markedGeometry A

def FrameRealization (A : ThinPartAmbientL2.Cover markedGeometry.group markedGeometry.disjoint) :
    Prop :=
  ∀ T : Intertwiner, T ≠ 0 → SpansFirst A T →
    ∃ (P : Inputs.Frame markedGeometry A) (a : ℝ), a ≠ 0 ∧ Realizes A T P a

end Bolza.KYBall.MarkedFrameTypes

namespace Bolza.KYBall.MarkedFrame

open MarkedFrameTypes

/-- Supply the smooth representatives and their common normalization. -/
abbrev FrameRealization (A : ThinPartAmbientL2.Cover markedGeometry.group markedGeometry.disjoint) :
    Prop :=
  MarkedFrameTypes.FrameRealization A

end Bolza.KYBall.MarkedFrame
