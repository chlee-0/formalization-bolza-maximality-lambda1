/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.MarkedFrameTypes
import Bolza.SpectralTrace.FirstTripleMarked
import Bolza.SpectralTrace.NativeSixthSlot
import Bolza.SpectralTrace.WitnessSpectralTransport

noncomputable section
set_option autoImplicit false

namespace Bolza.SpectralTrace.FirstMultiplicityJoin

open R2FMetricTransport (geometry)
open SigmaLiftBase (markedComparison)
open WPNativeBolzaEvaluation (Geometry)

private abbrev markedGeometry := geometry markedComparison

theorem marked_first_triple (A : ThinPartAmbientL2.Cover markedGeometry.group markedGeometry.disjoint) :
    Module.finrank ℝ (BolzaSpectralInput.eigenspace markedGeometry A) = 3 ∧
      BolzaSpectralInput.lambdaB markedGeometry A < 96 / 25 ∧
      ∃ T : RhoLiftBase.Intertwiner markedComparison, T ≠ 0 ∧
        LinearMap.range T.toLinearMap = BolzaSpectralInput.eigenspace markedGeometry A :=
  FirstTripleMarked.first_multiplicity_of_sixth_slot A (NativeSixthSlot.sixth_slot_gt markedGeometry A)

theorem marked_spans_first (A : ThinPartAmbientL2.Cover markedGeometry.group markedGeometry.disjoint) :
    ∃ T : KYBall.MarkedFrameTypes.Intertwiner, T ≠ 0 ∧ KYBall.MarkedFrameTypes.SpansFirst A T := by
  obtain ⟨_, _, T, hT, hRange⟩ := marked_first_triple A
  refine ⟨T, hT, ?_⟩
  let L := T.toLinearMap
  let b := Pi.basisFun ℝ (Fin 3)
  change Submodule.span ℝ (Set.range fun i => L (b i)) = BolzaSpectralInput.eigenspace markedGeometry A
  have hImage : L '' Set.range b = Set.range (fun i => L (b i)) := (Set.range_comp' L b).symm
  rw [← hImage, ← Submodule.map_span, Module.Basis.span_eq, Submodule.map_top]
  exact hRange

theorem first_multiplicity (G : Geometry) (A : ThinPartAmbientL2.Cover G.group G.disjoint) :
    Module.finrank ℝ (BolzaSpectralInput.eigenspace G A) = 3 := by
  let B := ThinPartAmbientL2.canonicalCover markedGeometry.group markedGeometry.disjoint
  exact (WitnessSpectralTransport.first_multiplicity_eq G markedGeometry A B).trans
    (marked_first_triple B).1

#print axioms marked_first_triple
#print axioms marked_spans_first
#print axioms first_multiplicity

end Bolza.SpectralTrace.FirstMultiplicityJoin
