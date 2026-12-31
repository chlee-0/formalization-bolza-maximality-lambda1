/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.JoinEnergyGram
import Bolza.KYBall.MassFields
import Bolza.KYBall.NativeEigenFrame

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace Bolza.KYBall.JoinMassFrame

open GluedCurve MeasureTheory WPNativeBolzaEvaluation
open JoinCorrectorTransport
open scoped Manifold ContDiff BigOperators

attribute [local instance] T3AxialBaseline.sourcePseudoMetric
  T3AxialBaseline.sourceCharts T3AxialBaseline.sourceManifold

variable {G : Geometry} {A : ThinPartAmbientL2.Cover G.group G.disjoint}

local notation "μ" => BolzaSpectralInput.nativeVolume G

/-- The pointwise estimate applies to the representatives in the
supplied frame, by uniqueness of continuous representatives of native L2 values. -/
theorem frame_cap (P : Inputs.Frame G A) (hOdd : NativeEigenMaximum.AntipodalOddOnFirst G A) :
    ∀ p, Inputs.F P p ≤ 3 / (2 * Real.pi) := by
  let v (i : Fin 3) := Reference.value G A (Reference.lift G A (P.phi i) (P.smooth i))
  have hE (i : Fin 3) : v i ∈ BolzaSpectralInput.eigenspace G A := by
    rw [← P.span_eq]
    exact Submodule.subset_span ⟨i, rfl⟩
  obtain ⟨Φ, hCont, hRep, hCap⟩ := NativeEigenFrame.frame_bound G A hOdd (φ := v) P.ortho hE
  have hLift (i : Fin 3) : (v i : Space → ℝ) =ᵐ[μ] P.phi i :=
    T3AxialBaseline.liftSmooth_ae G A (P.phi i) (P.smooth i)
  have hEq (i : Fin 3) : P.phi i = Φ i :=
    FirstEigenRepresentative.eq_of_ae_eq G (P.smooth i).continuous (hCont i)
      (Filter.EventuallyEq.trans (Filter.EventuallyEq.symm (hLift i))
        (Filter.EventuallyEq.symm (hRep i)))
  intro p
  unfold Inputs.F
  simpa only [hEq] using (hCap p).1

/-- Read the native corrector pairing into the K7 Gram entries. -/
theorem corrector_gram (P : Inputs.Frame G A) : MassFields.CorrectorGram P := by
  intro i j
  let b := Reference.mass G A
  have hs : b (z P 1) (z P 0) = b (z P 0) (z P 1) := by
    simp only [b, JoinEnergyGram.mass_pair, mul_comm]
  have hg := TripleGram.gram_entries b (z P) (z_sum P)
    (JoinEnergyGram.full_permutation (fun i j => b (z P i) (z P j)) (cyclic P).1 hs) i j
  simpa only [b, JoinEnergyGram.mass_pair, Inputs.NZ, pow_two] using hg

end Bolza.KYBall.JoinMassFrame
