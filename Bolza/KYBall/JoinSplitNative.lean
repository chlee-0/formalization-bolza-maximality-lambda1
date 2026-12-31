/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.JoinSplitNativeBasis
import Bolza.KYBall.JoinSplitAntipodal
import Bolza.NativeBeltramiBounds

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace Bolza.KYBall.JoinSplitNative

open Complex GluedCurve MeasureTheory WPNativeBolzaEvaluation
open T3NativeCharacterIdentity (entries variation_sum splitting_sum)
open scoped BigOperators

variable {G : Geometry} {A : ThinPartAmbientL2.Cover G.group G.disjoint}

local notation "μ" => BolzaSpectralInput.nativeVolume G
local notation "NU" => GeneratorTransport.sourceSelected MeasurableFrame.canonicalCover G.rho
local notation "ν" => fun k : Fin 3 => I • NU k
local notation "a" => fun (P : Inputs.Frame G A) i => Reference.gradient G (P.phi (i + 2))
local notation "b" => fun (P : Inputs.Frame G A) => FormPullback.variation μ (ν 0) (a P 0) (a P 2)
local notation "scale" => HarmonicBasis.scale G

private theorem old_integrable (P : Inputs.Frame G A) (k i j : Fin 3) :
    Integrable (fun p => (ν k p * a P i p * a P j p).re) μ := by
  obtain ⟨_, hg, _, _⟩ := T3NativeH1Coefficient.quotient_admission G A
  have ha (l : Fin 3) : MemLp (a P l) 2 μ :=
    MemLp.ae_eq (T3NativeH1Coefficient.smooth_raw_ae G A (P.phi (l + 2)) (P.smooth (l + 2)))
      (hg (Reference.lift G A (P.phi (l + 2)) (P.smooth (l + 2))))
  obtain ⟨c, hc⟩ := (NativeBeltramiBounds.nu_bounds G k).2.2.2
  exact GradientForm.variation_integrable (NativeBeltramiBounds.nu_bounds G k).2.2.1 hc (ha i) (ha j)

private theorem old_pure_entry (P : Inputs.Frame G A) (y : Budgets.Triple) (i j : Fin 3) :
    Budgets.B P 0 y (i + 2) (j + 2) = Octahedral.splitting (b P) (scale • T3Corrector.DT y) i j := by
  let v : Budgets.Triple := scale • T3Corrector.DT y
  have hν : T3NativeFullEnergy.nativeMu G 0 y = ∑ k, v k • ν k := by
    rw [NativeSplittingUngated.nativeMu_decomposition]
    simp [v, HarmonicBasis.scale]
  have hAxis (k : Fin 3) : FormPullback.variation μ (ν k) (a P i) (a P j) =
      Octahedral.splitting (b P) (Octahedral.axis k) i j :=
    congrFun (congrFun (JoinSplitNativeBasis.imaginary_basis P k) i) j
  change FormPullback.variation μ (T3NativeFullEnergy.nativeMu G 0 y) (a P i) (a P j) =
    Octahedral.splitting (b P) v i j
  rw [hν, variation_sum μ Finset.univ v ν (a P i) (a P j) (fun k _ => old_integrable P k i j)]
  simp_rw [hAxis]
  exact splitting_sum (b P) v i j

private theorem pure_scaled_matrix (P : Inputs.Frame G A) (y : Budgets.Triple) :
    Budgets.B P 0 y = (scale * b P) • Budgets.O y := by
  ext i j
  have hi : i + 1 + 2 = i := by fin_cases i <;> rfl
  have hj : j + 1 + 2 = j := by fin_cases j <;> rfl
  -- The legacy splitting uses a minus sign in the XY entry.
  -- The normalized harmonic direction has the opposite sign in slot 2.
  have h := old_pure_entry P y (i + 1) (j + 1)
  rw [hi, hj] at h
  rw [h]
  fin_cases i <;> fin_cases j <;>
    simp [Octahedral.splitting, Budgets.O, T3Corrector.DT, T3Corrector.dt, Pi.smul_apply,
      Matrix.smul_apply, smul_eq_mul] <;> ring

private theorem scale_beta_eq_alpha (P : Inputs.Frame G A) :
    scale * b P = Inputs.alpha P := by
  have h := congrFun (congrFun (pure_scaled_matrix P (TraceQuadSlot.e 2)) 0) 1
  have hα : Budgets.B P 0 (TraceQuadSlot.e 2) 0 1 = Inputs.alpha P :=
    JoinSplitting.alpha_eq P
  rw [hα] at h
  simpa [Budgets.O, Matrix.smul_apply, smul_eq_mul, TraceQuadSlot.e] using h.symm

private theorem real_zero (hS : S_B) (P : Inputs.Frame G A) (x : Budgets.Triple) :
    Budgets.B P x 0 = 0 := by
  let L := JoinSplitting.splitMatrix hS P
  have h : L (-(x, (0 : Budgets.Triple))) = L (x, 0) := by
    change Budgets.B P (-x) (-(0 : Budgets.Triple)) = Budgets.B P x 0
    rw [neg_zero]
    exact JoinSplitAntipodal.splitting_eq P x 0
  rw [map_neg] at h
  ext i j
  have he := congrFun (congrFun h i) j
  change -(Budgets.B P x 0 i j) = Budgets.B P x 0 i j at he
  change Budgets.B P x 0 i j = 0
  linarith only [he]

/-- Native first-variation matrix in KY's X, Y, Z order. -/
theorem split_matrix (hS : S_B) (P : Inputs.Frame G A) (x y : Budgets.Triple) :
    Budgets.B P x y = Inputs.alpha P • Budgets.O y := by
  let L := JoinSplitting.splitMatrix hS P
  have hadd : L (x, y) = L (x, 0) + L (0, y) := by
    rw [← map_add]
    simp
  change Budgets.B P x y = Budgets.B P x 0 + Budgets.B P 0 y at hadd
  rw [hadd, real_zero hS P x, zero_add, pure_scaled_matrix, scale_beta_eq_alpha]

/-- The trace pairing of the native splitting with the literal KY weights. -/
theorem split_trace (hS : S_B) (P : Inputs.Frame G A) (x y : Budgets.Triple) :
    Budgets.SplitTrace P x y :=
  JoinWeightCoordinates.splitTrace_of_upstream P x y (split_matrix hS P x y)

end Bolza.KYBall.JoinSplitNative
