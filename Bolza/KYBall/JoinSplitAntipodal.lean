/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.JoinSplitting
import Bolza.AntipodalFrame
import Bolza.NativeSplittingUngated
import Bolza.FormPullbackAe

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace Bolza.KYBall.JoinSplitAntipodal

open Complex GluedCurve MeasureTheory WPNativeBolzaEvaluation Bundle
open scoped Manifold

attribute [local instance] T3AxialBaseline.sourcePseudoMetric
  T3AxialBaseline.sourceCharts T3AxialBaseline.sourceManifold

variable {G : Geometry} {A : ThinPartAmbientL2.Cover G.group G.disjoint}

local notation "μ" => BolzaSpectralInput.nativeVolume G
local notation "NU" => GeneratorTransport.sourceSelected MeasurableFrame.canonicalCover G.rho
local notation "H" => Reference.H1 G A
local notation "φ" => fun (P : Inputs.Frame G A) i => Reference.lift G A (P.phi i) (P.smooth i)
local notation "dφ" => fun (P : Inputs.Frame G A) i => Reference.gradient G (P.phi i)

private def beltramiRealLinear (ch : FormPullback.Change μ) : (Space → ℂ) →ₗ[ℝ] (Space → ℂ) where
  toFun := ch.beltrami
  map_add' f g := by
    funext p
    simp only [FormPullback.Change.beltrami, Pi.add_apply]
    cases ch.anti <;> simp [FormPullback.twist, add_mul]
  map_smul' r f := by
    change ch.beltrami (r • f) = r • ch.beltrami f
    rw [← CharacterPremiseLaws.smul_ofReal r f, ChangeComp.beltrami_smul,
      CharacterPremiseLaws.smul_ofReal]

private theorem coefficient_swap (ch : FormPullback.Change μ)
    (hX : ∀ n, ch.beltrami (NU n) = -NU n)
    (hY : ∀ n, ch.beltrami (I • NU n) = I • NU n)
    (x y : Budgets.Triple) :
    ch.beltrami (T3NativeFullEnergy.nativeMu G x y) = T3NativeFullEnergy.nativeMu G (-x) y := by
  let L := beltramiRealLinear ch
  have hx (n : Fin 3) : L (NU n) = -NU n := hX n
  have hy (n : Fin 3) : L (I • NU n) = I • NU n := hY n
  change L (T3NativeFullEnergy.nativeMu G x y) = _
  rw [NativeSplittingUngated.nativeMu_decomposition G x y,
    NativeSplittingUngated.nativeMu_decomposition G (-x) y]
  simp only [map_add, map_sum, map_smul, hx, hy, map_neg, Pi.smul_apply, Pi.neg_apply,
    smul_neg, neg_smul]

private theorem odd_lift (P : Inputs.Frame G A) (i : Fin 3)
    (ch : FormPullback.Change μ) (hMap : ∀ p, ch.map p = Antipodal.antipodal p) :
    (fun p => Reference.value G A (φ P i) (Antipodal.antipodal p)) =ᵐ[μ]
      fun p => -(Reference.value G A (φ P i) p) := by
  have h := T3AxialBaseline.liftSmooth_ae G A (P.phi i) (P.smooth i)
  filter_upwards [ch.preserving.quasiMeasurePreserving.ae_eq_comp h, h] with p h₁ h₂
  change Reference.value G A (φ P i) (ch.map p) = P.phi i (ch.map p) at h₁
  rw [hMap p] at h₁
  change Reference.value G A (φ P i) p = P.phi i p at h₂
  change Reference.value G A (φ P i) (Antipodal.antipodal p) = -(Reference.value G A (φ P i) p)
  rw [h₁, h₂, P.odd]

/-- Antipodal parity of the actual first-variation matrix. -/
theorem splitting_eq (P : Inputs.Frame G A) (x y : Budgets.Triple) :
    Budgets.B P (-x) y = Budgets.B P x y := by
  obtain ⟨R, ch, _, _, _, hMap, _, hCov, hReal, hImag, _, _, hOdd, _⟩ :=
    AntipodalFrame.antipodal_frame G A
  obtain ⟨_, _, _, D, _, hD⟩ := T3NativeH1Coefficient.quotient_admission G A
  have hd (i : Fin 3) : D (φ P i) =ᵐ[μ] dφ P i :=
    (hD (φ P i)).trans (T3NativeH1Coefficient.smooth_raw_ae G A (P.phi i) (P.smooth i))
  have hCovOdd (i : Fin 3) : ch.covector (D (φ P i)) =ᵐ[μ] -(dφ P i) := by
    have hh := hCov D hD (φ P i)
    rw [hOdd (φ P i) (odd_lift P i ch hMap), map_neg] at hh
    refine hh.symm.trans ?_
    filter_upwards [hd i] with p hp
    exact congrArg (fun z : ℂ => -z) hp
  have hSwap := coefficient_swap ch hReal hImag x y
  ext i j
  let ν := T3NativeFullEnergy.nativeMu G x y
  let ν' := T3NativeFullEnergy.nativeMu G (-x) y
  change FormPullback.variation μ ν' (dφ P i) (dφ P j) =
    FormPullback.variation μ ν (dφ P i) (dφ P j)
  calc
    _ = FormPullback.variation μ ν' (-(dφ P i)) (-(dφ P j)) := by
      simpa [neg_one_smul] using
        (FormPullback.variation_smul μ 1 (-1) (-1) ν' (dφ P i) (dφ P j)).symm
    _ = FormPullback.variation μ (ch.beltrami ν) (ch.covector (D (φ P i)))
        (ch.covector (D (φ P j))) := by
      apply FormPullbackAe.variation_congr_ae
      · exact Filter.EventuallyEq.of_eq hSwap.symm
      · exact (hCovOdd i).symm
      · exact (hCovOdd j).symm
    _ = FormPullback.variation μ ν (D (φ P i)) (D (φ P j)) :=
      FormPullback.variation_invariant ch ν _ _
    _ = _ := FormPullbackAe.variation_congr_ae μ _ _ _ _ _ _
      (Filter.EventuallyEq.refl _ _) (hd i) (hd j)

end Bolza.KYBall.JoinSplitAntipodal
