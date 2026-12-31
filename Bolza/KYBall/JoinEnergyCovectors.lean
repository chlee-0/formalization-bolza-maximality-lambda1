/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.JoinCorrectorTransport
import Bolza.KYBall.EnergySymmetry
import Bolza.AntipodalFrame

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace Bolza.KYBall.JoinEnergyCovectors

open GluedCurve MeasureTheory WPNativeBolzaEvaluation
open scoped BigOperators

variable {G : Geometry} {A : ThinPartAmbientL2.Cover G.group G.disjoint}

local notation "μ" => BolzaSpectralInput.nativeVolume G
local notation "H" => Reference.H1 G A
local notation "val" => Reference.value G A
local notation "U" => GeneratorTransport.sourceSelected MeasurableFrame.canonicalCover G.rho

/-- The opposite parities come from the native action on the smooth H1 lifts. -/
theorem antipodal (P : Inputs.Frame G A) (x : Budgets.Triple) :
    ∃ ch : FormPullback.Change μ,
      (∀ i, ch.beltrami (U i) = -U i) ∧
      (∀ i, ch.beltrami (Complex.I • U i) = Complex.I • U i) ∧
      (∀ i, ch.covector (EnergyFrame.X P i) =ᵐ[μ] -(EnergyFrame.X P i)) ∧
      (∀ i, ch.covector (EnergyFrame.Y P x i) =ᵐ[μ] EnergyFrame.Y P x i) := by
  obtain ⟨R, ch, hVal, _, _, hMap, _, hCov, hReal, hImag, _⟩ :=
    AntipodalFrame.antipodal_frame G A
  have hVal' (u : H) : (val (R u) : Space → ℝ) =ᵐ[μ] fun p => val u (ch.map p) := by
    filter_upwards [hVal u] with p hp
    simpa only [hMap p] using hp
  have ho (i : Fin 3) : R (EnergyFrame.phi P i) = -(EnergyFrame.phi P i) := by
    simpa only [neg_one_smul, EnergyFrame.phi] using
      JoinCorrectorTransport.lift_pullback ch R hVal' (P.phi i) (P.phi i)
        (P.smooth i) (P.smooth i) (-1)
        (fun p => by simp only [hMap p, P.odd, neg_one_mul])
  have he (i : Fin 3) : R (JoinCorrectorTransport.z P i) = JoinCorrectorTransport.z P i := by
    simpa only [one_smul] using
      JoinCorrectorTransport.lift_pullback ch R hVal' (Inputs.Z P i) (Inputs.Z P i)
        (Inputs.smooth_Z P i) (Inputs.smooth_Z P i) 1
        (fun p => by simp only [hMap p, Inputs.Z, P.odd, neg_sq, one_mul])
  have hu (i : Fin 3) : R (EnergyFrame.corrector P x i) = EnergyFrame.corrector P x i := by
    change R (-(x i • JoinCorrectorTransport.z P i)) = -(x i • JoinCorrectorTransport.z P i)
    rw [map_neg, map_smul, he]
  obtain ⟨_, _, _, D, _, hD⟩ := T3NativeH1Coefficient.quotient_admission G A
  obtain ⟨hX, hY⟩ := EnergyFrame.smooth_readouts P x D (fun f hf =>
    (hD (Reference.lift G A f hf)).trans (T3NativeH1Coefficient.smooth_raw_ae G A f hf))
  refine ⟨ch, hReal, hImag, ?_, ?_⟩
  · intro i
    have hc := hCov D hD (EnergyFrame.phi P i)
    rw [ho, map_neg] at hc
    filter_upwards [hc, hX i, ch.preserving.quasiMeasurePreserving.ae_eq_comp (hX i)]
      with p hp hq hr
    change -(D (EnergyFrame.phi P i) p) = ch.covector (D (EnergyFrame.phi P i)) p at hp
    change D (EnergyFrame.phi P i) (ch.map p) = EnergyFrame.X P i (ch.map p) at hr
    simpa only [FormPullback.Change.covector, hq, hr, Pi.neg_apply] using hp.symm
  · intro i
    have hc := hCov D hD (EnergyFrame.corrector P x i)
    rw [hu] at hc
    filter_upwards [hc, hY i, ch.preserving.quasiMeasurePreserving.ae_eq_comp (hY i)]
      with p hp hq hr
    change D (EnergyFrame.corrector P x i) (ch.map p) = EnergyFrame.Y P x i (ch.map p) at hr
    simpa only [FormPullback.Change.covector, hq, hr] using hp.symm

end Bolza.KYBall.JoinEnergyCovectors
