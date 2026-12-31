/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.IntegralMixedTransport
import Bolza.KYBall.IntegralRegularity
import Bolza.KYBall.JoinEnergyCovectors
import Bolza.FormPullbackAe

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace Bolza.KYBall.IntegralMixedEntries

open GluedCurve MeasureTheory WPNativeBolzaEvaluation
open IntegralMixedTransport
open scoped BigOperators ENNReal

variable {G : Geometry} {A : ThinPartAmbientL2.Cover G.group G.disjoint}

local notation "μ" => BolzaSpectralInput.nativeVolume G
local notation "X" => EnergyFrame.X
local notation "NU" => GeneratorTransport.sourceSelected MeasurableFrame.canonicalCover G.rho
local notation "dZ" => fun (P : Inputs.Frame G A) i => Reference.gradient G (Inputs.Z P i)

theorem variation_transport (ch : FormPullback.Change μ)
    (n a b n' a' b' : Space → ℂ) (r s t : ℝ)
    (hn : ch.beltrami n =ᵐ[μ] r • n') (ha : ch.covector a =ᵐ[μ] s • a')
    (hb : ch.covector b =ᵐ[μ] t • b') :
    FormPullback.variation μ n a b = (r * s * t) * FormPullback.variation μ n' a' b' := by
  rw [← FormPullback.variation_smul]
  exact (FormPullback.variation_invariant ch n a b).symm.trans
    (FormPullbackAe.variation_congr_ae _ _ _ _ _ _ _ hn ha hb)

/-- Coefficients of the real linear direction in (Q_1(\varphi_i,Z_j)). -/
def entry (P : Inputs.Frame G A) (k i j : Fin 3) : ℝ :=
  FormPullback.variation μ (Inputs.mu G k) (X P i) (dZ P j)

theorem rotate_entry (P : Inputs.Frame G A) (g : Rotation) (k i j : Fin 3) :
    entry P k i j = (g.directionSign k * g.sign i * g.det) *
      entry P (g.perm k) (g.perm i) (g.perm j) := by
  obtain ⟨ch, _, _, hμ, hX, hZ⟩ := rotation_law P g
  exact variation_transport ch _ _ _ _ _ _ _ _ _ (hμ k) (hX i) (hZ j)

theorem off_axis (P : Inputs.Frame G A) (k i j : Fin 3) (hki : k ≠ i) :
    entry P k i j = 0 := by
  have hX := rotate_entry P .halfX k i j
  have hZ := rotate_entry P .halfZ k i j
  fin_cases k <;> fin_cases i <;> norm_num [Fin.ext_iff] at hki
  all_goals
    norm_num [Rotation.directionSign, Rotation.sign, Rotation.perm, Rotation.det] at hX hZ
    apply CharZero.eq_neg_self_iff.mp
    first | exact hX | exact hZ

theorem imaginary_zero (P : Inputs.Frame G A) (k i j : Fin 3) :
    FormPullback.variation μ (Complex.I • Inputs.mu G k) (X P i) (dZ P j) = 0 := by
  obtain ⟨ch, _, hi, hX, hZ⟩ :=
    JoinEnergyCovectors.antipodal P (fun _ => (-1 : ℝ))
  have hm : ch.beltrami (Complex.I • Inputs.mu G k) = Complex.I • Inputs.mu G k := by
    let r := HarmonicBasis.scale G * T3Corrector.dt k
    have hs : Complex.I • (r • NU k) = (r : ℂ) • (Complex.I • NU k) := by
      rw [CharacterPremiseLaws.smul_ofReal, smul_comm]
    rw [axis_scaled G k]
    change ch.beltrami (Complex.I • (r • NU k)) = Complex.I • (r • NU k)
    rw [hs, ChangeComp.beltrami_smul, hi k]
  have hcorrector : EnergyFrame.Y P (fun _ => (-1 : ℝ)) j = dZ P j := by
    funext p
    change -((-1 : ℝ) • (dZ P j p)) = _
    rw [neg_one_smul, neg_neg]
  have hZj := hZ j
  rw [hcorrector] at hZj
  have hm' : ch.beltrami (Complex.I • Inputs.mu G k) =ᵐ[μ] Complex.I • Inputs.mu G k :=
    Filter.EventuallyEq.of_eq hm
  have h := variation_transport ch (Complex.I • Inputs.mu G k) (X P i) (dZ P j)
    (Complex.I • Inputs.mu G k) (X P i) (dZ P j) 1 (-1) 1
    (by simpa only [one_smul] using hm')
    (by simpa only [neg_one_smul] using hX i)
    (by simpa only [one_smul] using hZj)
  linarith only [h]

theorem integrable_of_top {n a b : Space → ℂ} (hn : MemLp n ∞ μ)
    (ha : MemLp a 2 μ) (hb : MemLp b 2 μ) :
    Integrable (fun p => (n p * a p * b p).re) μ := by
  have h := Complex.reCLM.integrable_comp ((ha.integrable_mul hb).mul_of_top_right hn)
  simpa only [Function.comp_apply, Complex.reCLM_apply, Pi.mul_apply, mul_assoc] using h

theorem row_sum (P : Inputs.Frame G A) (inp : Inputs.Bounds P) (i : Fin 3) :
    (∑ j, entry P i i j) = 0 := by
  obtain ⟨_, _, _, D, hm, hD⟩ := T3NativeH1Coefficient.quotient_admission G A
  let F := FormPullback.form μ D (Inputs.mu G i)
    (fun u v => integrable_of_top (IntegralRegularity.axis_top P inp i) (hm u) (hm v))
  let Z := JoinCorrectorTransport.z P
  have hphi : D (EnergyFrame.phi P i) =ᵐ[μ] X P i :=
    (hD _).trans (T3NativeH1Coefficient.smooth_raw_ae G A (P.phi i) (P.smooth i))
  have hZ (j : Fin 3) : D (Z j) =ᵐ[μ] dZ P j :=
    (hD _).trans (T3NativeH1Coefficient.smooth_raw_ae G A (Inputs.Z P j) (Inputs.smooth_Z P j))
  have hEntry (j : Fin 3) : entry P i i j = F (EnergyFrame.phi P i) (Z j) :=
    FormPullbackAe.variation_congr_ae _ _ _ _ _ _ _ (Filter.EventuallyEq.refl _ _) hphi.symm (hZ j).symm
  simp only [hEntry, ← map_sum, Z, JoinCorrectorTransport.z_sum, map_zero]

end Bolza.KYBall.IntegralMixedEntries
