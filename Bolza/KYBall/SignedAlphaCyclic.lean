/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.BoundCertificate.Splitting
import Bolza.KYBall.IntegralMixedTransport
import Bolza.GeneratorBeltramiImag

/-! The cyclic average of the raw KY α row on the native weak H1 domain.
The trial-value law uses the actual lift of the cycle, in `(X,Y,Z)` order. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Bolza.KYBall.SignedAlphaCyclic

open GluedCurve MeasureTheory WPNativeBolzaEvaluation
open BoundCertificate.NativeVariation
open GeneratorTransport (Generator)
open scoped BigOperators

attribute [local instance] T3AxialBaseline.sourcePseudoMetric
  T3AxialBaseline.sourceCharts T3AxialBaseline.sourceManifold

variable {G : Geometry} {A : ThinPartAmbientL2.Cover G.group G.disjoint}

local notation "μ" => BolzaSpectralInput.nativeVolume G
local notation "d" => coefficient (G := G) (A := A)
local notation "NU" => GeneratorTransport.sourceSelected MeasurableFrame.canonicalCover G.rho

/-- The unnormalized imaginary field in the same native frame as the weak gradients. -/
def rawDirection (G : Geometry) (n : ℝ) (k : Fin 3) : Space → ℂ :=
  n • (Complex.I • Inputs.mu G k)

private theorem rawDirection_cycle (n : ℝ) (ch : FormPullback.Change μ)
    (hanti : ch.anti = false)
    (hB : ∀ k, ch.beltrami (NU k) = (Generator.cycle.sign k : ℂ) • NU (Generator.cycle.index k))
    (k : Fin 3) :
    ch.beltrami (rawDirection G n k) = rawDirection G n (k + 2) := by
  funext p
  simp only [rawDirection, IntegralMixedTransport.axis_scaled, ← CharacterPremiseLaws.smul_ofReal,
    GeneratorBeltramiImag.beltrami_smul, hanti, FormPullback.twist, Bool.false_eq_true,
    if_false, hB, Pi.smul_apply, smul_eq_mul]
  fin_cases k <;>
    norm_num [Generator.index, Generator.sign, T3Corrector.dt, Complex.ofReal_mul,
      Complex.ofReal_neg] <;> ring

private def entry (n : ℝ) (f : Fin 3 → Reference.H1 G A) (i : Fin 3) : ℝ :=
  q1 (G := G) (A := A) (rawDirection G n (i + 2)) (f i) (f (i + 1))

private theorem cycle_change (n : ℝ) (f : Fin 3 → Reference.H1 G A)
    (hcycle : ∀ i, (fun p => Reference.value G A (f i) (Generator.cycle.homeomorph p))
      =ᵐ[μ] (Reference.value G A (f (i + 2)) : Space → ℝ)) :
    ∃ ch : FormPullback.Change μ,
      (∀ k, ch.beltrami (rawDirection G n k) =ᵐ[μ] rawDirection G n (k + 2)) ∧
      ∀ j, ch.covector (d (f j)) =ᵐ[μ] d (f (j + 2)) := by
  obtain ⟨R, ch, hVal, _, _, _, hAnti, hCov, hB⟩ :=
    GeneratorBeltramiAction.generator_beltrami_change G A .cycle
  obtain ⟨D, _, hD, _⟩ := T3NativeFullEnergy.admission G A
  have hR (j : Fin 3) : R (f j) = f (j + 2) := by
    apply Subtype.ext
    change Reference.value G A (R (f j)) = Reference.value G A (f (j + 2))
    apply Lp.ext
    exact (hVal (f j)).trans (hcycle j)
  refine ⟨ch, fun k => Filter.EventuallyEq.of_eq (rawDirection_cycle n ch hAnti hB k), ?_⟩
  intro j
  have h := hCov D hD (f j)
  rw [hR j] at h
  exact (ChangeComp.covector_congr_ae ch _ _ (hD (f j)).symm).trans
    (h.symm.trans (hD (f (j + 2))))

private theorem entry_cycle (n : ℝ) (f : Fin 3 → Reference.H1 G A)
    (hcycle : ∀ i, (fun p => Reference.value G A (f i) (Generator.cycle.homeomorph p))
      =ᵐ[μ] (Reference.value G A (f (i + 2)) : Space → ℝ)) (i : Fin 3) :
    entry n f i = entry n f (i + 2) := by
  obtain ⟨ch, hfield, hd⟩ := cycle_change n f hcycle
  unfold entry q1
  rw [← add_right_comm i 1 2]
  exact (FormPullback.variation_invariant ch (rawDirection G n (i + 2))
    (d (f i)) (d (f (i + 1)))).symm.trans
      (FormPullbackAe.variation_congr_ae μ _ _ _ _ _ _ (hfield (i + 2)) (hd i) (hd (i + 1)))

private def summand (n : ℝ) (f : Fin 3 → Reference.H1 G A) (i : Fin 3) (p : Space) : ℝ :=
  -8 * (rawDirection G n (i + 2) p * d (f i) p * d (f (i + 1)) p).re

/-- The signed average in the three cyclic slots, before the chart Jacobian. -/
def density (n : ℝ) (f : Fin 3 → Reference.H1 G A) (p : Space) : ℝ :=
  (1 / 3) * ∑ i : Fin 3, summand n f i p

private theorem summand_integrable (n : ℝ) (f : Fin 3 → Reference.H1 G A)
    (hS : ∀ᵐ p ∂μ, Inputs.S G p ≤ 2 * (0.378 : ℝ) ^ 2) (i : Fin 3) :
    Integrable (summand n f i) μ := by
  obtain ⟨D, hD, hRaw, _⟩ := T3NativeFullEnergy.admission G A
  have hd (j : Fin 3) : MemLp (d (f j)) 2 μ := (memLp_congr_ae (hRaw (f j))).mp (hD (f j))
  have hm : Measurable (Inputs.mu G (i + 2)) := by
    rw [Inputs.mu_eq_nativeMu]
    exact T3NativeAnalyticInputsBoundEq.measurable G _ _
  have hDir : rawDirection G n (i + 2) =
      fun p => (n : ℂ) * (Complex.I * Inputs.mu G (i + 2) p) := by
    funext p
    simp only [rawDirection, Pi.smul_apply, smul_eq_mul, Complex.real_smul]
  have hMeas : Measurable (rawDirection G n (i + 2)) := by
    rw [hDir]
    exact measurable_const.mul (measurable_const.mul hm)
  have hcap : ∀ᵐ p ∂μ, ‖rawDirection G n (i + 2) p‖ ≤ ‖n‖ * 0.378 := by
    filter_upwards [BoundCertificate.Beltrami.axis_cap G (i + 2) hS] with p hp
    simpa only [rawDirection, Pi.smul_apply, smul_eq_mul, norm_smul, norm_mul, Complex.norm_I,
      one_mul] using mul_le_mul_of_nonneg_left hp (norm_nonneg n)
  exact (GradientForm.variation_integrable hMeas.aestronglyMeasurable hcap
    (hd i) (hd (i + 1))).const_mul (-8)

theorem density_integrable (n : ℝ) (f : Fin 3 → Reference.H1 G A)
    (hS : ∀ᵐ p ∂μ, Inputs.S G p ≤ 2 * (0.378 : ℝ) ^ 2) :
    Integrable (density n f) μ :=
  (integrable_finsetSum _ (fun i _ => summand_integrable n f hS i)).const_mul (1 / 3)

/-- The same weak coefficient used by the signed row reads the native
Dirichlet energy with the half-gradient normalization. -/
theorem energy_eq_coefficient (u : Reference.H1 G A) :
    Reference.energy G A u u = 4 * ∫ p, ‖d u p‖ ^ 2 ∂μ := by
  obtain ⟨D, _, hRaw, hEnergy, _⟩ := T3NativeFullEnergy.admission G A
  have hCoefficient : D u =ᵐ[μ] d u := hRaw u
  calc
    _ = GradientForm.energy μ (D u) := (hEnergy u).symm
    _ = _ := by
      unfold GradientForm.energy
      refine congrArg (fun e : ℝ => 4 * e) (integral_congr_ae ?_)
      filter_upwards [hCoefficient] with p hp
      rw [hp]

/-- Averaging the signed cyclic terms gives the single ordered native entry. -/
theorem integral_density_eq_entry (n : ℝ) (f : Fin 3 → Reference.H1 G A)
    (hS : ∀ᵐ p ∂μ, Inputs.S G p ≤ 2 * (0.378 : ℝ) ^ 2)
    (hcycle : ∀ i, (fun p => Reference.value G A (f i) (Generator.cycle.homeomorph p))
      =ᵐ[μ] (Reference.value G A (f (i + 2)) : Space → ℝ)) :
    (∫ p, density n f p ∂μ) =
      q1 (G := G) (A := A) (n • BoundCertificate.Beltrami.splittingDirection G) (f 0) (f 1) := by
  have hi (i : Fin 3) : (∫ p, summand n f i p ∂μ) = entry n f i := by
    simp only [summand, integral_const_mul, entry, q1, FormPullback.variation]
  have h02 : entry n f 0 = entry n f 2 := entry_cycle n f hcycle 0
  have h10 : entry n f 1 = entry n f 0 := entry_cycle n f hcycle 1
  change (∫ p, (1 / 3 : ℝ) * ∑ i : Fin 3, summand n f i p ∂μ) = entry n f 0
  rw [integral_const_mul, integral_finsetSum _ (fun i _ => summand_integrable n f hS i)]
  simp only [Fin.sum_univ_three, hi, h10, ← h02] <;> ring

end Bolza.KYBall.SignedAlphaCyclic
