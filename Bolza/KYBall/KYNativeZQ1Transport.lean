/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.KYNativeZMixedVariation
import Bolza.KYBall.SignedAlphaDensityTransport

/-! Transport of the weak Q1 summands and the signed law of the admitted correctors. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.KYBall.KYNativeZQ1Transport

open GluedCurve MeasureTheory
open scoped BigOperators ContDiff Manifold
open WPNativeBolzaEvaluation (Geometry)
open BoundCertificate.NativeVariation (coefficient)
open NativeFrameRemainingBounds (trialCorrector)

attribute [local instance] T3AxialBaseline.sourcePseudoMetric
  T3AxialBaseline.sourceCharts T3AxialBaseline.sourceManifold

local notation "P" => 𝓘(ℝ, ThinPartFermi.Plane)
local notation "IR" => 𝓘(ℝ, ℝ)
local notation "μ[" G "]" => BolzaSpectralInput.nativeVolume G

variable {G : Geometry} {A : ThinPartAmbientL2.Cover G.group G.disjoint}

local notation "V" => Reference.H1 G A
local notation "val" => Reference.value G A
local notation "d" => coefficient (G := G) (A := A)

/-- A signed permutation of the trial columns sends the corrector to the
permuted difference of squares, with the sign determined by the order of
the two complementary axes. -/
theorem corrector_value_perm (t : Fin 3 → Space → ℝ) (ht : ∀ j, ContMDiff P IR 1 (t j))
    {φ : Space → Space} (hφ : MeasurePreserving φ μ[G] μ[G])
    (σ : Equiv.Perm (Fin 3)) (s : Fin 3 → ℝ) (hs : ∀ j, s j ^ 2 = 1)
    (hTrial : ∀ j p, t j (φ p) = s j * t (σ j) p)
    (reverse : Bool)
    (hOrder : ∀ i,
      σ (i + 1) = σ i + (if reverse then 2 else 1) ∧
      σ (i + 2) = σ i + (if reverse then 1 else 2)) (i : Fin 3) :
    (fun p => val (trialCorrector t ht i) (φ p)) =ᵐ[μ[G]]
      fun p => (if reverse then (-1 : ℝ) else 1) * val (trialCorrector t ht (σ i)) p := by
  filter_upwards
    [hφ.quasiMeasurePreserving.ae (KYNativeZCorrectorEnergy.corrector_value G A t ht i),
     KYNativeZCorrectorEnergy.corrector_value G A t ht (σ i)] with p hp hq
  rw [hp, hq, hTrial, hTrial, mul_pow, mul_pow, hs, hs, one_mul, one_mul,
    (hOrder i).1, (hOrder i).2]
  cases reverse <;> simp <;> ring

/-- The weak summand uses the same contraction as the classical readout. -/
def summand (ν : Fin 3 → Space → ℂ) (u w : Fin 3 → V) (i : Fin 3) (p : Space) : ℝ :=
  -8 * (ν i p * d (u i) p * d (w i) p).re

/-- Transport one Q1 summand through a frame change with cancelling signs. -/
theorem summand_transport (ch : FormPullback.Change μ[G])
    (ν : Fin 3 → Space → ℂ) (u w : Fin 3 → V)
    (σ : Equiv.Perm (Fin 3)) (b s r : ℝ) (i : Fin 3)
    (hSign : b * s * r = 1)
    (hν : ch.beltrami (ν i) =ᵐ[μ[G]] b • ν (σ i))
    (hu : ch.covector (d (u i)) =ᵐ[μ[G]] s • d (u (σ i)))
    (hw : ch.covector (d (w i)) =ᵐ[μ[G]] r • d (w (σ i))) :
    (fun p => summand ν u w i (ch.map p)) =ᵐ[μ[G]] summand ν u w (σ i) := by
  have h := (NativeMemberRowsH1DensityTransport.variation_density ch hν.symm hu.symm hw.symm).symm
  have hSignC : (b : ℂ) * (s : ℂ) * (r : ℂ) = 1 := by exact_mod_cast hSign
  filter_upwards [h] with p hp
  unfold summand
  rw [hp]
  simp only [Pi.smul_apply, Complex.real_smul]
  have hProd (x y z : ℂ) : ((b : ℂ) * x) * ((s : ℂ) * y) * ((r : ℂ) * z) = x * y * z := by
    calc
      _ = ((b : ℂ) * (s : ℂ) * (r : ℂ)) * (x * y * z) := by ring
      _ = _ := by rw [hSignC, one_mul]
  rw [hProd]

/-- A permutation of the transported summands leaves their average invariant. -/
theorem mean_invariant (ch : FormPullback.Change μ[G])
    (ν : Fin 3 → Space → ℂ) (u w : Fin 3 → V) (σ : Equiv.Perm (Fin 3))
    (h : ∀ i, (fun p => summand ν u w i (ch.map p)) =ᵐ[μ[G]] summand ν u w (σ i)) :
    (fun p => (∑ i, summand ν u w i (ch.map p)) / 3) =ᵐ[μ[G]]
      fun p => (∑ i, summand ν u w i p) / 3 := by
  filter_upwards [ae_all_iff.mpr h] with p hp
  refine congrArg (fun x : ℝ => x / 3) ?_
  exact (Finset.sum_congr rfl (fun i _ => hp i)).trans
    (Equiv.sum_comp σ (fun i => summand ν u w i p))

end Bolza.KYBall.KYNativeZQ1Transport

#print axioms Bolza.KYBall.KYNativeZQ1Transport.corrector_value_perm
#print axioms Bolza.KYBall.KYNativeZQ1Transport.summand_transport
#print axioms Bolza.KYBall.KYNativeZQ1Transport.mean_invariant
