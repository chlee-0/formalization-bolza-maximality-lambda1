/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.NativeConeChamberPartition
import Bolza.KYBall.Reference

/-! Count the squared component contributions to the native chamber integral. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

namespace Bolza.KYBall.NativeTrialChamberCount

open Bundle GluedCurve MeasureTheory Set
open scoped BigOperators Manifold UpperHalfPlane
open ThinPartCoordinateChambers (Label motion sourceChamber)
open WPNativeBolzaEvaluation (Geometry)

attribute [local instance] T3AxialBaseline.sourcePseudoMetric
  T3AxialBaseline.sourceCharts T3AxialBaseline.sourceManifold

local notation "crd" => SphereGeneratorAction.coordinates
local notation "P" => 𝓘(ℝ, ThinPartFermi.Plane)

private theorem label_fiber :
    ∀ i j : Fin 3, (Finset.univ.filter (fun g : Label => g.1.symm i = j)).card = 16 := by
  decide

/-- In an inverse label, each coordinate occurs equally often as the
source of the selected component. -/
theorem sum_inverse_label (i : Fin 3) (f : Fin 3 → ℝ) :
    (∑ g : Label, f (g.1.symm i)) = 16 * ∑ j : Fin 3, f j := by
  calc
    _ = ∑ g : Label, ∑ j : Fin 3, if g.1.symm i = j then f j else 0 := by simp
    _ = ∑ j : Fin 3, ∑ g : Label, if g.1.symm i = j then f j else 0 := Finset.sum_comm
    _ = ∑ j : Fin 3, 16 * f j := by
      apply Finset.sum_congr rfl
      intro j _
      rw [← Finset.sum_filter, Finset.sum_const, label_fiber, nsmul_eq_mul, Nat.cast_ofNat]
    _ = _ := (Finset.mul_sum Finset.univ f 16).symm

/-- The signed chamber partition gives the factor 16 before splitting
the reference chamber into its two sheets. The exact component
covariance under the same inverse lifts is the remaining row. -/
theorem component_integral (G : Geometry) (D : Label → Space ≃ᵐ Space)
    (hD : ∀ g p, crd (D g p) = motion g (crd p))
    (hm : ∀ g, MeasurePreserving (D g) (BolzaSpectralInput.nativeVolume G)
      (BolzaSpectralInput.nativeVolume G))
    (f : Fin 3 → Space → ℝ) (i : Fin 3)
    (hf : Integrable (f i) (BolzaSpectralInput.nativeVolume G))
    (hCov : ∀ g : Label,
      (fun p => f i ((D g).symm p)) =ᵐ[(BolzaSpectralInput.nativeVolume G).restrict (sourceChamber crd)]
        f (g.1.symm i)) :
    (∫ p, f i p ∂BolzaSpectralInput.nativeVolume G) =
      16 * ∑ j : Fin 3, ∫ p in sourceChamber crd, f j p ∂BolzaSpectralInput.nativeVolume G := by
  letI := LocalMaximalityModelMetric.bundle (gC := G.metric)
  calc
    _ = ∑ g : Label, ∫ p in sourceChamber crd, f i ((D g).symm p) ∂BolzaSpectralInput.nativeVolume G :=
      NativeConeChamberPartition.chamber_integrals_of_lifts G D hD hm (f i) hf
    _ = ∑ g : Label, ∫ p in sourceChamber crd, f (g.1.symm i) p ∂BolzaSpectralInput.nativeVolume G :=
      Finset.sum_congr rfl (fun g _ => integral_congr_ae (hCov g))
    _ = _ := sum_inverse_label i (fun j => ∫ p in sourceChamber crd, f j p ∂BolzaSpectralInput.nativeVolume G)

end Bolza.KYBall.NativeTrialChamberCount

#print axioms Bolza.KYBall.NativeTrialChamberCount.sum_inverse_label
#print axioms Bolza.KYBall.NativeTrialChamberCount.component_integral
