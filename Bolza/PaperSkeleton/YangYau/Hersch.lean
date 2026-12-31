/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.YangYau.HerschSmooth
import Bolza.PaperSkeleton.YangYau.HerschBalance
import Bolza.PaperSkeleton.YangYau.HerschFibres

/-!
The Hersch step of the Yang–Yau argument. The sphere map is supplied
with its smoothness and finite fibres.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.YangYau.Hersch

open MeasureTheory Set
open scoped ContDiff Manifold
open PaperSkeleton.Model (Surface)
open ThinPartFermi (Plane)
open HerschBase (AmbientSpace UnitSphere coordinate)
open LipschitzNativeH1.Admission (SourceH1 sourceValue sourceVolume volume_eq)

local notation "P" => 𝓘(ℝ, Plane)

/-- A supplied smooth finite-fibre sphere map yields three mean-zero elements of
the full native scalar H¹ domain, all from the same Hersch transformation. -/
theorem exists_balanced_coordinates (X : Surface) (Φ : X.carrier → UnitSphere)
    (hΦ : ContMDiff P (𝓡 2) ∞ Φ)
    (hfinite : ∀ p : UnitSphere, (Φ ⁻¹' {p}).Finite) :
    ∃ (a : AmbientSpace) (ha : ‖a‖ < 1) (u : Fin 3 → SourceH1 X),
      ContMDiff P (𝓡 2) ∞ (TauCeti.herschHomeomorph ha ∘ Φ) ∧
      ∀ i : Fin 3,
        (sourceValue X (u i) =ᵐ[sourceVolume X]
          fun x => coordinate i (TauCeti.herschHomeomorph ha (Φ x))) ∧
        (∫ x, sourceValue X (u i) x ∂sourceVolume X) = 0 := by
  classical
  obtain ⟨a, ha, hmean⟩ := HerschBalance.exists_balance_of_null_fibres X Φ hΦ.continuous
    (HerschFibres.null_fibres_of_finite X Φ hfinite)
  let G : X.carrier → UnitSphere := TauCeti.herschHomeomorph ha ∘ Φ
  have hG : ContMDiff P (𝓡 2) ∞ G := HerschSmooth.smooth_postcompose X Φ hΦ ha
  have hadmit (i : Fin 3) : ∃ v : SourceH1 X,
      sourceValue X v =ᵐ[sourceVolume X] fun x => coordinate i (G x) :=
    HerschSmooth.smooth_coordinate_admission X G hG i
  choose u hu using hadmit
  refine ⟨a, ha, u, hG, fun i => ⟨hu i, ?_⟩⟩
  rw [integral_congr_ae (hu i), ← volume_eq X]
  exact HerschBalance.coordinate_integral_zero X G hG.continuous hmean i

end Bolza.PaperSkeleton.YangYau.Hersch
