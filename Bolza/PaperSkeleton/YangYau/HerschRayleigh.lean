/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.YangYau.Hersch
import Bolza.PaperSkeleton.YangYau.Rayleigh

noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.YangYau.HerschRayleigh

open MeasureTheory Set
open scoped BigOperators ContDiff Manifold
open Model (Surface lambda1 area)
open ThinPartFermi (Plane)
open HerschBase (AmbientSpace UnitSphere coordinate)
open LipschitzNativeH1.Admission (SourceH1 sourceValue sourceVolume sourceDirichlet)

/-- The components of a point on the round unit sphere have squares summing to one. -/
theorem coordinate_sq_sum (p : UnitSphere) : ∑ i, (coordinate i p) ^ 2 = 1 := by
  have hnorm : ‖(p : AmbientSpace)‖ = 1 := by
    simpa only [Metric.mem_sphere, dist_zero_right] using p.property
  calc
    ∑ i, (coordinate i p) ^ 2 = ‖(p : AmbientSpace)‖ ^ 2 :=
      (EuclideanSpace.real_norm_sq_eq _).symm
    _ = 1 := by rw [hnorm, one_pow]

/-- A smooth finite-fibre sphere map yields native Rayleigh trials after
Hersch centering. The coordinate identities refer to the same trials
as the Dirichlet sum. -/
theorem exists_balanced_rayleigh (X : Surface) (Φ : X.carrier → UnitSphere)
    (hΦ : ContMDiff 𝓘(ℝ, Plane) (𝓡 2) ∞ Φ)
    (hfinite : ∀ p : UnitSphere, (Φ ⁻¹' {p}).Finite) :
    ∃ (a : AmbientSpace) (ha : ‖a‖ < 1) (u : Fin 3 → SourceH1 X),
      ContMDiff 𝓘(ℝ, Plane) (𝓡 2) ∞ (TauCeti.herschHomeomorph ha ∘ Φ) ∧
      (∀ i, sourceValue X (u i) =ᵐ[sourceVolume X]
        fun x => coordinate i (TauCeti.herschHomeomorph ha (Φ x))) ∧
      lambda1 X * area X ≤ ∑ i, sourceDirichlet X (u i) (u i) := by
  obtain ⟨a, ha, u, hsmooth, hu⟩ := Hersch.exists_balanced_coordinates X Φ hΦ hfinite
  have hvalues (i : Fin 3) := (hu i).1
  have hunit : ∀ᵐ x ∂sourceVolume X, ∑ i, (sourceValue X (u i) x) ^ 2 = 1 := by
    filter_upwards [ae_all_iff.mpr hvalues] with x hx
    simp_rw [hx]
    exact coordinate_sq_sum (TauCeti.herschHomeomorph ha (Φ x))
  exact ⟨a, ha, u, hsmooth, hvalues, Rayleigh.lambda_area_le_of_trials X u
    (fun i => (hu i).2) hunit⟩

/-- The energy estimate for the centered coordinates gives the native
Rayleigh bound. Two H¹ lifts of the same scalar functions agree on the
native domain, so the energy estimate can use its own coordinate lifts. -/
theorem lambda_area_le_of_centered_energy (X : Surface) (Φ : X.carrier → UnitSphere) (d : ℕ)
    (hΦ : ContMDiff 𝓘(ℝ, Plane) (𝓡 2) ∞ Φ)
    (hfinite : ∀ p : UnitSphere, (Φ ⁻¹' {p}).Finite)
    (hEnergy : ∀ (a : AmbientSpace) (ha : ‖a‖ < 1),
      ContMDiff 𝓘(ℝ, Plane) (𝓡 2) ∞ (TauCeti.herschHomeomorph ha ∘ Φ) →
      ∃ v : Fin 3 → SourceH1 X,
        (∀ i, sourceValue X (v i) =ᵐ[sourceVolume X]
          fun x => coordinate i (TauCeti.herschHomeomorph ha (Φ x))) ∧
        (∑ i, sourceDirichlet X (v i) (v i)) ≤ 8 * Real.pi * d) :
    lambda1 X * area X ≤ 8 * Real.pi * d := by
  obtain ⟨a, ha, u, hsmooth, hu, hRayleigh⟩ := exists_balanced_rayleigh X Φ hΦ hfinite
  obtain ⟨v, hv, hbound⟩ := hEnergy a ha hsmooth
  have huv : u = v := by
    funext i
    exact Subtype.ext (Lp.ext ((hu i).trans (hv i).symm))
  rw [huv] at hRayleigh
  exact hRayleigh.trans hbound

#print axioms coordinate_sq_sum
#print axioms exists_balanced_rayleigh
#print axioms lambda_area_le_of_centered_energy

end Bolza.PaperSkeleton.YangYau.HerschRayleigh
