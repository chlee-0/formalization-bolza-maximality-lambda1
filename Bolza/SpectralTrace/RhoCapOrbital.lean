/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.SpectralTrace.RhoCapClasses
import Bolza.SpectralTrace.SigmaEllipticUnfoldIdentity
import Bolza.SpectralTrace.SigmaEllipticUnfoldMass
import Bolza.SpectralTrace.SigmaEllipticUnfoldTags

/-! The finite-degree unitary cap in identity and elliptic orbital form. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.SpectralTrace.RhoCapOrbital

open MeasureTheory
open scoped UpperHalfPlane BigOperators
open BolzaTriangleGeometry (orientedFundamentalPolygon)
open BolzaTriangleGeometryNormalizer (orientedGroup)
open SigmaCapClasses (classMass)
open RhoCapClasses (cap_classes_finite)
open SigmaCapClassesElliptic (coneOrder coneRotation)
open SigmaCapClassesProfile (halfProfile k₂)
open SigmaEllipticUnfoldIdentity (identity_mass)
open SigmaEllipticUnfoldMass (classMass_rotation)
open SigmaEllipticUnfoldTags (ellipticTags_sum)
open ThinPartAmbientCharts (action)
open TwistedKernel (kernel)

local notation "F" => orientedFundamentalPolygon

/-- The finite-degree cap with each class mass unfolded to the plane. -/
theorem cap_orbital_finite {ι : Type*} [Fintype ι] [DecidableEq ι]
    (χ : orientedGroup →* Matrix.unitaryGroup ι ℂ) :
    letI := action orientedGroup
    (hshort : ∀ γ : orientedGroup, ∀ z : ℍ, dist z (γ • z) ≤ 6 / 5 → ∃ w : ℍ, γ • w = w) →
    (((∫ z in F, ∫ w in F, ∑ i, ∑ j, ‖kernel χ halfProfile z w i j‖ ^ 2) : ℝ) : ℂ) =
      (Fintype.card ι : ℂ) * k₂ 0 * ((Real.pi / 12 : ℝ) : ℂ) +
        ∑ i : Fin 3, ∑ n ∈ Finset.Ico 1 (coneOrder i),
          Matrix.trace (χ (coneRotation i ^ n)).val / (coneOrder i : ℂ) *
            ∫ z : ℍ, k₂ (dist z ((coneRotation i ^ n) • z)) := by
  letI := action orientedGroup
  intro hshort
  rw [cap_classes_finite χ hshort, identity_mass, ellipticTags_sum]
  congr 1
  · ac_rfl
  · apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro n hn
    obtain ⟨hn, hn'⟩ := Finset.mem_Ico.mp hn
    rw [classMass_rotation i n hn hn']
    change _ * Matrix.trace (χ (coneRotation i ^ n)).val = _
    rw [div_eq_mul_inv]
    ac_rfl

/-- The degree-three cap with each class mass unfolded to the plane. -/
theorem cap_orbital (χ : orientedGroup →* Matrix.unitaryGroup (Fin 3) ℂ) :
    letI := action orientedGroup
    (hshort : ∀ γ : orientedGroup, ∀ z : ℍ, dist z (γ • z) ≤ 6 / 5 → ∃ w : ℍ, γ • w = w) →
    (((∫ z in F, ∫ w in F, ∑ i, ∑ j, ‖kernel χ halfProfile z w i j‖ ^ 2) : ℝ) : ℂ) =
      3 * k₂ 0 * ((Real.pi / 12 : ℝ) : ℂ) +
        ∑ i : Fin 3, ∑ n ∈ Finset.Ico 1 (coneOrder i),
          Matrix.trace (χ (coneRotation i ^ n)).val / (coneOrder i : ℂ) *
            ∫ z : ℍ, k₂ (dist z ((coneRotation i ^ n) • z)) := by
  letI := action orientedGroup
  intro hshort
  simpa only [Fintype.card_fin, Nat.cast_ofNat] using cap_orbital_finite χ hshort

set_option pp.fullNames true in
#print axioms cap_orbital_finite

end Bolza.SpectralTrace.RhoCapOrbital
