/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.KYGlobal.MarkedWitness
import Bolza.PaperSkeleton.IsometricSpectrum
import Bolza.PaperSkeleton.GenusExhaustion
import Bolza.PaperSkeleton.YangYau.Rayleigh
import Bolza.SpectralTrace.FirstEnclosureJoin

noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.KYGlobal.AllGenera

open Model Reference MeasureTheory LipschitzNativeH1.Admission
open scoped BigOperators
open MarkedWitness (witness)

/-- The supplied higher-genus bound and the genus-two comparison give
maximality and isometric rigidity on all supplied surfaces. -/
theorem maximality_of_higher_genus_bound
    (hTheta : ∀ Y : GenusTwo, lambda1 Y.val ≤ lambda1 (surface witness) ∧
      (lambda1 Y.val = lambda1 (surface witness) ↔ Isometric Y.val (surface witness)))
    (hHigher : ∀ (X : Surface) (g : ℕ), HasGenus X g → 3 ≤ g → lambda1 X ≤ 3) :
    ∀ X : Surface, lambda1 X ≤ lambda1 (surface witness) ∧
      (lambda1 X = lambda1 (surface witness) ↔ Isometric X (surface witness)) := by
  intro X
  obtain ⟨g, hg⟩ := GenusExhaustion.genusExhaustion X
  by_cases htwo : g = 2
  · subst g
    exact hTheta ⟨X, hg⟩
  · have hthree : 3 ≤ g := by
      have := GenusArea.genus_ge_two X g hg
      omega
    have hB : (3 : ℝ) < lambda1 (surface witness) := by
      rw [lambda_eq]
      exact lt_of_lt_of_le
        (by norm_num [BolzaSpectralInput.lower] : (3 : ℝ) < BolzaSpectralInput.lower)
        (SpectralTrace.FirstEnclosureJoin.first_enclosure witness.geometry witness.cover).1
    have hlt := (hHigher X g hg hthree).trans_lt hB
    exact ⟨hlt.le, ⟨fun h => (hlt.ne h).elim, fun h =>
      PaperSkeleton.IsometricSpectrum.isometricSpectrum X (surface witness) h⟩⟩

/-- A Rayleigh bound with a pencil degree at most the genus supplies
the comparison cutoff in genera at least three. -/
theorem higher_genus_bound_of_degree_le_genus (X : Surface) (g d : ℕ)
    (hg : HasGenus X g) (hthree : 3 ≤ g) (hdegree : d ≤ g)
    (hRayleigh : lambda1 X * area X ≤ 8 * Real.pi * d) :
    lambda1 X ≤ 3 := by
  have hdegree' : (d : ℝ) ≤ g := by exact_mod_cast hdegree
  have hbound := hRayleigh.trans
    (mul_le_mul_of_nonneg_left hdegree' (by positivity : 0 ≤ (8 : ℝ) * Real.pi))
  rw [GenusArea.area_of_genus X g hg] at hbound
  have hgenus : (3 : ℝ) ≤ g := by exact_mod_cast hthree
  have hpositive : (0 : ℝ) < (g : ℝ) - 1 := by linarith
  have hπ : 0 < 4 * Real.pi := by positivity
  have hscaled : lambda1 X * ((g : ℝ) - 1) ≤ 2 * g := by
    apply le_of_mul_le_mul_left _ hπ
    convert hbound using 1 <;> ring
  exact le_of_mul_le_mul_right (hscaled.trans (by linarith)) hpositive

/-- Three native sphere-coordinate trials with energy at most `8πd`
and degree at most the genus suffice for the all-genus comparison. -/
theorem maximality_of_degree_bounded_trials
    (hTheta : ∀ Y : GenusTwo, lambda1 Y.val ≤ lambda1 (surface witness) ∧
      (lambda1 Y.val = lambda1 (surface witness) ↔ Isometric Y.val (surface witness)))
    (hTrials : ∀ (X : Surface) (g : ℕ), HasGenus X g → 3 ≤ g →
      ∃ (d : ℕ) (u : Fin 3 → SourceH1 X), d ≤ g ∧
        (∀ i, (∫ p, sourceValue X (u i) p ∂sourceVolume X) = 0) ∧
        (∀ᵐ p ∂sourceVolume X, ∑ i, (sourceValue X (u i) p) ^ 2 = 1) ∧
        (∑ i, sourceDirichlet X (u i) (u i)) ≤ 8 * Real.pi * d) :
    ∀ X : Surface, lambda1 X ≤ lambda1 (surface witness) ∧
      (lambda1 X = lambda1 (surface witness) ↔ Isometric X (surface witness)) := by
  apply maximality_of_higher_genus_bound hTheta
  intro X g hg hthree
  obtain ⟨d, u, hdegree, hmean, hunit, henergy⟩ := hTrials X g hg hthree
  exact higher_genus_bound_of_degree_le_genus X g d hg hthree hdegree
    ((YangYau.Rayleigh.lambda_area_le_of_trials X u hmean hunit).trans henergy)

/-- All-genus assembly for a genus-two comparison and the sharp Yang–Yau
inequality on the supplied surfaces. -/
theorem maximality_of_yangYau
    (hTheta : ∀ Y : GenusTwo, lambda1 Y.val ≤ lambda1 (surface witness) ∧
      (lambda1 Y.val = lambda1 (surface witness) ↔ Isometric Y.val (surface witness)))
    (hYY : PaperSkeleton.AllGenera.YangYau) :
    ∀ X : Surface, lambda1 X ≤ lambda1 (surface witness) ∧
      (lambda1 X = lambda1 (surface witness) ↔ Isometric X (surface witness)) :=
  maximality_of_higher_genus_bound hTheta (PaperSkeleton.AllGenera.yang_yau_le_three hYY)

#print axioms maximality_of_higher_genus_bound
#print axioms higher_genus_bound_of_degree_le_genus
#print axioms maximality_of_degree_bounded_trials
#print axioms maximality_of_yangYau

end Bolza.PaperSkeleton.KYGlobal.AllGenera
