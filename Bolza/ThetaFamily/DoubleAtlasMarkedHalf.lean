/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThetaFamily.CuffCircle
public import Bolza.ThetaFamily.Double

@[expose] public section
noncomputable section

namespace Bolza.ThetaFamily.DoubleAtlasMarkedHalf

open scoped UpperHalfPlane
open Set Metric
open HyperbolicPolygons.Hexagon HyperbolicPolygons.Lines
open HyperbolicPants.Gluing
open ThetaFamily.CuffCircle ThetaFamily.Double

/-- The actual arclength arc lifted to the interval about a real representative. -/
def nearArc (ℓ s r : ℝ) (x : AddCircle ℓ) : Prop :=
  ∃ a : ℝ, |a - s| < r ∧ (a : AddCircle ℓ) = x

theorem nearArc_fold (ℓ t s r : ℝ) (x : AddCircle ℓ) :
    nearArc ℓ (t - s) r (Fold.fold ℓ t x) ↔ nearArc ℓ s r x := by
  have hshift (u v : ℝ) : |(t - u) - (t - v)| = |u - v| := by
    rw [show (t-u)-(t-v) = -(u-v) by ring, abs_neg]
  constructor
  · rintro ⟨a, ha, he⟩
    refine ⟨t - a, ?_, ?_⟩
    · rw [show s = t - (t - s) by ring, hshift]
      exact ha
    · rw [← Fold.fold_coe, he, fold_sq]
  · rintro ⟨a, ha, he⟩
    refine ⟨t - a, ?_, ?_⟩
    · rwa [hshift]
    · rw [← Fold.fold_coe, he]

/-- A local pants isometry with its actual arclength trace on the diameter.
The exclusion of other cuffs controls which double fibres meet the ball. -/
structure MarkedHalf (H : RightAngledHexagon) (j : Fin 3) (G : ℝ → ℍ) (s r : ℝ) where
  chart : ball (cuffParam H j (s : AddCircle (period H j))) r ≃ᵢ
    ↥(ball (G s) r ∩ (H.line (cuffIndex j)).halfPlane)
  trace : ∀ a : ℝ, |a - s| < r →
    ∃ ha : cuffParam H j (a : AddCircle (period H j)) ∈ ball (cuffParam H j s) r,
      (chart ⟨cuffParam H j a, ha⟩).val = G a
  cuff_image : ∀ u : AddCircle (period H j), ∀ hu : cuffParam H j u ∈ ball (cuffParam H j s) r,
    (chart ⟨cuffParam H j u, hu⟩).val ∈ (H.line (cuffIndex j)).carrier
  other_cuffs : ∀ k : Fin 3, k ≠ j → ∀ u : AddCircle (period H k),
    cuffParam H k u ∉ ball (cuffParam H j s) r

variable {H : RightAngledHexagon} {j : Fin 3} {G : ℝ → ℍ} {s r : ℝ}

theorem marked_half_coordinate (D : MarkedHalf H j G s r) (a : ℝ) (ha : |a - s| < r)
    (h : cuffParam H j (a : AddCircle (period H j)) ∈ ball (cuffParam H j s) r) :
    (D.chart ⟨cuffParam H j a, h⟩).val = G a :=
  (D.trace a ha).choose_spec

theorem marked_half_mem (D : MarkedHalf H j G s r)
    (hG : Isometry G) (hL : range G = (H.line (cuffIndex j)).carrier)
    (u : AddCircle (period H j)) :
    cuffParam H j u ∈ ball (cuffParam H j s) r ↔ nearArc (period H j) s r u := by
  constructor
  · intro h
    let z := D.chart ⟨cuffParam H j u, h⟩
    have hz : z.val ∈ range G := hL.symm ▸ D.cuff_image u h
    obtain ⟨a, ha⟩ := hz
    have har : |a - s| < r := by
      have hz' : dist z.val (G s) < r := z.property.1
      rw [← ha, hG.dist_eq, Real.dist_eq] at hz'
      exact hz'
    obtain ⟨hmem, hcoord⟩ := D.trace a har
    have he : cuffParam H j (a : AddCircle (period H j)) = cuffParam H j u :=
      congrArg Subtype.val (D.chart.injective (Subtype.ext (hcoord.trans ha)))
    exact ⟨a, har, cuffParam_injective H j he⟩
  · rintro ⟨a, ha, rfl⟩
    exact (D.trace a ha).choose

theorem marked_halves_pair {t : Fin 3 → ℝ} (D₀ : MarkedHalf H j G s r)
    (D₁ : MarkedHalf H j G (t j - s) r)
    (hG : Isometry G) (hL : range G = (H.line (cuffIndex j)).carrier)
    (k : Fin 3) (u : AddCircle (period H k)) :
    cuffParam H k u ∈ ball (cuffParam H j s) r ↔
      paired H t k u ∈ ball (cuffParam H j ((t j - s : ℝ) : AddCircle (period H j))) r := by
  by_cases hkj : k = j
  · subst k
    change _ ↔ cuffParam H j (Fold.fold (period H j) (t j) u) ∈ _
    rw [marked_half_mem D₀ hG hL, marked_half_mem D₁ hG hL, nearArc_fold]
  · exact ⟨fun hu => (D₀.other_cuffs k hkj u hu).elim,
      fun hu => (D₁.other_cuffs k hkj (Fold.fold (period H k) (t k) u) hu).elim⟩

end Bolza.ThetaFamily.DoubleAtlasMarkedHalf
