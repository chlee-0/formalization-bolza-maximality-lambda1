/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThetaFamily.DoubleAtlasMarkedHalf
public import Bolza.ThetaFamily.DoubleAtlasCuffMotion
public import Bolza.ThetaFamily.DoubleAtlasSewingChart
import Mathlib.Topology.Homeomorph.Lemmas

@[expose] public section
noncomputable section

namespace Bolza.ThetaFamily.DoubleAtlasFoldMatch

open scoped UpperHalfPlane MatrixGroups
open Set Metric Topology
open HyperbolicPolygons.Hexagon HyperbolicPolygons.Lines HyperbolicPolygons.Coordinates
open HyperbolicPants.Gluing
open ThetaFamily.CuffCircle ThetaFamily.Double
open ThetaFamily.DoubleAtlasCuffMotion ThetaFamily.DoubleAtlasMarkedHalf
open ThetaFamily.DoubleAtlasSewingChart
open ThinPartUniformizingAction (nativeSL2)

variable {H : RightAngledHexagon} {j : Fin 3} {G : ℝ → ℍ} {s r : ℝ}

private theorem abs_fold_sub (t a s : ℝ) : |(t - a) - (t - s)| = |a - s| := by
  rw [show (t-a)-(t-s) = -(a-s) by ring, abs_neg]

/-- The positive fold motion maps the second centered half-disk to the
opposite half of the first disk. -/
def foldHalfHomeomorph (L : GeodesicLine) (z₀ z₁ : ℍ) (r : ℝ) (a : SL(2, ℝ))
    (hc : nativeSL2 a z₁ = z₀)
    (hscore : ∀ z, form (coord (nativeSL2 a z)) L.outward = -form (coord z) L.outward) :
    ↥(ball z₁ r ∩ L.halfPlane) ≃ₜ ↥(ball z₀ r ∩ opposite L) :=
  (nativeSL2 a).toHomeomorph.subtype (fun z => by
    change (dist z z₁ < r ∧ form (coord z) L.outward ≤ 0) ↔
      (dist (nativeSL2 a z) z₀ < r ∧ 0 ≤ form (coord (nativeSL2 a z)) L.outward)
    rw [← hc, (nativeSL2 a).dist_eq z z₁, hscore, neg_nonneg])

theorem foldHalfHomeomorph_apply (L : GeodesicLine) (z₀ z₁ : ℍ) (r : ℝ) (a : SL(2, ℝ))
    (hc : nativeSL2 a z₁ = z₀)
    (hscore : ∀ z, form (coord (nativeSL2 a z)) L.outward = -form (coord z) L.outward)
    (x : ↥(ball z₁ r ∩ L.halfPlane)) :
    (foldHalfHomeomorph L z₀ z₁ r a hc hscore x).val = nativeSL2 a x.val := rfl

private theorem chart_at_lift (D : MarkedHalf H j G s r)
    (p : ball (cuffParam H j s) r) (u : ℝ) (hu : |u-s| < r)
    (hp : p.val = cuffParam H j (u : AddCircle (period H j))) :
    (D.chart p).val = G u := by
  obtain ⟨h, he⟩ := D.trace u hu
  exact (congrArg (fun q => (D.chart q).val) (Subtype.ext hp)).trans he

private theorem fold_cross_forward {t : Fin 3 → ℝ}
    (D₀ : MarkedHalf H j G s r) (D₁ : MarkedHalf H j G (t j - s) r)
    (hG : Isometry G) (hL : range G = (H.line (cuffIndex j)).carrier)
    {a : SL(2, ℝ)} (ha : ∀ u, nativeSL2 a (G u) = G (t j - u))
    (p : ball (cuffParam H j s) r) (q : ball (cuffParam H j ((t j - s : ℝ) : AddCircle (period H j))) r)
    (h : incl H t false p.val = incl H t true q.val) :
    (D₀.chart p).val = nativeSL2 a (D₁.chart q).val := by
  have hm : Cross H t p.val q.val := by
    rcases (incl_eq_iff H t false true _ _).mp h with he | he
    · exact (Bool.false_ne_true he.1).elim
    · exact he.2
  obtain ⟨k, u, hp, hq⟩ := hm
  have hkj : k = j := by
    by_contra hn
    exact D₀.other_cuffs k hn u (hp ▸ p.property)
  subst k
  obtain ⟨v, hv, he⟩ := (marked_half_mem D₀ hG hL u).mp (hp ▸ p.property)
  have hp' : p.val = cuffParam H j (v : AddCircle (period H j)) := hp.trans
    (congrArg (cuffParam H j) he.symm)
  have hq' : q.val = cuffParam H j ((t j - v : ℝ) : AddCircle (period H j)) := by
    rw [hq, paired, ← he, Fold.fold_coe]
  have hv' : |(t j - v) - (t j - s)| < r := by rwa [abs_fold_sub]
  rw [chart_at_lift D₀ p v hv hp', chart_at_lift D₁ q (t j - v) hv' hq', ha]
  congr 1
  ring

private theorem fold_cross_backward {t : Fin 3 → ℝ}
    (D₀ : MarkedHalf H j G s r) (D₁ : MarkedHalf H j G (t j - s) r)
    (hG : Isometry G) (hL : range G = (H.line (cuffIndex j)).carrier)
    {a : SL(2, ℝ)} (ha : ∀ u, nativeSL2 a (G u) = G (t j - u))
    (hscore : ∀ z, form (coord (nativeSL2 a z)) (H.line (cuffIndex j)).outward =
      -form (coord z) (H.line (cuffIndex j)).outward)
    (p : ball (cuffParam H j s) r) (q : ball (cuffParam H j ((t j - s : ℝ) : AddCircle (period H j))) r)
    (h : (D₀.chart p).val = nativeSL2 a (D₁.chart q).val) :
    incl H t false p.val = incl H t true q.val := by
  have hn : form (coord (D₀.chart p).val) (H.line (cuffIndex j)).outward ≤ 0 :=
    (D₀.chart p).property.2
  have hp : 0 ≤ form (coord (D₀.chart p).val) (H.line (cuffIndex j)).outward := by
    rw [h, hscore]
    exact neg_nonneg.mpr (D₁.chart q).property.2
  have hz : (D₀.chart p).val ∈ range G := hL.symm ▸ (le_antisymm hn hp :
    (D₀.chart p).val ∈ (H.line (cuffIndex j)).carrier)
  obtain ⟨v, hv⟩ := hz
  have hv' : |v - s| < r := by
    have hd : dist (D₀.chart p).val (G s) < r := (D₀.chart p).property.1
    rw [← hv, hG.dist_eq, Real.dist_eq] at hd
    exact hd
  have hu' : |(t j - v) - (t j - s)| < r := by rwa [abs_fold_sub]
  obtain ⟨hm₀, he₀⟩ := D₀.trace v hv'
  obtain ⟨hm₁, he₁⟩ := D₁.trace (t j - v) hu'
  have hp' : p.val = cuffParam H j (v : AddCircle (period H j)) :=
    congrArg Subtype.val (D₀.chart.injective (Subtype.ext (hv.symm.trans he₀.symm)))
  have he₁' : nativeSL2 a (D₁.chart ⟨cuffParam H j ((t j - v : ℝ) : AddCircle (period H j)), hm₁⟩).val = G v := by
    rw [he₁, ha]
    congr 1
    ring
  have hq' : q.val = cuffParam H j ((t j - v : ℝ) : AddCircle (period H j)) :=
    congrArg Subtype.val (D₁.chart.injective (Subtype.ext
      ((nativeSL2 a).injective (h.symm.trans (hv.symm.trans he₁'.symm)))))
  rw [hp', hq']
  simpa only [paired, Fold.fold_coe] using glue_eq H t j (v : AddCircle (period H j))

/-- On normalized pants balls the positive cuff half-turn matches exactly
the pairs that G3e identifies in the double. -/
theorem fold_fibre_iff {t : Fin 3 → ℝ}
    (D₀ : MarkedHalf H j G s r) (D₁ : MarkedHalf H j G (t j - s) r)
    (hG : Isometry G) (hL : range G = (H.line (cuffIndex j)).carrier)
    {a : SL(2, ℝ)} (ha : ∀ u, nativeSL2 a (G u) = G (t j - u))
    (hscore : ∀ z, form (coord (nativeSL2 a z)) (H.line (cuffIndex j)).outward =
      -form (coord z) (H.line (cuffIndex j)).outward)
    (p : ball (cuffParam H j s) r) (q : ball (cuffParam H j ((t j - s : ℝ) : AddCircle (period H j))) r) :
    incl H t false p.val = incl H t true q.val ↔
      (D₀.chart p).val = nativeSL2 a (D₁.chart q).val :=
  ⟨fold_cross_forward D₀ D₁ hG hL ha p q, fold_cross_backward D₀ D₁ hG hL ha hscore p q⟩

end Bolza.ThetaFamily.DoubleAtlasFoldMatch
