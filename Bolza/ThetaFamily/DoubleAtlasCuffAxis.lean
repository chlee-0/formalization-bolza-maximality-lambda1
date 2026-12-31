/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThetaFamily.DoubleAtlasCuffFoot
public import Bolza.ThetaFamily.DoubleAtlasRawHalf
public import Bolza.ThetaFamily.DoubleAtlasCuffDistance
import Mathlib.Topology.Homeomorph.Lemmas

@[expose] public section
noncomputable section

namespace Bolza.ThetaFamily.DoubleAtlasCuffAxis

open scoped UpperHalfPlane
open Set Metric
open HyperbolicPolygons.Hexagon HyperbolicPolygons.Lines
open HyperbolicPants.Gluing HyperbolicPants.CuffPath
open ThetaFamily.CuffCircle ThetaFamily.DoubleAtlasCuffArclength ThetaFamily.DoubleAtlasCuffFoot
open ThetaFamily.DoubleAtlasRawHalf ThetaFamily.DoubleAtlasPieceCoordinates

/-- Data for the complete oriented axis extending the actual first half-cuff. -/
structure CuffAxis (H : RightAngledHexagon) (j : Fin 3) where
  G : ℝ → ℍ
  iso : Isometry G
  carrier : range G = (H.line (cuffIndex j)).carrier
  half : ∀ u : unitInterval, G (H.length (cuffIndex j) * (u : ℝ)) = (HyperbolicPants.CuffPath.half H j u).val

theorem cuffAxis_exists (H : RightAngledHexagon) (j : Fin 3) : Nonempty (CuffAxis H j) := by
  obtain ⟨G, hG, hR, hh⟩ := half_cuff_axis H j
  exact ⟨⟨G, hG, hR, hh⟩⟩

variable {H : RightAngledHexagon} {j : Fin 3}

theorem axis_start (A : CuffAxis H j) : A.G 0 = (start H j).val := by
  have he := A.half 0
  change A.G (H.length (cuffIndex j) * 0) = (half H j 0).val at he
  rw [mul_zero] at he
  exact he.trans (congrArg (fun p : Piece H => p.val) (half H j).source)

theorem axis_finish (A : CuffAxis H j) : A.G (H.length (cuffIndex j)) = (finish H j).val := by
  have he := A.half 1
  change A.G (H.length (cuffIndex j) * 1) = (half H j 1).val at he
  rw [mul_one] at he
  exact he.trans (congrArg (fun p : Piece H => p.val) (half H j).target)

theorem half_parameter (H : RightAngledHexagon) (j : Fin 3) (x : ℝ)
    (h₀ : 0 ≤ x) (h₁ : x ≤ H.length (cuffIndex j)) :
    ∃ u : unitInterval, H.length (cuffIndex j) * (u : ℝ) = x := by
  have hd := H.length_pos (cuffIndex j)
  refine ⟨⟨x / H.length (cuffIndex j), div_nonneg h₀ hd.le, (div_le_one hd).mpr h₁⟩, ?_⟩
  change H.length (cuffIndex j) * (x / H.length (cuffIndex j)) = x
  rw [← mul_div_assoc, mul_div_cancel_left₀ _ hd.ne']

/-- Compose a half-disk chart with an ambient isometry preserving its
supporting half-plane. -/
def half_transport (L : GeodesicLine) (z z' : ℍ) (r : ℝ) (f : ℍ ≃ᵢ ℍ)
    (hc : f z = z') (hplane : ∀ w, w ∈ L.halfPlane ↔ f w ∈ L.halfPlane) :
    ↥(ball z r ∩ L.halfPlane) ≃ᵢ ↥(ball z' r ∩ L.halfPlane) where
  toEquiv := (f.toHomeomorph.subtype
    (p := fun w => w ∈ ball z r ∩ L.halfPlane)
    (q := fun w => w ∈ ball z' r ∩ L.halfPlane)
    (fun w => by
      change dist w z < r ∧ w ∈ L.halfPlane ↔ dist (f w) z' < r ∧ f w ∈ L.halfPlane
      rw [← hc, f.dist_eq w z, hplane w])).toEquiv
  isometry_toFun := Isometry.of_dist_eq fun x y => f.dist_eq x.val y.val

theorem half_transport_apply (L : GeodesicLine) (z z' : ℍ) (r : ℝ) (f : ℍ ≃ᵢ ℍ)
    (hc : f z = z') (hplane : ∀ w, w ∈ L.halfPlane ↔ f w ∈ L.halfPlane)
    (p : ↥(ball z r ∩ L.halfPlane)) :
    (half_transport L z z' r f hc hplane p).val = f p.val := rfl

/-- Assemble a raw half-chart from its geometric center and local trace. -/
theorem raw_of_half (A : CuffAxis H j) (s : ℝ) (p : Pants H) (z : ℍ) (R : ℝ)
    (hp : cuffParam H j s = p) (hz : A.G s = z) (hR : 0 < R)
    (E : ball p R ≃ᵢ ↥(ball z R ∩ (H.line (cuffIndex j)).halfPlane))
    (ht : ∃ η > 0, ∀ a : ℝ, |a-s| < η → ∀ h : cuffParam H j a ∈ ball p R,
      (E ⟨cuffParam H j a, h⟩).val = A.G a) : Nonempty (RawHalf H j A.G s) := by
  subst p
  subst z
  exact ⟨⟨R, hR, E, ht⟩⟩

/-- Assemble a raw half-chart and retain its piece formulas when recentering. -/
theorem raw_of_half_pieces (A : CuffAxis H j) (s : ℝ) (p : Pants H) (z : ℍ) (R : ℝ)
    (hp : cuffParam H j s = p) (hz : A.G s = z) (hR : 0 < R)
    (E : ball p R ≃ᵢ ↥(ball z R ∩ (H.line (cuffIndex j)).halfPlane))
    (ht : ∃ η > 0, ∀ a : ℝ, |a-s| < η → ∀ h : cuffParam H j a ∈ ball p R,
      (E ⟨cuffParam H j a, h⟩).val = A.G a)
    (hpieces : PieceCoordinates H (ball p R) (fun x => (E x).val)) :
    ∃ D : RawHalf H j A.G s, RawPieces D := by
  subst p
  subst z
  exact ⟨⟨R, hR, E, ht⟩, hpieces⟩

end Bolza.ThetaFamily.DoubleAtlasCuffAxis
