/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThetaFamily.DoubleAtlasBall
public import Bolza.ThetaFamily.ReflectionProducts

@[expose] public section
noncomputable section

namespace Bolza.ThetaFamily.DoubleAtlasPieceCoordinates

open scoped UpperHalfPlane MatrixGroups
open HyperbolicPolygons.Hexagon HyperbolicPolygons.Lines HyperbolicPants.Gluing
open ThetaFamily.DoubleAtlasBall ThetaFamily.Reflection
open ThinPartUniformizingAction (nativeSL2)

/-- Coordinate formulas on the two hexagons in one pants. The first sheet
uses its plane orientation and the second sheet uses its opposite. -/
def PieceCoordinates (H : RightAngledHexagon) (V : Set (Pants H)) (f : V → ℍ) : Prop :=
  ∀ b : Bool, ∃ a : SL(2, ℝ), ∀ (q : Piece H) (hq : pieceInclusion H b q ∈ V),
    f ⟨pieceInclusion H b q, hq⟩ = nativeSL2 a (pieceOrientation b q.val)

theorem postcompose_pieceCoordinates {H : RightAngledHexagon} {V : Set (Pants H)} {f : V → ℍ}
    (hf : PieceCoordinates H V f) (a : SL(2, ℝ)) :
    PieceCoordinates H V (fun x => nativeSL2 a (f x)) := by
  intro b
  obtain ⟨c, hc⟩ := hf b
  refine ⟨a*c, fun q hq => ?_⟩
  change nativeSL2 a (f ⟨pieceInclusion H b q, hq⟩) =
    nativeSL2 (a * c) (pieceOrientation b q.val)
  rw [hc q hq, nativeSL2.map_mul, IsometryEquiv.mul_apply]

theorem single_pieceCoordinates {H : RightAngledHexagon} {V : Set (Pants H)} {f : V → ℍ}
    (b : Bool) (a : SL(2, ℝ))
    (h : ∀ (q : Piece H) (hq : pieceInclusion H b q ∈ V),
      f ⟨pieceInclusion H b q, hq⟩ = nativeSL2 a (pieceOrientation b q.val))
    (hnot : ∀ q : Piece H, pieceInclusion H (!b) q ∉ V) :
    PieceCoordinates H V f := by
  intro c
  by_cases hc : c = b
  · subst c
    exact ⟨a, h⟩
  · have he : c = !b := by cases b <;> cases c <;> simp_all
    subst c
    exact ⟨1, fun q hq => (hnot q hq).elim⟩

theorem reflected_pieceCoordinates {H : RightAngledHexagon} {V : Set (Pants H)} {f : V → ℍ}
    (L : GeodesicLine)
    (h₀ : ∀ (q : Piece H) (hq : left H q ∈ V), f ⟨left H q, hq⟩ = q.val)
    (h₁ : ∀ (q : Piece H) (hq : right H q ∈ V), f ⟨right H q, hq⟩ = reflect L q.val) :
    PieceCoordinates H V f := by
  intro b
  cases b
  · refine ⟨1, fun q hq => ?_⟩
    rw [nativeSL2.map_one]
    exact h₀ q hq
  · exact ⟨reflectionMatrix L, h₁⟩

end Bolza.ThetaFamily.DoubleAtlasPieceCoordinates
