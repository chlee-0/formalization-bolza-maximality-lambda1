/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThetaFamily.DoubleAtlasGeometry
public import Bolza.ThetaFamily.Reflection

@[expose] public section
noncomputable section

namespace Bolza.ThetaFamily.DoubleAtlasBall

open scoped UpperHalfPlane
open Set Metric
open HyperbolicPolygons.Hexagon HyperbolicPants.Gluing
open ThetaFamily.Reflection

/-- Package an isometry onto its actual image, with the induced model metric. -/
def isometryOfRange {X Y : Type*} [MetricSpace X] [MetricSpace Y] {V : Set X} {U : Set Y}
    (f : V → Y) (hf : Isometry f) (hr : range f = U) : V ≃ᵢ U where
  toEquiv := Equiv.ofBijective (fun z => ⟨f z, by rw [← hr]; exact mem_range_self z⟩)
    ⟨fun _ _ h => hf.injective (congrArg Subtype.val h), fun ⟨y, hy⟩ => by
      have hy' : y ∈ range f := by simpa only [hr] using hy
      obtain ⟨x, hx⟩ := hy'
      exact ⟨x, Subtype.ext hx⟩⟩
  isometry_toFun := Isometry.of_dist_eq fun x y => hf.dist_eq x y

/-- Package the distance computation and image of an unfolded ball. -/
def ballIsometry {X Y : Type*} [MetricSpace X] [MetricSpace Y] {p : X} {q : Y}
    {r : ℝ} (f : ball p r → Y) (hf : Isometry f) (hr : range f = ball q r) :
    ball p r ≃ᵢ ball q r :=
  isometryOfRange f hf hr

theorem ballIsometry_apply {X Y : Type*} [MetricSpace X] [MetricSpace Y] {p : X} {q : Y}
    {r : ℝ} (f : ball p r → Y) (hf : Isometry f) (hr : range f = ball q r) (z : ball p r) :
    (ballIsometry f hf hr z).val = f z := rfl

def pieceInclusion (H : RightAngledHexagon) : Bool → Piece H → Pants H
  | false => left H
  | true => right H

theorem pieceInclusion_isometry (H : RightAngledHexagon) (b : Bool) :
    Isometry (pieceInclusion H b) := by
  cases b
  · exact left_isometry H
  · exact right_isometry H

theorem pieceInclusion_dist (H : RightAngledHexagon) (b : Bool) (p q : Piece H) :
    dist (pieceInclusion H b p) (pieceInclusion H b q) = dist p.val q.val :=
  (pieceInclusion_isometry H b).dist_eq p q

/-- For the two hexagons in each pants, the first has the plane orientation
and the second has the opposite orientation in its original coordinates. -/
def pieceOrientation : Bool → (ℍ ≃ᵢ ℍ)
  | false => 1
  | true => conjugation

end Bolza.ThetaFamily.DoubleAtlasBall
