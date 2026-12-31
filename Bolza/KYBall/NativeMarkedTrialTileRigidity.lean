/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.NativeMarkedTrialSideRigidity
import Bolza.KYBall.NativeMarkedTrialTessellation

/-! Identify the relative reflection for the actual marked tessellation indices. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Bolza.KYBall.NativeMarkedTrialTileRigidity

open Set
open scoped UpperHalfPlane MatrixGroups
open WPNativeBolzaEvaluation (Geometry)
open R2EOctagonBelyiSide.NormalizedMap (Normalization octagonQuotient)
open R2EOctagonBelyiSide.Action (rotation)
open R2AOctagonGenerators.MatrixBase (R)
open R2AOctagonGenerators.MatrixRelations (project)
open R2FMetricTransport.Base (BiholomorphicComparison)
open ThinPartCoordinateChambers (Label motion)
open NativeMarkedClosedChamber (CenterMark MidpointMark)
open NativeMarkedTrialTessellation (TileIndex tile tileIsometry coordinates inverseLabel)
open NativeMarkedTrialSideRigidity (tileMap referenceFace faceReflection
  overlap_relative_eq_reflection_of_upstream)
open SpectralTrace.BolzaTriangleGeometry (nativeProjective nativeProjective_project)
open OctagonTriangleInteriors (reflectedRegion)

def reversing : TileIndex → Bool := Sum.elim (fun _ => true) (fun _ => false)

def projectiveFactor : TileIndex → PSL(2, ℝ) :=
  Sum.elim (fun g => g.val) (fun g => g.val * (project R)⁻¹)

theorem tileIsometry_eq_tileMap (i : TileIndex) :
    tileIsometry i = tileMap (reversing i) (projectiveFactor i) := by
  cases i with
  | inl g => rfl
  | inr g =>
    change nativeProjective g.val * R2EOctagonBelyiSide.Action.rotation⁻¹ = nativeProjective (g.val * (project R)⁻¹)
    rw [map_mul, map_inv, nativeProjective_project]
    rfl

private theorem inverse_coordinates (G : Geometry) {N : Normalization}
    (F : BiholomorphicComparison (octagonQuotient N))
    {i : TileIndex} {l : Label}
    (h : ∀ z, coordinates G F (tileIsometry i z) = motion l (coordinates G F z)) (z : ℍ) :
    coordinates G F ((tileIsometry i).symm z) =
      motion (inverseLabel l) (coordinates G F z) := by
  change coordinates G F ((tileIsometry i).symm z) = (motion l).symm (coordinates G F z)
  have h' := h ((tileIsometry i).symm z)
  rw [(tileIsometry i).apply_symm_apply] at h'
  rw [h', (motion l).symm_apply_apply]

/-- A closed overlap with two distinct points is a shared reference face. -/
theorem shared_face (G : Geometry) {N : Normalization}
    (F : BiholomorphicComparison (octagonQuotient N)) (hc : CenterMark F) (hm : MidpointMark F)
    {i j : TileIndex} {l m : Label} {x y : ℍ} (hne : x ≠ y)
    (hdisj : Disjoint (tileIsometry i '' reflectedRegion) (tileIsometry j '' reflectedRegion))
    (hx : x ∈ tile i ∩ tile j) (hy : y ∈ tile i ∩ tile j)
    (hi : ∀ z, coordinates G F (tileIsometry i z) = motion l (coordinates G F z))
    (hj : ∀ z, coordinates G F (tileIsometry j z) = motion m (coordinates G F z)) :
    reversing i ≠ reversing j ∧ ∃ face, (tileIsometry i).symm x ∈ referenceFace face ∧
      (tileIsometry i).symm y ∈ referenceFace face ∧
      (tileIsometry i)⁻¹ * tileIsometry j = faceReflection face := by
  have hli := inverse_coordinates G F hi
  have hlj := inverse_coordinates G F hj
  unfold tile at hx hy
  rw [tileIsometry_eq_tileMap i, tileIsometry_eq_tileMap j] at hdisj hx hy ⊢
  rw [tileIsometry_eq_tileMap i] at hli
  rw [tileIsometry_eq_tileMap j] at hlj
  exact overlap_relative_eq_reflection_of_upstream G F hc hm hne hdisj hx hy hli hlj

end Bolza.KYBall.NativeMarkedTrialTileRigidity

#print axioms Bolza.KYBall.NativeMarkedTrialTileRigidity.tileIsometry_eq_tileMap
#print axioms Bolza.KYBall.NativeMarkedTrialTileRigidity.shared_face
