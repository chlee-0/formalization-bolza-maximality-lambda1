/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.IntegratedChart.AC0070ThetaDistortionLengthWitness
import Bolza.PaperSkeleton.IntegratedChart.AC0070ThetaDistortionReflectionDerivative
import Mathlib.Tactic.Ring

/-! The target reflection of the developed length comparison is a
reflection of its pant charts and need not preserve a chosen tube. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.IntegratedChart.AC0070ThetaDistortionPlacedReflection

open Complex Set Filter
open HyperbolicPants.Gluing (Piece)
open HyperbolicPolygons.Area (region)
open ThinPartUniformizingAction (nativeSL2)
open ThetaFamily.DoubleAtlasBall (pieceOrientation)
open ThetaFamily.Reflection (conjugation conjugation_coe conjugation_involutive)
open WPNativeQuadraticPullback (upperExpression upperExpression_apply)
open LengthTileDomain (motion tile)
open AC0070ThetaDistortionFrames (mirror)
open AC0070ThetaDistortionLengthWitness (sheetReflection lift_commutes_with_sheetReflection)
open scoped UpperHalfPlane MatrixGroups ComplexConjugate Topology

local notation "DMap" => ℂ →L[ℝ] ℂ

/-- The sheet transition is a real Möbius motion, imaginary-axis
reflection, and a second real Möbius motion. -/
theorem sheetReflection_apply (a : Bool × Bool → SL(2, ℝ)) (j : Bool × Bool) (z : ℍ) :
    sheetReflection a j z =
      nativeSL2 (a (j.1, !j.2)) (conjugation (nativeSL2 ((a j)⁻¹) z)) := by
  have hTwice (c : Bool) (v : ℍ) : pieceOrientation c (pieceOrientation c v) = v := by
    cases c
    · rfl
    · exact conjugation_involutive v
  have hSwitch (c : Bool) (v : ℍ) :
      pieceOrientation (!c) (pieceOrientation c v) = conjugation v := by
    cases c <;> rfl
  have hInv : (motion a j).symm z =
      pieceOrientation j.2 (nativeSL2 ((a j)⁻¹) z) := by
    apply (motion a j).injective
    rw [IsometryEquiv.apply_symm_apply]
    change z = nativeSL2 (a j) (pieceOrientation j.2
      (pieceOrientation j.2 (nativeSL2 ((a j)⁻¹) z)))
    rw [hTwice, map_inv]
    exact ((nativeSL2 (a j)).apply_symm_apply z).symm
  change motion a (j.1, !j.2) ((motion a j).symm z) = _
  rw [hInv]
  change nativeSL2 (a (j.1, !j.2)) (pieceOrientation (!j.2)
    (pieceOrientation j.2 (nativeSL2 ((a j)⁻¹) z))) = _
  rw [hSwitch]

/-- The developed reflection has a reversing conformal differential at
every point of its chart. This applies at the image of the length map. -/
theorem sheetReflection_hasFDerivAt
    (a : Bool × Bool → SL(2, ℝ)) (j : Bool × Bool) (z : ℍ) :
    ∃ (B : DMap) (β : ℂ), β ≠ 0 ∧
      HasFDerivAt (upperExpression (sheetReflection a j)) B (z : ℂ) ∧
      ∀ v, B v = β * mirror v := by
  let g := nativeSL2 ((a j)⁻¹)
  let f := nativeSL2 (a (j.1, !j.2))
  let z' := g z
  let z'' := conjugation z'
  obtain ⟨α, hα, hg⟩ := LengthMap.motion_deriv ((a j)⁻¹) z
  obtain ⟨β, hβ, hf⟩ := LengthMap.motion_deriv (a (j.1, !j.2)) z''
  have hgVal : upperExpression g (z : ℂ) = (z' : ℂ) := upperExpression_apply _ _
  have hMirrorVal : mirror (z' : ℂ) = (z'' : ℂ) := (conjugation_coe z').symm
  have hm : HasFDerivAt mirror mirror (upperExpression g (z : ℂ)) :=
    mirror.hasFDerivAt
  have hIn := hm.comp (z : ℂ) (hg.hasFDerivAt.restrictScalars ℝ)
  have hAt : (mirror ∘ upperExpression g) (z : ℂ) = (z'' : ℂ) := by
    rw [Function.comp_apply, hgVal, hMirrorVal]
  have hf' := hf.hasFDerivAt.restrictScalars ℝ
  rw [← hAt] at hf'
  have hOut := hf'.comp (z : ℂ) hIn
  have hEq : upperExpression (sheetReflection a j) =ᶠ[𝓝 (z : ℂ)]
      upperExpression f ∘ (mirror ∘ upperExpression g) := by
    filter_upwards [UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds z.im_pos] with w hw
    let v : ℍ := ⟨w, hw⟩
    change upperExpression (sheetReflection a j) (v : ℂ) =
      upperExpression f (mirror (upperExpression g (v : ℂ)))
    rw [upperExpression_apply, upperExpression_apply, sheetReflection_apply]
    change (f (conjugation (g v)) : ℂ) = upperExpression f (mirror (g v : ℂ))
    rw [show mirror (g v : ℂ) = (conjugation (g v) : ℂ) from (conjugation_coe (g v)).symm,
      upperExpression_apply]
  refine ⟨_, β * conj α, mul_ne_zero hβ ((map_ne_zero (starRingEnd ℂ)).mpr hα),
    hOut.congr_of_eventuallyEq hEq, ?_⟩
  intro v
  change (-conj (v * α)) * β = (β * conj α) * (-conj v)
  simp only [map_mul]
  ring

/-- A point in the interior of a placed tile has the seam equivariance
as a neighborhood equality for the single length lift. -/
theorem eventually_lift_commutes_with_sheetReflection
    {K J : HyperbolicPolygons.Hexagon.RightAngledHexagon}
    (L : Piece K ≃ₜ Piece J) (U : ℍ ≃ₜ ℍ) (a b : Bool × Bool → SL(2, ℝ))
    (h : ∀ j (x : Piece K), U (motion a j x.val) = motion b j (L x).val)
    (j : Bool × Bool) (z : ℍ) (hz : tile K a j ∈ 𝓝 z) :
    upperExpression U ∘ upperExpression (sheetReflection a j) =ᶠ[𝓝 (z : ℂ)]
      upperExpression (sheetReflection b j) ∘ upperExpression U := by
  obtain ⟨s, hs, hsOpen, hzs⟩ := mem_nhds_iff.mp hz
  have hsImage : IsOpen ((↑) '' s : Set ℂ) := UpperHalfPlane.isOpenEmbedding_coe.isOpenMap _ hsOpen
  filter_upwards [hsImage.mem_nhds (Set.mem_image_of_mem _ hzs)] with w hw
  obtain ⟨q, hq, rfl⟩ := hw
  obtain ⟨x, hx, hEq⟩ := hs hq
  change upperExpression U (upperExpression (sheetReflection a j) (q : ℂ)) =
    upperExpression (sheetReflection b j) (upperExpression U (q : ℂ))
  simp only [upperExpression_apply]
  exact congrArg (fun v : ℍ => (v : ℂ)) (by
    rw [← hEq]
    exact lift_commutes_with_sheetReflection L U a b h j ⟨x, hx⟩)

end Bolza.PaperSkeleton.IntegratedChart.AC0070ThetaDistortionPlacedReflection
