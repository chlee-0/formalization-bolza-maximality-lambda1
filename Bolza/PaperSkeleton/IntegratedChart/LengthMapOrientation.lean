/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.HyperbolicPants.Gluing
public import Bolza.ThetaFamily.Dumbbell.NativeFrames
import all Bolza.HyperbolicPants.HexagonTransport
import Bolza.ThinPartSideOrientation

/-! Orientation of the ambient isometry used to compare labelled hexagons. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.IntegratedChart.LengthMapOrientation

open scoped MatrixGroups UpperHalfPlane
open HyperbolicPolygons.Hexagon HyperbolicPolygons.Uniqueness
open HyperbolicPolygons.FanCoverage (orientation orientation_pos_zero)
open HyperbolicPolygons.Area (region)
open HyperbolicPants.Gluing (cuffIndex)
open HyperbolicPants.HexagonTransport (mem_region_iff mem_side_transport_iff)
open ThinPartSideOrientation (matrixWeight_pos native_determinant)
open ThinPartTriangleSquare (determinant)
open ThinPartUniformizingAction (nativeSL2)
open ThetaFamily.Dumbbell.NativeFrames (determinant_conjugation)
open ThetaFamily.Reflection (conjugation)

/-- The actual ambient map matching the labels is positive exactly when
the two labelled triples of vertices have the same orientation. -/
theorem native_iff_same_orientation {H K : RightAngledHexagon} (f : ℍ ≃ᵢ ℍ)
    (hVertex : ∀ i, f (H.vertex i) = K.vertex i) :
    (∃ a : SL(2, ℝ), f = nativeSL2 a) ↔ 0 < orientation H * orientation K := by
  have hK : orientation K =
      determinant (f (H.vertex 0)) (f (H.vertex 1)) (f (H.vertex 2)) := by
    simp only [hVertex, orientation]
  have hH : 0 < orientation H * orientation H := orientation_pos_zero H
  have hNative (a : SL(2, ℝ)) (ha : ∀ z, f z = nativeSL2 a z) :
      0 < orientation H * orientation K := by
    rw [hK]
    simp only [ha]
    rw [native_determinant, ← mul_div_assoc]
    exact div_pos hH (mul_pos (mul_pos (matrixWeight_pos a _) (matrixWeight_pos a _))
      (matrixWeight_pos a _))
  constructor
  · rintro ⟨a, ha⟩
    exact hNative a (fun z => congrArg (fun g : ℍ ≃ᵢ ℍ => g z) ha)
  · intro h
    obtain ⟨a, ha | ha⟩ := ThinPartNativeClassification.classification f
    · exact ⟨a, IsometryEquiv.ext ha⟩
    · rw [hK] at h
      simp only [ha] at h
      change 0 < orientation H * determinant
        (nativeSL2 a (conjugation (H.vertex 0)))
        (nativeSL2 a (conjugation (H.vertex 1)))
        (nativeSL2 a (conjugation (H.vertex 2))) at h
      rw [native_determinant, determinant_conjugation, ← mul_div_assoc, mul_neg] at h
      exact ((not_lt_of_ge (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hH.le)
        (mul_nonneg (mul_nonneg (matrixWeight_pos a _).le (matrixWeight_pos a _).le)
          (matrixWeight_pos a _).le))) h).elim

/-- Transport equal labelled half-cuffs in actual upper-half-plane coordinates.
The same determinant-one motion keeps the vertices, region, and all six sides. -/
theorem exists_native_transport (H K : RightAngledHexagon)
    (hLength : ∀ i, H.length (cuffIndex i) = K.length (cuffIndex i))
    (hOrientation : 0 < orientation H * orientation K) :
    ∃ a : SL(2, ℝ),
      (∀ i, nativeSL2 a (H.vertex i) = K.vertex i) ∧
      (∀ z, nativeSL2 a z ∈ region K ↔ z ∈ region H) ∧
      ∀ i z, nativeSL2 a z ∈ K.side i ↔ z ∈ H.side i := by
  obtain ⟨f, hVertex⟩ := hexagon_unique H K (hLength 0) (hLength 1) (hLength 2)
  obtain ⟨a, rfl⟩ := (native_iff_same_orientation f hVertex).mpr hOrientation
  exact ⟨a, hVertex, mem_region_iff H K _ hVertex, mem_side_transport_iff H K _ hVertex⟩

end Bolza.PaperSkeleton.IntegratedChart.LengthMapOrientation

#print axioms Bolza.PaperSkeleton.IntegratedChart.LengthMapOrientation.native_iff_same_orientation
#print axioms Bolza.PaperSkeleton.IntegratedChart.LengthMapOrientation.exists_native_transport
