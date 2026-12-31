/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.IntegratedChart.TrialPhysical.Cuff
import Bolza.PaperSkeleton.IntegratedChart.TrialPhysical.Marking

/-! Exact transport of the marked KY trial by the sewn length map.
The reference pants function is supplied with its four-square readout. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.IntegratedChart.TrialPhysical.Pullback

open scoped NNReal
open PaperSkeleton.Theta (Triple)
open KYFiniteReplay.Basic (Trial)
open HyperbolicPolygons.Hexagon (RightAngledHexagon)
open HyperbolicPants.Gluing HyperbolicPants.CuffPath
open ThetaFamily.CuffCircle ThetaFamily.Double
open ThetaFamily.DoubleAtlasBall (pieceInclusion)
open ThetaFamily.Dumbbell.DistortionDouble
open SurfaceTheta.DoubleTrial.Descent (CuffCompatible descend descend_incl)
open LengthMap (HalfLengths Frame bolza)
open Marking (lengthPiece lengthPiece_square lengthPiece_seam lengthPiece_half pointOf_half)
open Cuff (twist compatible_of_half_values)
open SquareValue (atSquare sheetSign constantTrace amplitude value_cuff)

variable {K : RightAngledHexagon} (J : HalfLengths) (e : Piece J.native ≃ᵢ Piece K)
  (hside : ∀ i p, (e p).val ∈ K.side i ↔ p.val ∈ J.native.side i)
  (hlen : ∀ i, K.length (cuffIndex i) = J.a i)

/-- A realization of the reference trial on the marked pants, specified
pointwise on all four closed squares of both hexagons. -/
def Reference (u : Triple) (z : Trial) (f : Pants bolza.native → ℝ) : Prop :=
  ∀ b x, f (pieceInclusion bolza.native b (bolza.pointOf x)) = atSquare u z b x

/-- The trial on the target is the reference function composed with the
inverse of the pants map underlying the sewn length comparison. -/
def target (f : Pants bolza.native → ℝ) : Pants K → ℝ :=
  f ∘ (doubleHomeomorph (lengthPiece J e) (lengthPiece_seam J e hside)).symm

private theorem pantsMap_piece (b : Bool) (p : Piece bolza.native) :
    doubleHomeomorph (lengthPiece J e) (lengthPiece_seam J e hside)
      (pieceInclusion bolza.native b p) = pieceInclusion K b (lengthPiece J e p) := by
  cases b
  · exact doubleHomeomorph_left _ _ _
  · exact doubleHomeomorph_right _ _ _

theorem target_piece (f : Pants bolza.native → ℝ) (b : Bool) (p : Piece bolza.native) :
    target J e hside f (pieceInclusion K b (lengthPiece J e p)) =
      f (pieceInclusion bolza.native b p) := by
  rw [← pantsMap_piece J e hside b p]
  exact congrArg f (Homeomorph.symm_apply_apply _ _)

/-- At the physical target point belonging to the same square parameters,
the value is exactly that of the reference trial column. -/
theorem target_square {u : Triple} {z : Trial} {f : Pants bolza.native → ℝ}
    (hf : Reference u z f) (b : Bool) (x : Frame.Squares) :
    target J e hside f (pieceInclusion K b (e (J.pointOf x))) = atSquare u z b x := by
  rw [← lengthPiece_square J e x, target_piece]
  exact hf b x

private theorem reference_half {u : Triple} {z : Trial} {f : Pants bolza.native → ℝ}
    (hf : Reference u z f) (b : Bool) (i : Fin 3) (r : unitInterval) :
    f (pieceInclusion bolza.native b (half bolza.native i r)) =
      constantTrace z i + amplitude z i *
        Real.cos (Real.pi * (sheetSign b * (r : ℝ) - u i)) := by
  rw [← pointOf_half bolza i r, hf b (.inl (i, r, 0))]
  exact value_cuff u z b i r

theorem reference_compatible {u : Triple} {z : Trial} {f : Pants bolza.native → ℝ}
    (hf : Reference u z f) : CuffCompatible (twist bolza.native u) f :=
  compatible_of_half_values u z f (reference_half hf)

theorem target_compatible
    (hlen : ∀ i, K.length (cuffIndex i) = J.a i)
    {u : Triple} {z : Trial} {f : Pants bolza.native → ℝ}
    (hf : Reference u z f) : CuffCompatible (twist K u) (target J e hside f) := by
  apply compatible_of_half_values u z
  intro b i r
  rw [← lengthPiece_half J e hside hlen i r, target_piece]
  exact reference_half hf b i r

/-- The chosen pants transport has the sewn length map as its quotient.
The pullback identity holds on the entire double, including the cuffs. -/
theorem exists_sewn_trial_transport {u : Triple} {z : Trial} {f : Pants bolza.native → ℝ}
    (hf : Reference u z f) :
    ∃ F : Double bolza.native (twist bolza.native u) ≃ₜ Double K (twist K u),
      (∀ b p, F (incl bolza.native (twist bolza.native u) b p) =
        incl K (twist K u) b
          (doubleHomeomorph (lengthPiece J e) (lengthPiece_seam J e hside) p)) ∧
      (∀ x, descend (target J e hside f) (target_compatible J e hside hlen hf) (F x) =
        descend f (reference_compatible hf) x) := by
  have hscaled : (fun i => period K i / period bolza.native i * twist bolza.native u i) =
      twist K u := by
    funext i
    simp only [twist]
    rw [← mul_assoc, div_mul_cancel₀ _ (period_pos bolza.native i).ne']
  have hMap := LengthMapSewing.exists_sewn_homeomorph (lengthPiece J e)
    (lengthPiece_seam J e hside) (lengthPiece_half J e hside hlen) (twist bolza.native u)
  dsimp only at hMap
  rw [hscaled] at hMap
  obtain ⟨F, hF⟩ := hMap
  refine ⟨F, hF, ?_⟩
  intro x
  obtain ⟨⟨b, p⟩, rfl⟩ := (proj_quotient bolza.native (twist bolza.native u)).surjective x
  change descend (target J e hside f) (target_compatible J e hside hlen hf)
      (F (incl bolza.native (twist bolza.native u) b p)) =
    descend f (reference_compatible hf) (incl bolza.native (twist bolza.native u) b p)
  rw [hF, descend_incl, descend_incl]
  exact congrArg f (Homeomorph.symm_apply_apply _ _)

/-- A Lipschitz realization of the reference trial stays Lipschitz under
the inverse of this length map on the two sewn hexagons. -/
theorem target_lipschitz {f : Pants bolza.native → ℝ} {C : ℝ≥0} (hf : LipschitzWith C f) :
    ∃ D : ℝ≥0, LipschitzWith D (target J e hside f) := by
  obtain ⟨D, hD⟩ := J.nativeMap_lipschitz bolza
  have hE (p q : Piece K) :
      dist ((lengthPiece J e).symm p) ((lengthPiece J e).symm q) ≤ D * dist p q := by
    change dist ((bolza.nativeMap J).symm (e.symm p)) ((bolza.nativeMap J).symm (e.symm q)) ≤ _
    rw [HalfLengths.nativeMap_symm, ← e.symm.dist_eq p q]
    exact hD.dist_le_mul _ _
  have hP : LipschitzWith D
      (doubleHomeomorph (lengthPiece J e) (lengthPiece_seam J e hside)).symm :=
    LipschitzWith.of_dist_le_mul
      (doubleHomeomorph_symm_dist_le (lengthPiece J e) (lengthPiece_seam J e hside) hE)
  exact ⟨C * D, hf.comp hP⟩

end Bolza.PaperSkeleton.IntegratedChart.TrialPhysical.Pullback
