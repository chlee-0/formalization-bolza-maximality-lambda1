/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.IntegratedChart.LengthFiniteEnergy

/-! Marked half-cuffs and equal parameters for the KY length map.
The placement of the target hexagon carries its
side labels. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.IntegratedChart.TrialPhysical.Marking

open Set
open HyperbolicPolygons.Hexagon (RightAngledHexagon)
open HyperbolicPants.Gluing HyperbolicPants.CuffPath
open LengthMap (HalfLengths Frame cuffCode bolza)

/-- On the native square bottom the parameter is the half-cuff fraction
from the actual initial seam foot. -/
theorem pointOf_half (H : HalfLengths) (i : Fin 3) (r : unitInterval) :
    H.pointOf (.inl (i, r, 0)) = half H.native i r := by
  have hp : (H.pointOf (.inl (i, r, 0))).val ∈ H.native.side (cuffIndex i) :=
    (H.pointOf_side i _).1.mpr (by simp [Frame.code, cuffCode])
  obtain ⟨s, hs⟩ := ThetaFamily.DoubleCuffCoverage.half_surj_side H.native i _ hp
  have h := half_dist H.native i s 0
  rw [hs, (half H.native i).source] at h
  change dist (H.pointOf (.inl (i, r, 0))).val (start H.native i).val =
    H.native.length (cuffIndex i) * |(s : ℝ) - 0| at h
  rw [H.pointOf_cuff, show (start H.native i).val = H.cuffPoint i 0 from
    (H.native_vertex i).1, H.dist_cuffPoint, H.native_length] at h
  have hr : (r : ℝ) = s := mul_left_cancel₀ (H.pos i).ne' (by
    simpa only [sub_zero, abs_of_nonneg r.property.1, abs_of_nonneg s.property.1] using h)
  exact hs.symm.trans (congrArg (half H.native i) (Subtype.ext hr.symm))

variable {K : RightAngledHexagon} (J : HalfLengths) (e : Piece J.native ≃ᵢ Piece K)

/-- The same `nativeMap` as the four-piece length comparison, followed
by the marked target placement. -/
def lengthPiece : Piece bolza.native ≃ₜ Piece K :=
  (bolza.nativeMap J).trans e.toHomeomorph

theorem lengthPiece_square (x : Frame.Squares) :
    lengthPiece J e (bolza.pointOf x) = e (J.pointOf x) := by
  change e (bolza.nativeMap J (bolza.pointOf x)) = _
  rw [HalfLengths.nativeMap_apply]

private theorem lengthPiece_side
    (hside : ∀ i p, (e p).val ∈ K.side i ↔ p.val ∈ J.native.side i)
    (i : Fin 6) (p : Piece bolza.native) :
    (lengthPiece J e p).val ∈ K.side i ↔ p.val ∈ bolza.native.side i :=
  (hside i (bolza.nativeMap J p)).trans (bolza.nativeMap_side J i p)

theorem lengthPiece_seam
    (hside : ∀ i p, (e p).val ∈ K.side i ↔ p.val ∈ J.native.side i)
    (p : Piece bolza.native) :
    lengthPiece J e p ∈ seamSet K ↔ p ∈ seamSet bolza.native := by
  simp only [seamSet, seams, mem_preimage, mem_iUnion]
  exact exists_congr fun i => lengthPiece_side J e hside (seamIndex i) p

theorem lengthPiece_half
    (hside : ∀ i p, (e p).val ∈ K.side i ↔ p.val ∈ J.native.side i)
    (hlen : ∀ i, K.length (cuffIndex i) = J.a i)
    (i : Fin 3) (r : unitInterval) :
    lengthPiece J e (half bolza.native i r) = half K i r := by
  refine LengthMapSewing.half_apply (lengthPiece J e) (lengthPiece_side J e hside) ?_ i r
  intro j p q hp hq
  change dist (e (bolza.nativeMap J p)) (e (bolza.nativeMap J q)) =
    K.length (cuffIndex j) / bolza.native.length (cuffIndex j) * dist p q
  rw [e.dist_eq, hlen, bolza.native_length]
  exact bolza.nativeMap_dist J j hp hq

end Bolza.PaperSkeleton.IntegratedChart.TrialPhysical.Marking
