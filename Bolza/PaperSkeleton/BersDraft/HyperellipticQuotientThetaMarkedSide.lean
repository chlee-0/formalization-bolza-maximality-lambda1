/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientThetaSideArclength
import Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientThetaSideCongruence
import Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientThetaSideLabels
import Bolza.PaperSkeleton.BersDraft.Restore
import Bolza.PaperSkeleton.MetricPants.ActualSideGluingOpen
import Bolza.PaperSkeleton.MetricPants.ActualSideClosureForget
import Bolza.PaperSkeleton.MetricPants.ActualSideClosureRange
import Bolza.HyperbolicPants.Topology
import Bolza.ThetaFamily.Dumbbell.RealizeCutInputs
import Bolza.ThetaFamily.Dumbbell.RealizeNativeCuff
import Bolza.ThetaFamily.OrbitSurface.ConcreteAtlas
import Mathlib.Tactic.Ring

noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientThetaMarkedSide

open scoped UpperHalfPlane
open Set Topology Model Theta Incidence Restore
open HyperbolicPants.Gluing HyperbolicPants.CuffPath
open MetricPants.ActualCollars MetricPants.ActualCutInputs
open MetricPants.ActualSideClosureForget MetricPants.ActualSideClosureRange
open MetricPants.ActualSideGluingMotion (pieceMotion)
open MetricPants.CutSideHomeomorph (forgetCut forgetCut_continuous)
open MetricPants.LiftedSides (piece)
open MetricPants.SeamComplementCover (BaseCut)
open ThetaFamily.CuffCircle
open ThetaFamily.DoubleAtlasBall (pieceInclusion)
open ThetaFamily.Dumbbell.RealizeCutInputs ThetaFamily.Dumbbell.RealizeCutPants
open ThetaFamily.Dumbbell.RealizeCuffOrientation (firstSheet)
open ThetaFamily.Dumbbell.RealizeMarkedCuts (angularSign)
open ThetaFamily.Dumbbell.RealizeNativeCuff (axisValue forget_boundaryAt_eq_axisValue)
open ThetaFamily.OrbitSurface.ConcreteAtlas (thetaHexagon)
open ThetaFamily.Symmetry.PantsCongruence (sheet)
open HyperellipticQuotientThetaSideArclength HyperellipticQuotientThetaSideCongruence
open HyperellipticQuotientThetaSideLabels

variable {X : GenusTwo} {l : Lengths} {D : PantsDecomposition X l}

/-- Each model piece keeps its three labelled cuff coordinates and its two
developing motions when embedded in the actual surface. -/
structure MarkedSide (A : Collars D) (b : Bool) where
  map : Pants (thetaHexagon l) → X.val.carrier
  embedding : IsEmbedding map
  image : range map = closure (D.side b)
  offset : Fin 3 → ℝ
  bank : Fin 3 → Bool
  bank_tag : ∀ i, tag A (i, bank i) = b
  cuff_coord : ∀ (i : Fin 3) (u : ℝ),
    map (cuffParam (thetaHexagon l) i (u : AddCircle (period (thetaHexagon l) i))) =
      axisValue A i (offset i + angularSign (bank i) * (u / l.val i))
  motion : Bool → (ℍ ≃ᵢ ℍ)
  map_piece : ∀ c p, map (pieceInclusion (thetaHexagon l) c p) = X.val.projection (motion c p.val)

/-- All three original cuffs lie in the frontier of each side. -/
theorem theta_side_frontier (A : Collars D) (hm : ∀ i, Mixed A i) (b : Bool) :
    frontier (D.side b) = ⋃ i, range (D.curves i).path := by
  rw [← restored_eq_side A hm b, restored_frontier]
  ext x
  constructor
  · rintro ⟨i, _, hx⟩
    exact mem_iUnion.mpr ⟨i, hx⟩
  · intro hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    exact ⟨i, hm i, hi⟩

private theorem forget_cut_piece {b : Bool} {I : CutInputs D b} (P : CutPants I)
    (c : Bool) (p : Piece P.G₀.hexagon) :
    forgetCut X.val (piece X.val (D.side b) I.z) (P.equiv (pieceInclusion P.G₀.hexagon c p)) =
      X.val.projection ((if c then P.motion.symm else 1) p.val) := by
  let forget := forgetCut X.val (piece X.val (D.side b) I.z)
  let H := P.G₀.hexagon
  let T := pieceMotion P.G₁.hexagon H P.motion P.vertices
  cases c
  · change forget (P.equiv (left H p)) = X.val.projection p.val
    rw [P.on_left] <;> rfl
  · obtain ⟨q, rfl⟩ := T.surjective p
    change forget (P.equiv (right H (T q))) = X.val.projection (P.motion.symm (T q).val)
    have hval : (T q).val = P.motion q.val := rfl
    rw [P.on_right q, hval, IsometryEquiv.symm_apply_apply] <;> rfl

/-- Use the two actual cut hexagons to embed one model pant with arclength
coordinates on the original cuff labels. -/
theorem exists_markedSide (A : Collars D) (hm : ∀ i, Mixed A i) (b : Bool) :
    Nonempty (MarkedSide A b) := by
  obtain ⟨I, hA⟩ := exists_cutInputs_with_collars D A b
  obtain ⟨P⟩ := exists_cutPants I
  have hmI : ∀ i, Mixed I.A i := hA.symm ▸ hm
  let σ := cutLabels I hmI
  let s := angularSign (firstSheet P)
  have label (j : Fin 3) : σ j = (I.q j).val.1 := cutLabels_apply I hmI j
  have hlen (j : Fin 3) :
      (thetaHexagon l).length (cuffIndex (σ j)) = P.G₀.hexagon.length (cuffIndex j) := by
    rw [P.length₀ j, ← label j]
    exact HyperbolicPants.Lengths.hexagon_length l.val l.property (σ j)
  have hs : s = 1 ∨ s = -1 := by
    dsimp only [s]
    cases firstSheet P <;> simp [angularSign]
  obtain ⟨M⟩ := exists_markedCongruence _ _ σ s hs hlen
  let forget := forgetCut X.val (piece X.val (D.side b) I.z)
  letI : CompactSpace (BaseCut D b I.z) := P.equiv.compactSpace
  have he : IsEmbedding forget :=
    ((forgetCut_continuous X.val _).isClosedEmbedding
      (forgetCut_injective I.q I.T (theta_side_frontier A hm b))).isEmbedding
  let f := forget ∘ (P.equiv ∘ M.pants)
  have hf : IsEmbedding f := he.comp (P.equiv.isEmbedding.comp M.pants.toHomeomorph.isEmbedding)
  have hsurj : Function.Surjective (P.equiv ∘ M.pants) :=
    P.equiv.surjective.comp M.pants.surjective
  have hRange : range f = closure (D.side b) := by
    rw [show f = forget ∘ (P.equiv ∘ M.pants) from rfl, hsurj.range_comp]
    exact forgetCut_range I.hz
  let bank (i : Fin 3) := (I.q (σ.symm i)).val.2
  let off (i : Fin 3) := I.s (σ.symm i) +
    angularSign (P.side₀ (σ.symm i)) * (M.offset (σ.symm i) / l.val i)
  let motion (c : Bool) : ℍ ≃ᵢ ℍ := (if sheet M.flip c then P.motion.symm else 1) * M.motion
  have hTag (i : Fin 3) : tag A (i, bank i) = b := by
    have hj : (I.q (σ.symm i)).val.1 = i := (label _).symm.trans (σ.apply_symm_apply i)
    have ht := (tag_iff I.A (I.q (σ.symm i)).val b).mpr (I.q (σ.symm i)).property
    change tag I.A ((I.q (σ.symm i)).val.1, bank i) = b at ht
    rw [hj, hA] at ht
    exact ht
  refine ⟨⟨f, hf, hRange, off, bank, hTag, ?_, motion, ?_⟩⟩
  · intro i u
    let j := σ.symm i
    have hji : σ j = i := σ.apply_symm_apply i
    have hi : (I.q j).val.1 = i := (label j).symm.trans hji
    have hperiod : period P.G₀.hexagon j = l.val i := by
      rw [period, P.length₀ j, hi]
      ring
    have hmap := M.cuff_map j u
    rw [hji, cuffParam_coe P.G₀.hexagon j] at hmap
    change forget (P.equiv (M.pants (cuffParam (thetaHexagon l) i
      (u : AddCircle (period (thetaHexagon l) i))))) = _
    dsimp only [forget]
    rw [hmap, cut_cuff_periodic P j, forget_boundaryAt_eq_axisValue (I.T (I.q j)), hperiod, hi]
    rw [show axisValue I.A i = axisValue A i from congrArg (fun C => axisValue C i) hA]
    apply congrArg (axisValue A i)
    change I.s j + angularSign (P.side₀ j) * ((M.offset j + s * u) / l.val i) =
      I.s j + angularSign (P.side₀ j) * (M.offset j / l.val i) +
        angularSign (I.q j).val.2 * (u / l.val i)
    dsimp only [s]
    rw [← cut_cuff_firstSheet_sign P j]
    ring
  · intro c p
    change forget (P.equiv (M.pants (pieceInclusion _ c p))) = _
    dsimp only [forget]
    rw [M.piece_image, forget_cut_piece P (sheet M.flip c) (M.piece p), M.piece_val] <;> rfl

end Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientThetaMarkedSide
