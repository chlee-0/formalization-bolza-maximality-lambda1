/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThetaFamily.Dumbbell.NativeFrames
public import Bolza.ThetaFamily.Dumbbell.OffCuffCharts

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.ThetaFamily.Dumbbell.FramedOffCuff

open scoped UpperHalfPlane MatrixGroups
open Set Topology
open HyperbolicPants.Gluing
open PaperSkeleton.Theta (Lengths Triple)
open ThetaFamily.CuffCircle ThetaFamily.DoubleAtlasBall
open ThetaFamily.Dumbbell.Cuffs ThetaFamily.Dumbbell.Quotient
open ThetaFamily.Dumbbell.PantsCharts ThetaFamily.Dumbbell.PieceChart
open ThetaFamily.Dumbbell.OffCuffCharts ThetaFamily.Dumbbell.NativeFrames
open ThinPartUniformizingAction (nativeSL2)

theorem off_cuff_pieceChart_in_frames (l : Lengths) (t : Triple)
    (R : Bool → (ℍ ≃ᵢ ℍ)) (hR : ∀ b, NormalizesNative (R b))
    (b : Bool) (p : Pants (hexagon l b))
    (hp : ∀ j, p ∉ range (cuffParam (hexagon l b) j)) :
    ∃ C : PieceChart l t (fun b c => R b * pieceOrientation c), incl l t b p ∈ C.dom := by
  obtain ⟨P, hP⟩ := off_cuff_pantsChart (hexagon l b) p hp
  obtain ⟨A, hA⟩ := off_cuff_pieceChart l t b p hp
  let V := A.dom ∩ incl l t b '' P.dom
  have hV : IsOpen V := A.isOpen_dom.inter (off_cuff_image_open P.isOpen_dom P.offCuff)
  let I : V → A.dom := fun x => ⟨x.val, x.property.1⟩
  have hI : IsOpenEmbedding I :=
    IsOpenEmbedding.of_comp I A.isOpen_dom.isOpenEmbedding_subtypeVal hV.isOpenEmbedding_subtypeVal
  let f : V → ℍ := fun x => R b (A.coord (I x))
  have hf : IsOpenEmbedding f :=
    (R b).toHomeomorph.isOpenEmbedding.comp (A.isOpenEmbedding_coord.comp hI)
  refine ⟨⟨V, f, hV, hf, ?_⟩, hA, mem_image_of_mem _ hP⟩
  intro d c
  by_cases he : d = b
  · subst d
    obtain ⟨m, hm⟩ := A.pieces b c
    choose a ha using fun k : Bool => hR b (m k)
    refine ⟨a, fun q hq => ?_⟩
    obtain ⟨k, hk⟩ := hm q hq.1
    refine ⟨k, ?_⟩
    change R b (A.coord ⟨incl l t b (pieceInclusion (hexagon l b) c q), hq.1⟩) = _
    simp only [hk, ha, IsometryEquiv.mul_apply]
  · refine ⟨fun _ => 1, fun q hq => ?_⟩
    obtain ⟨x, hx, heq⟩ := hq.2
    rcases (proj_eq_iff (l := l) (t := t) ⟨b, x⟩ ⟨d, pieceInclusion (hexagon l d) c q⟩).mp
        heq with hh | ⟨j, e, u, hh, _⟩
    · exact (he (congrArg Sigma.fst hh).symm).elim
    · obtain ⟨k, hk⟩ := endPoint_on_cuff hh.symm
      exact (P.offCuff x hx k hk).elim

end Bolza.ThetaFamily.Dumbbell.FramedOffCuff
