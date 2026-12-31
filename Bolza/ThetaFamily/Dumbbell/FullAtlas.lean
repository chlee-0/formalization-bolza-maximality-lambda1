/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThetaFamily.Dumbbell.CuffCharts
public import Bolza.ThetaFamily.Dumbbell.FramedOffCuff
public import Bolza.ThetaFamily.Dumbbell.Compatibility
public import Bolza.ThetaFamily.MobiusAtlas

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.ThetaFamily.Dumbbell.FullAtlas

open Set
open PaperSkeleton.Theta (Lengths Triple)
open ThetaFamily.CuffCircle ThetaFamily.DoubleAtlasBall ThetaFamily.DoubleAtlasCuffAxis
open ThetaFamily.Dumbbell.Cuffs ThetaFamily.Dumbbell.Quotient ThetaFamily.Dumbbell.NativeFrames
open ThetaFamily.Dumbbell.EndAxes ThetaFamily.Dumbbell.CuffFrames ThetaFamily.Dumbbell.CuffCharts
open ThetaFamily.Dumbbell.FramedOffCuff ThetaFamily.Dumbbell.PieceChart ThetaFamily.Dumbbell.Compatibility
open ThetaFamily.MobiusAtlas

open scoped UpperHalfPlane

def sewingFrame (l : Lengths) : Bool → (ℍ ≃ᵢ ℍ) :=
  Classical.choose (exists_cuff_frames l)

theorem sewingFrame_normalizes (l : Lengths) (b : Bool) : NormalizesNative (sewingFrame l b) :=
  (Classical.choose_spec (exists_cuff_frames l)).1 b

theorem pieceCharts_cover (l : Lengths) (t : Triple) (x : Dumbbell l t) :
    ∃ C : PieceChart l t (fun b c => sewingFrame l b * pieceOrientation c), x ∈ C.dom := by
  obtain ⟨⟨b, p⟩, rfl⟩ := (proj_quotient l t).surjective x
  by_cases h : ∃ j, p ∈ range (cuffParam (hexagon l b) j)
  · obtain ⟨j, u, rfl⟩ := h
    obtain ⟨i, e, s, he⟩ := cuff_has_end l t b j u
    obtain ⟨A₀⟩ := cuffAxis_exists (EndHexagon l i false) (endCuff i false)
    obtain ⟨A₁⟩ := cuffAxis_exists (EndHexagon l i true) (endCuff i true)
    have hm := (Classical.choose_spec (exists_cuff_frames l)).2 i A₀ A₁ (t i)
    obtain ⟨C, hC⟩ := sewn_cuff_pieceChart l t (sewingFrame l)
      (sewingFrame_normalizes l) i A₀ A₁ hm s
    refine ⟨C, ?_⟩
    rw [← he]
    cases e
    · exact hC
    · rwa [← glue_eq l t i s]
  · exact off_cuff_pieceChart_in_frames l t (sewingFrame l) (sewingFrame_normalizes l) b p
      (fun j hj => h ⟨j, hj⟩)

/-- The full positive Möbius atlas on the actual sewn dumbbell quotient. -/
def dumbbellAtlas (l : Lengths) (t : Triple) : MobiusAtlas.{0, 0} (Dumbbell l t) where
  ι := PieceChart l t (fun b c => sewingFrame l b * pieceOrientation c)
  dom := PieceChart.dom
  chart := chartTotal
  isOpen_dom := PieceChart.isOpen_dom
  isOpenEmbedding_chart := by
    intro A
    have he : (fun x : A.dom => chartTotal A x.val) = A.coord :=
      funext fun x => chartTotal_on A x.property
    rw [he]
    exact A.isOpenEmbedding_coord
  cover := pieceCharts_cover l t
  compat := pieceChart_compat

end Bolza.ThetaFamily.Dumbbell.FullAtlas
