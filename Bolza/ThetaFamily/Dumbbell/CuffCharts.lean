/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThetaFamily.Dumbbell.FoldedWindows
public import Bolza.ThetaFamily.Dumbbell.CuffFrames
public import Bolza.ThetaFamily.Dumbbell.PieceChart
public import Bolza.ThetaFamily.DoubleAtlasRawHalf

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.ThetaFamily.Dumbbell.CuffCharts

open scoped UpperHalfPlane MatrixGroups
open Set Metric _root_.Topology
open HyperbolicPolygons.Coordinates HyperbolicPants.Gluing
open PaperSkeleton.Theta (Lengths Triple)
open ThetaFamily.CuffCircle ThetaFamily.DoubleAtlasBall ThetaFamily.DoubleAtlasRawHalf
open ThetaFamily.Dumbbell.Cuffs ThetaFamily.Dumbbell.EndAxes ThetaFamily.Dumbbell.CuffFrames
open ThetaFamily.Dumbbell.NativeFrames ThetaFamily.Dumbbell.Quotient
open ThetaFamily.Dumbbell.PieceChart ThetaFamily.Dumbbell.WindowTraces
open ThetaFamily.Dumbbell.WindowQuotient ThetaFamily.Dumbbell.HalfDiskSewing
open ThetaFamily.Dumbbell.PairedWindows ThetaFamily.Dumbbell.FoldedWindows
open ThinPartUniformizingAction (nativeSL2)

variable {l : Lengths} {t : Triple} {i : Fin 3} {s r : ℝ}
variable {R : Bool → (ℍ ≃ᵢ ℍ)}

private theorem window_formula {e : Bool} {A : EndAxis l i e}
    (D : EndHalf l t i e A s r) (hD : MarkedPieces D)
    (hR : NormalizesNative (R (endSide i e))) (m : SL(2, ℝ)) (c : Bool) :
    ∃ a : SL(2, ℝ), ∀ (q : Piece (EndHexagon l i e))
      (hq : pieceInclusion (EndHexagon l i e) c q ∈ pantsWindow l t i e s r),
        nativeSL2 m (R (endSide i e)
          (D.chart ⟨pieceInclusion (EndHexagon l i e) c q, hq⟩).val) =
        nativeSL2 a ((R (endSide i e) * pieceOrientation c) q.val) := by
  obtain ⟨a, ha⟩ := hD c
  obtain ⟨b, hb⟩ := hR a
  refine ⟨m * b, fun q hq => ?_⟩
  simp only [ha q hq, hb, nativeSL2.map_mul, IsometryEquiv.mul_apply]

private theorem formula_on_window {e : Bool} {f : sewnWindow l t i s r → ℍ}
    {b c : Bool} {a : SL(2, ℝ)}
    (hf : ∀ (q : Piece (EndHexagon l i e))
      (hq : pieceInclusion (EndHexagon l i e) c q ∈ pantsWindow l t i e s r),
      f (pantsWindowIncl e ⟨pieceInclusion (EndHexagon l i e) c q, hq⟩) =
        nativeSL2 a ((R (endSide i e) * pieceOrientation c) q.val))
    (q : Piece (hexagon l b))
    (hq : incl l t b (pieceInclusion (hexagon l b) c q) ∈ sewnWindow l t i s r)
    (hw : (⟨b, pieceInclusion (hexagon l b) c q⟩ : Representatives l) ∈ window l t i e s r) :
    f ⟨incl l t b (pieceInclusion (hexagon l b) c q), hq⟩ =
      nativeSL2 a ((R b * pieceOrientation c) q.val) := by
  have hb : b = endSide i e := by
    obtain ⟨x, _, hx⟩ := hw
    exact (congrArg Sigma.fst hx).symm
  subst b
  exact hf q (window_mem_iff.mp hw)

private theorem assemble_cuff_chart {A₀ : EndAxis l i false} {A₁ : EndAxis l i true}
    (hR : ∀ b, NormalizesNative (R b)) (a : SL(2, ℝ))
    (D₀ : EndHalf l t i false A₀ s r) (D₁ : EndHalf l t i true A₁ s r)
    (hD₀ : MarkedPieces D₀) (hD₁ : MarkedPieces D₁)
    (f : sewnWindow l t i s r → ℍ) (hf : IsOpenEmbedding f)
    (h₀ : ∀ x, f (pantsWindowIncl false x) = R (endSide i false) (D₀.chart x).val)
    (h₁ : ∀ x, f (pantsWindowIncl true x) = nativeSL2 a (R (endSide i true) (D₁.chart x).val))
    (hr : 0 < r) :
    ∃ C : PieceChart l t (fun b c => R b * pieceOrientation c),
      proj l t (endPoint l t i false s) ∈ C.dom := by
  refine ⟨⟨sewnWindow l t i s r, f, sewnWindow_open D₀ D₁, hf, ?_⟩, ?_⟩
  · intro b c
    obtain ⟨a₀, ha₀⟩ := window_formula D₀ hD₀ (hR _) 1 c
    obtain ⟨a₁, ha₁⟩ := window_formula D₁ hD₁ (hR _) a c
    refine ⟨(fun | false => a₀ | true => a₁), fun q hq => ?_⟩
    have hp : (⟨b, pieceInclusion (hexagon l b) c q⟩ : Representatives l) ∈
        proj l t ⁻¹' sewnWindow l t i s r := hq
    rw [sewnWindow_preimage D₀ D₁] at hp
    rcases hp with hw | hw
    · refine ⟨false, formula_on_window (e := false) (R := R) (a := a₀) ?_ q hq hw⟩
      intro p hp
      have hidentity (z : ℍ) : nativeSL2 1 z = z := by
        simp only [nativeSL2.map_one, IsometryEquiv.coe_one, id_eq]
      exact (h₀ _).trans ((hidentity _).symm.trans (ha₀ p hp))
    · refine ⟨true, formula_on_window (e := true) (R := R) (a := a₁) ?_ q hq hw⟩
      intro p hp
      exact (h₁ _).trans (ha₁ p hp)
  · have hmem := (endPoint_mem_window A₀ D₀ (s : AddCircle (l.val i))).mpr
      ⟨s, by simpa only [sub_self, abs_zero] using hr, rfl⟩
    exact ⟨_, Or.inl hmem, rfl⟩

/-- One sewn chart theorem for all three cuff identifications. -/
theorem sewn_cuff_pieceChart (l : Lengths) (t : Triple)
    (R : Bool → (ℍ ≃ᵢ ℍ)) (hR : ∀ b, NormalizesNative (R b)) (i : Fin 3)
    (A₀ : EndAxis l i false) (A₁ : EndAxis l i true)
    (hM : CuffMotion l R i A₀ A₁ (t i)) (u : AddCircle (l.val i)) :
    ∃ C : PieceChart l t (fun b c => R b * pieceOrientation c),
      proj l t (endPoint l t i false u) ∈ C.dom := by
  obtain ⟨s, rfl⟩ := QuotientAddGroup.mk_surjective u
  obtain ⟨a, ha, hscore⟩ := hM
  obtain ⟨r, hr, hd, D₀, D₁, hD₀, hD₁⟩ := exists_paired_windows l t i A₀ A₁ s
  let S := R (endSide i false)
  let E := S⁻¹ * nativeSL2 a * R (endSide i true)
  have hE (z : ℍ) : S (E z) = nativeSL2 a (R (endSide i true) z) :=
    S.apply_symm_apply _
  have hm (v : ℝ) : E (A₁.G v) = A₀.G (t i - v) :=
    S.injective ((hE _).trans (ha v))
  obtain ⟨f, hf, h₀, h₁⟩ := folded_window_chart D₀ D₁ hd E hm hscore
  exact assemble_cuff_chart hR a D₀ D₁ hD₀ hD₁ (S ∘ f)
    (S.toHomeomorph.isOpenEmbedding.comp hf)
    (fun x => congrArg S (h₀ x))
    (fun x => (congrArg S (h₁ x)).trans (hE _)) hr

end Bolza.ThetaFamily.Dumbbell.CuffCharts
