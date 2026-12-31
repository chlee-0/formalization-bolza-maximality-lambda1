/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThetaFamily.DoubleAtlasCuffNormalize
public import Bolza.ThetaFamily.DoubleAtlasFoldSewing
public import Bolza.ThetaFamily.DoubleAtlasPieceChart

@[expose] public section
noncomputable section

namespace Bolza.ThetaFamily.DoubleAtlasCuffPieces

open scoped UpperHalfPlane MatrixGroups
open Set Metric Topology
open HyperbolicPolygons.Hexagon HyperbolicPolygons.Lines
open HyperbolicPants.Gluing
open ThetaFamily.CuffCircle ThetaFamily.Double
open ThetaFamily.DoubleAtlasBall ThetaFamily.DoubleAtlasCuffAxis ThetaFamily.DoubleAtlasCuffNormalize
open ThetaFamily.DoubleAtlasMarkedHalf ThetaFamily.DoubleAtlasRawHalf
open ThetaFamily.DoubleAtlasPieceCoordinates ThetaFamily.DoubleAtlasPieceChart
open ThetaFamily.DoubleAtlasFoldSewing ThetaFamily.DoubleAtlasSewingDomain
open ThinPartUniformizingAction (nativeSL2)

private theorem sewn_piece_formula {H : RightAngledHexagon} {t : Fin 3 → ℝ}
    {U : Bool → Set (Pants H)}
    (hg : ∀ j s, cuffParam H j s ∈ U false ↔ paired H t j s ∈ U true)
    (f : sewnDomain H t U → ℍ) (b : Bool) (g : U b → ℍ) (hp : PieceCoordinates H (U b) g)
    (hf : ∀ x, f (sewnIncl U hg b x) = g x) (c : Bool) :
    ∃ a : SL(2, ℝ), ∀ (q : Piece H)
      (h : incl H t b (pieceInclusion H c q) ∈ sewnDomain H t U),
      f ⟨incl H t b (pieceInclusion H c q), h⟩ = nativeSL2 a (pieceOrientation c q.val) := by
  obtain ⟨a, ha⟩ := hp c
  refine ⟨a, fun q h => ?_⟩
  have hq : pieceInclusion H c q ∈ U b :=
    (incl_mem_sewnDomain hg b _).mp h
  have he : sewnIncl U hg b ⟨pieceInclusion H c q, hq⟩ =
      ⟨incl H t b (pieceInclusion H c q), h⟩ := rfl
  exact (congrArg f he.symm).trans ((hf ⟨pieceInclusion H c q, hq⟩).trans (ha q hq))

/-- Sewing two marked half-disks on the cuff axis preserves their piece
formulas. The copy-true formula is composed with the positive half-turn. -/
theorem sewn_cuff_pieceChart (H : RightAngledHexagon) (t : Fin 3 → ℝ)
    (j : Fin 3) (A : CuffAxis H j) (s r : ℝ) (hr : 0 < r)
    (D₀ : MarkedHalf H j A.G s r) (D₁ : MarkedHalf H j A.G (t j - s) r)
    (hD₀ : MarkedPieces D₀) (hD₁ : MarkedPieces D₁) :
    ∃ C : PieceChart H t, incl H t false (cuffParam H j s) ∈ C.dom := by
  let U := foldWindows H t j s r
  let hg := marked_halves_pair (t := t) D₀ D₁ A.iso A.carrier
  obtain ⟨a, _, chart, ho, he, _, hc, h₀, h₁⟩ :=
    sewn_marked_halves_chart H t j A.G s r hr A.iso A.carrier D₀ D₁
  refine ⟨⟨sewnDomain H t U, chart, ho, he, ?_⟩, hc⟩
  intro b c
  cases b
  · exact sewn_piece_formula hg chart false (fun x => (D₀.chart x).val) hD₀ h₀ c
  · exact sewn_piece_formula hg chart true (fun x => nativeSL2 a (D₁.chart x).val)
      (postcompose_pieceCoordinates hD₁ a) h₁ c

/-- The literal cuff point of the double has an oriented piece chart. -/
theorem cuff_pieceChart (H : RightAngledHexagon) (t : Fin 3 → ℝ)
    (j : Fin 3) (u : AddCircle (period H j)) :
    ∃ C : PieceChart H t, incl H t false (cuffParam H j u) ∈ C.dom := by
  obtain ⟨s, rfl⟩ := QuotientAddGroup.mk_surjective u
  obtain ⟨A⟩ := cuffAxis_exists H j
  obtain ⟨ρ₀, hρ₀, h₀⟩ := cuff_marked_half_pieces A s
  obtain ⟨ρ₁, hρ₁, h₁⟩ := cuff_marked_half_pieces A (t j - s)
  let r := min ρ₀ ρ₁
  have hr : 0 < r := lt_min hρ₀ hρ₁
  obtain ⟨D₀, hD₀⟩ := h₀ r hr (min_le_left _ _)
  obtain ⟨D₁, hD₁⟩ := h₁ r hr (min_le_right _ _)
  exact sewn_cuff_pieceChart H t j A s r hr D₀ D₁ hD₀ hD₁

end Bolza.ThetaFamily.DoubleAtlasCuffPieces
