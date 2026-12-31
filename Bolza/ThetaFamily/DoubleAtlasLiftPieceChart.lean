/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThetaFamily.DoubleAtlasPieceChart
public import Bolza.ThetaFamily.DoubleAtlasEmbedding
import Mathlib.Topology.Homeomorph.Lemmas

@[expose] public section
noncomputable section

namespace Bolza.ThetaFamily.DoubleAtlasLiftPieceChart

open scoped UpperHalfPlane MatrixGroups
open Set Topology
open HyperbolicPolygons.Hexagon HyperbolicPants.Gluing
open ThetaFamily.Double ThetaFamily.DoubleTopology ThetaFamily.CuffCircle
open ThetaFamily.DoubleAtlasEmbedding ThetaFamily.DoubleAtlasPieceCoordinates
open ThetaFamily.DoubleAtlasPieceChart ThetaFamily.DoubleAtlasBall

private theorem same_incl (H : RightAngledHexagon) (t : Fin 3 → ℝ) (b : Bool)
    {p q : Pants H} (he : incl H t b p = incl H t b q) : p = q :=
  (incl_closedEmbedding H t b).injective he

/-- A piecewise coordinate chart in one pants lifts to the double when
its source avoids the cuffs. -/
theorem lift_pieceChart (H : RightAngledHexagon) (t : Fin 3 → ℝ) (b : Bool)
    {V : Set (Pants H)} (hV : IsOpen V) (hno : ∀ p ∈ V, ∀ i, p ∉ range (cuffParam H i))
    (f : V → ℍ) (hf : IsOpenEmbedding f) (hp : PieceCoordinates H V f) :
    ∃ A : PieceChart H t, A.dom = incl H t b '' V := by
  let U := incl H t b '' V
  let e : V ≃ₜ U := (incl_closedEmbedding H t b).isEmbedding.homeomorphImage V
  have he (p : V) : (e p).val = incl H t b p.val := rfl
  let chart : U → ℍ := f ∘ e.symm
  have hU : IsOpen U := incl_image_open H t b hV hno
  refine ⟨⟨U, chart, hU, hf.comp e.symm.isOpenEmbedding, ?_⟩, rfl⟩
  intro c inner
  by_cases hcb : c = b
  · subst c
    obtain ⟨a, ha⟩ := hp inner
    refine ⟨a, fun q hq => ?_⟩
    have hq' : pieceInclusion H inner q ∈ V := by
      obtain ⟨z, hz, hzq⟩ := hq
      exact same_incl H t b hzq ▸ hz
    have hI : e ⟨pieceInclusion H inner q, hq'⟩ = ⟨incl H t b (pieceInclusion H inner q), hq⟩ :=
      Subtype.ext (he ⟨pieceInclusion H inner q, hq'⟩)
    change f (e.symm ⟨incl H t b (pieceInclusion H inner q), hq⟩) = _
    rw [← hI, e.symm_apply_apply]
    exact ha q hq'
  · refine ⟨1, fun q hq => ?_⟩
    obtain ⟨z, hz, hzq⟩ := hq
    rcases (incl_eq_iff H t b c _ _).mp hzq with h | h
    · exact (hcb h.1.symm).elim
    · obtain ⟨i, s, hs, _⟩ := h.2
      exact (hno z hz i ⟨s, hs.symm⟩).elim

end Bolza.ThetaFamily.DoubleAtlasLiftPieceChart
