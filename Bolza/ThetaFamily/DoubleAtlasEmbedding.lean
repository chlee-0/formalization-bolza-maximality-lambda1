/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThetaFamily.DoubleTopology
public import Bolza.ThetaFamily.DoubleAtlasBall
import Mathlib.Topology.Homeomorph.Lemmas

@[expose] public section
noncomputable section

namespace Bolza.ThetaFamily.DoubleAtlasEmbedding

open scoped UpperHalfPlane
open Set Metric Topology
open HyperbolicPolygons.Hexagon HyperbolicPants.Gluing
open ThetaFamily.Double ThetaFamily.DoubleTopology ThetaFamily.CuffCircle

/-- A relatively open subset of one pants, disjoint from its cuffs, maps to
an open subset of the double. -/
theorem incl_image_open (H : RightAngledHexagon) (t : Fin 3 → ℝ) (b : Bool)
    {U : Set (Pants H)} (hU : IsOpen U) (hcuff : ∀ p ∈ U, ∀ i, p ∉ range (cuffParam H i)) :
    IsOpen (incl H t b '' U) := by
  have hne : b ≠ !b := by cases b <;> decide +kernel
  have hcover : range (incl H t b) ∪ range (incl H t (!b)) = univ := by
    cases b
    · exact incl_cover H t
    · exact (union_comm _ _).trans (incl_cover H t)
  have he : incl H t b '' U = (incl H t b '' Uᶜ ∪ range (incl H t (!b)))ᶜ := by
    ext x
    constructor
    · rintro ⟨p, hp, rfl⟩ (h | h)
      · obtain ⟨q, hq, he⟩ := h
        exact hq ((incl_closedEmbedding H t b).injective he ▸ hp)
      · obtain ⟨q, he⟩ := h
        rcases (incl_eq_iff H t b (!b) p q).mp he.symm with hsame | hcross
        · exact hne hsame.1
        · obtain ⟨i, s, he, _⟩ := hcross.2
          exact hcuff p hp i ⟨s, he.symm⟩
    · intro h
      have hx : x ∈ range (incl H t b) ∪ range (incl H t (!b)) := by
        rw [hcover]
        exact mem_univ _
      rcases hx with ⟨p, rfl⟩ | hx
      · by_cases hp : p ∈ U
        · exact ⟨p, hp, rfl⟩
        · exact (h (Or.inl ⟨p, hp, rfl⟩)).elim
      · exact (h (Or.inr hx)).elim
  rw [he]
  exact (((incl_closedEmbedding H t b).isClosedMap _ hU.isClosed_compl).union
    (incl_closedEmbedding H t (!b)).isClosed_range).isOpen_compl

/-- Transport an actual pants-ball isometry to an open Möbius-chart domain of
the double. The distance law uses the given pants metric. -/
theorem chart_of_ball_isometry (H : RightAngledHexagon) (t : Fin 3 → ℝ) (b : Bool)
    (p : Pants H) (z : ℍ) (r : ℝ) (hr : 0 < r) (e : ball p r ≃ᵢ ball z r)
    (hcuff : ∀ x ∈ ball p r, ∀ i, x ∉ range (cuffParam H i)) :
    ∃ chart : incl H t b '' ball p r → ℍ,
      IsOpen (incl H t b '' ball p r) ∧ IsOpenEmbedding chart ∧
      incl H t b p ∈ incl H t b '' ball p r ∧
      ∃ (h : ball p r ≃ₜ (incl H t b '' ball p r)),
        (∀ x, (h x).val = incl H t b x.val) ∧
        ∀ x, chart (h x) = (e x).val := by
  let h := (incl_closedEmbedding H t b).isEmbedding.homeomorphImage (ball p r)
  let chart : incl H t b '' ball p r → ℍ := fun x => (e (h.symm x)).val
  refine ⟨chart, incl_image_open H t b isOpen_ball hcuff, ?_, ⟨p, mem_ball_self hr, rfl⟩,
    h, fun x => rfl, ?_⟩
  · exact isOpen_ball.isOpenEmbedding_subtypeVal.comp
      (e.toHomeomorph.isOpenEmbedding.comp h.symm.isOpenEmbedding)
  · intro x
    change (e (h.symm (h x))).val = (e x).val
    rw [h.symm_apply_apply]

end Bolza.ThetaFamily.DoubleAtlasEmbedding
