/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.BersDraft.Incidence
import Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientCuffSideExchange
import Mathlib.Tactic.Linarith

noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientG4CutObstruction

open Set Model Theta Hyperelliptic HyperellipticQuotientBasic
open MetricPants.ActualCollars MetricPants.CuffLifts MetricPants.FermiStrips Incidence
open HyperellipticQuotientSingleCuff HyperellipticQuotientCuffSideExchange

variable {X : GenusTwo} {l : Lengths} {D : PantsDecomposition X l}

private theorem off_actual_cuff (A : Collars D) (i : Fin 3) (s t : ℝ)
    (hs : |s| < A.width) (hn : s ≠ 0) :
    X.val.projection (chart (A.axis i) (s, t)) ∉ range (D.curves i).path := by
  intro hc
  have hcu : X.val.projection (chart (A.axis i) (s, t)) ∈ ⋃ j, range (D.curves j).path :=
    mem_iUnion.mpr ⟨i, hc⟩
  rcases lt_or_gt_of_ne hn with hn | hp
  · have hsr : -A.width < s := by
      rw [abs_of_neg hn] at hs
      linarith
    have hm : X.val.projection (chart (A.axis i) (s, t)) ∈ halfImage A A.width (i, false) :=
      ⟨_, ⟨(s, t), ⟨⟨hsr, hn⟩, mem_univ _⟩, rfl⟩, rfl⟩
    exact disjoint_left.mp (halfImage_no_cuff A le_rfl (i, false)) hm hcu
  · have hsr : s < A.width := by rwa [abs_of_pos hp] at hs
    have hm : X.val.projection (chart (A.axis i) (s, t)) ∈ halfImage A A.width (i, true) :=
      ⟨_, ⟨(s, t), ⟨⟨hp, hsr⟩, mem_univ _⟩, rfl⟩, rfl⟩
    exact disjoint_left.mp (halfImage_no_cuff A le_rfl (i, true)) hm hcu

private theorem side_label_eq {u v : Bool} {x : X.val.carrier}
    (hu : x ∈ D.side u) (hv : x ∈ D.side v) : u = v := by
  cases u <;> cases v
  · rfl
  · exact (disjoint_left.mp D.sides_disjoint hu hv).elim
  · exact (disjoint_left.mp D.sides_disjoint hv hu).elim
  · rfl

/-- On a fixed cuff a half-turn interchanges the signed collar sides.
When each pant is invariant, those signed sides belong to one pant. -/
theorem not_mixed_of_fixed_of_invariant_sides (h : Hyperelliptic X) (A : Collars D)
    (hsides : ∀ b, h.ι '' D.side b = D.side b) (i : Fin 3)
    (hfix : (fixedPoints h ∩ range (D.curves i).path).Nonempty) : ¬ Mixed A i := by
  let S : CuffStrip (D.curves i) := ⟨A.deck.element i, A.axis i, A.width, A.positive,
    projected_carrier A.deck i, off_actual_cuff A i⟩
  obtain ⟨x, hx, hfx⟩ := exists_exchanged_strip_point h (D.curves i) S hfix
  have h₁ : h.ι x ∈ D.side (tag A (i, true)) := by
    rw [← hsides (tag A (i, true))]
    exact mem_image_of_mem h.ι (tag_spec A (i, true) hx)
  have h₀ : h.ι x ∈ D.side (tag A (i, false)) := tag_spec A (i, false) hfx
  exact fun hne => hne (side_label_eq h₀ h₁)

end Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientG4CutObstruction
