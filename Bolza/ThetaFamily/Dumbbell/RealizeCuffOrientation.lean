/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThetaFamily.Dumbbell.RealizeCutPants
import Bolza.PaperSkeleton.MetricPants.ActualHexagonsEdges
public import Bolza.HyperbolicPolygons.FanCoverage
public import Bolza.ThetaFamily.Symmetry.PantsCongruence
import Bolza.ThinPartSideOrientation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.ThetaFamily.Dumbbell.RealizeCuffOrientation

open scoped UpperHalfPlane MatrixGroups
open Set _root_.Topology PaperSkeleton.Model PaperSkeleton.Theta
open PaperSkeleton.ClosedGeodesics (translationLength)
open PaperSkeleton.MetricPants.ActualCollars
open PaperSkeleton.MetricPants.ActualCutInputs
open PaperSkeleton.MetricPants.ActualHexagons
open PaperSkeleton.MetricPants.ActualHexagonsFrontier
open PaperSkeleton.MetricPants.ActualHexagonsWalk
open PaperSkeleton.MetricPants.ActualHexagonsClosure (chamber_subset_closedPiece)
open PaperSkeleton.MetricPants.BoundaryOrbits
open PaperSkeleton.MetricPants.CutCollarLift
open PaperSkeleton.MetricPants.CutPieceCover (translateAxis)
open PaperSkeleton.MetricPants.FermiStrips
open PaperSkeleton.MetricPants.LiftedSides (piece piece_open)
open PaperSkeleton.MetricPants.SeamChamberOrbits (chamber)
open PaperSkeleton.MetricPants.SeamLiftTranslate (move_mem_piece)
open PaperSkeleton.MetricPants.SignedCuffWalkArc
open HyperbolicPants.Gluing HyperbolicPolygons.Hexagon
open HyperbolicPolygons.Area (region)
open HyperbolicPolygons.FanCoverage
open ThinPartUniformizingAction (nativeSL2)
open ThinPartTriangleSquare (determinant)
open ThinPartSideOrientation (native_determinant matrixWeight_pos)
open ThetaFamily.Dumbbell.RealizeCutPants
open ThetaFamily.Symmetry.PantsCongruence (sheet)

variable {X : GenusTwo} {l : Lengths} {D : PantsDecomposition X l} {b : Bool}
variable {I : CutInputs D b} {w : ℍ} {side : Fin 3 → Bool}

private def frame (G : ChamberHexagon (chamber I.S w) I.q I.T I.S I.s I.t side)
    (j : Fin 3) : ℍ ≃ᵢ ℍ :=
  (((G.cyclic.located.cuffDeck j).val * (I.T (I.q j)).motion : X.val.group) : ℍ ≃ᵢ ℍ) *
    nativeSL2 ((I.A.axis (I.q j).val.1).matrix)

private abbrev ell (I : CutInputs D b) (j : Fin 3) :=
  translationLength X.val (I.A.deck.element (I.q j).val.1)

private theorem frame_point
    (G : ChamberHexagon (chamber I.S w) I.q I.T I.S I.s I.t side)
    (j : Fin 3) (u v : ℝ) :
    frame G j (ThinPartFermi.lift (ell I j) (u, v)) =
      ((G.cyclic.located.cuffDeck j).val : ℍ ≃ᵢ ℍ)
        (((I.T (I.q j)).motion : ℍ ≃ᵢ ℍ) (chart (I.A.axis (I.q j).val.1) (u, v))) := rfl

private theorem line_frame_iff
    (G : ChamberHexagon (chamber I.S w) I.q I.T I.S I.s I.t side)
    (j : Fin 3) (p : ThinPartFermi.Plane) :
    frame G j (ThinPartFermi.lift (ell I j) p) ∈ (G.hexagon.line (cuffIndex j)).carrier ↔ p.1 = 0 := by
  rw [G.cuff_support]
  change frame G j (ThinPartFermi.lift (ell I j) p) ∈
    ((G.cyclic.located.cuffDeck j).val : ℍ ≃ᵢ ℍ) '' (I.T (I.q j)).boundary.axis ↔ _
  rw [← (I.T (I.q j)).axis_eq]
  obtain ⟨u, v⟩ := p
  rw [frame_point, ((G.cyclic.located.cuffDeck j).val : ℍ ≃ᵢ ℍ).injective.mem_set_image]
  unfold liftedAxis
  rw [((I.T (I.q j)).motion : ℍ ≃ᵢ ℍ).injective.mem_set_image, chart_carrier]

private theorem frame_axis_iff
    (G : ChamberHexagon (chamber I.S w) I.q I.T I.S I.s I.t side)
    (j : Fin 3) (p : ℍ) :
    frame G j p ∈ (G.hexagon.line (cuffIndex j)).carrier ↔ p.re = 0 := by
  have hn : ell I j ≠ 0 := (I.A.axis (I.q j).val.1).positive.ne'
  obtain ⟨u, rfl⟩ := (ThinPartFermi.homeomorph (ell I j) hn).surjective p
  change frame G j (ThinPartFermi.lift (ell I j) u) ∈ _ ↔
    (ThinPartFermi.lift (ell I j) u).re = 0
  rw [line_frame_iff, ThinPartFermi.lift_re, ThinPartFermi.x, ThinPartFermi.scale, mul_eq_zero,
    or_iff_right (Real.exp_pos _).ne', Real.tanh_eq_sinh_div_cosh,
    div_eq_zero_iff, or_iff_left (Real.cosh_pos _).ne', Real.sinh_eq_zero]

private def inwardSign (e : Bool) : ℝ := if e then 1 else -1

private theorem re_sign (L u v : ℝ) (h : 0 < u) (e : Bool) :
    0 < inwardSign e * (ThinPartFermi.lift L (signedRadius e u, v)).re := by
  rw [ThinPartFermi.lift_re, ThinPartFermi.x, ThinPartFermi.scale]
  have ht : 0 < Real.tanh u := by
    rw [Real.tanh_eq_sinh_div_cosh]
    exact div_pos (Real.sinh_pos_iff.mpr h) (Real.cosh_pos _)
  cases e <;> simpa [inwardSign, signedRadius, Real.tanh_neg] using
    mul_pos (Real.exp_pos (L * v)) ht

private theorem inward_at_vertex
    (G : ChamberHexagon (chamber I.S w) I.q I.T I.S I.s I.t side)
    (j : Fin 3) :
    0 < inwardSign (I.q j).val.2 *
      ((frame G j).symm (G.hexagon.vertex (cuffIndex j + 1 + 1))).re := by
  let ψ := frame G j
  let C := piece X.val (D.side b) I.z
  let f : ℍ → ℝ := fun p => inwardSign (I.q j).val.2 * (ψ.symm p).re
  have hcont : Continuous f :=
    continuous_const.mul (UpperHalfPlane.continuous_re.comp ψ.symm.continuous)
  have hno (p : ℍ) (hp : p ∈ C) : f p ≠ 0 := by
    have ha : (ψ.symm p).re ≠ 0 := by
      intro h
      have hmem := (frame_axis_iff G j (ψ.symm p)).mpr h
      change ψ (ψ.symm p) ∈ _ at hmem
      rw [ψ.apply_symm_apply, G.cuff_support] at hmem
      have hf := (translateAxis (I.T (I.q j)).boundary (G.cyclic.located.cuffDeck j)).incident hmem
      exact hf.2 ((piece_open (D.openSide b)).interior_eq.symm ▸ hp)
    have hs : inwardSign (I.q j).val.2 ≠ 0 := by cases (I.q j).val.2 <;> norm_num [inwardSign]
    exact mul_ne_zero hs ha
  obtain hc | hc := (show IsPreconnected C from isPreconnected_connectedComponentIn).subset_or_subset
    (isOpen_lt continuous_const hcont) (isOpen_lt hcont continuous_const)
    (disjoint_left.mpr fun p hp hn => (lt_asymm hp hn))
    (show C ⊆ {p | 0 < f p} ∪ {p | f p < 0} from
      fun p hp => by
        rcases lt_or_gt_of_ne (hno p hp) with h | h
        · exact Or.inr h
        · exact Or.inl h)
  · let v := G.hexagon.vertex (cuffIndex j + 1 + 1)
    have hv : v ∈ closure C := by
      apply closure_minimal (chamber_subset_closedPiece I.S w) isClosed_closure
      rw [← G.region_eq]
      exact vertex_mem_region G.hexagon _
    have hle : 0 ≤ f v := closure_minimal (fun p hp => (hc hp).le)
      (isClosed_le continuous_const hcont) hv
    have hstrict : (ψ.symm v).re ≠ 0 := by
      intro h
      have hl := (frame_axis_iff G j (ψ.symm v)).mpr h
      change ψ (ψ.symm v) ∈ _ at hl
      rw [ψ.apply_symm_apply] at hl
      have h₁ : cuffIndex j + 1 + 1 ≠ cuffIndex j := by fin_cases j <;> decide +kernel
      have h₂ : cuffIndex j + 1 + 1 ≠ cuffIndex j + 1 := by fin_cases j <;> decide +kernel
      exact (ne_of_lt (G.hexagon.strict_side (cuffIndex j) _ h₁ h₂))
        hl
    have hs : inwardSign (I.q j).val.2 ≠ 0 := by cases (I.q j).val.2 <;> norm_num [inwardSign]
    exact lt_of_le_of_ne hle (mul_ne_zero hs hstrict).symm
  · let u := I.A.width / 2
    let e := (I.q j).val.2
    let v := ψ (ThinPartFermi.lift (ell I j) (signedRadius e u, 0))
    have hu : 0 < u := half_pos I.A.positive
    have hv : v ∈ C := by
      change frame G j (ThinPartFermi.lift (ell I j) (signedRadius e u, 0)) ∈ C
      rw [frame_point]
      exact move_mem_piece _ (rawPoint_mem_piece (I.T (I.q j)) hu (half_lt_self I.A.positive) 0)
    have hp : 0 < f v := by
      dsimp only [f, v]
      rw [ψ.symm_apply_apply]
      exact re_sign _ _ _ hu e
    exact (lt_asymm hp (hc hv)).elim

private theorem cuff_vertices_in_frame
    (G : ChamberHexagon (chamber I.S w) I.q I.T I.S I.s I.t side)
    (j : Fin 3) :
    G.hexagon.vertex (cuffIndex j) =
        frame G j (ThinPartFermi.lift (ell I j) (0, if side j then I.s j + 1 else I.s j)) ∧
    G.hexagon.vertex (cuffIndex j + 1) =
        frame G j (ThinPartFermi.lift (ell I j) (0, I.t j)) := by
  let L := G.cyclic.located
  have h (v : unitInterval) : L.walk.path (cuffIndex j) v =
      frame G j (ThinPartFermi.lift (ell I j) (0, cuffWalkParameter (I.s j) (I.t j) (side j) v)) := by
    change (L.walk.edge (cuffIndex j) v).val = _
    rw [L.cuff_eq, frame_point]
    have hzero : signedRadius (I.q j).val.2 0 = 0 := by cases (I.q j).val.2 <;> simp [signedRadius]
    change ((L.cuffDeck j).val : ℍ ≃ᵢ ℍ)
      (((I.T (I.q j)).motion : ℍ ≃ᵢ ℍ) (chart _ (signedRadius (I.q j).val.2 0, _))) = _
    rw [hzero]
  constructor
  · rw [G.vertex_eq]
    simpa [LiftedWalk.vertex, cuffWalkParameter] using h 0
  · rw [G.vertex_eq, ← L.path_end]
    simpa [cuffWalkParameter] using h 1

private theorem determinant_normalized (L s t : ℝ) (p : ℍ) :
    determinant (ThinPartFermi.lift L (0, s)) (ThinPartFermi.lift L (0, t)) p =
      (Real.exp (L * s) ^ 2 - Real.exp (L * t) ^ 2) * p.re := by
  unfold determinant ThinPartNativeHalfspaces.coordinates
  simp only [ThinPartFermi.lift_re, ThinPartFermi.lift_im, ThinPartFermi.x, ThinPartFermi.y,
    ThinPartFermi.scale, Real.tanh_zero, Real.cosh_zero, mul_zero, div_one]
  ring

/-- The same choice of sheet orients every cuff by the actual signed bank. -/
theorem cuff_direction
    (G : ChamberHexagon (chamber I.S w) I.q I.T I.S I.s I.t side) (j : Fin 3) :
    (if 0 < orientation G.hexagon then side j else !(side j)) = (I.q j).val.2 := by
  let v := G.hexagon.vertex (cuffIndex j + 1 + 1)
  let p := (frame G j).symm v
  let s := if side j then I.s j + 1 else I.s j
  let L := ell I j
  have hp : frame G j p = v := (frame G j).apply_symm_apply v
  have hO := orientation_consecutive G.hexagon (cuffIndex j)
  unfold consecutiveDet at hO
  rw [(cuff_vertices_in_frame G j).1, (cuff_vertices_in_frame G j).2] at hO
  change 0 < orientation G.hexagon * determinant
    (frame G j (ThinPartFermi.lift L (0, s))) (frame G j (ThinPartFermi.lift L (0, I.t j))) v at hO
  rw [← hp] at hO
  obtain ⟨m, hm⟩ := X.val.orientation ((G.cyclic.located.cuffDeck j).val * (I.T (I.q j)).motion)
  have hframe : frame G j = nativeSL2 (m * (I.A.axis (I.q j).val.1).matrix) := by
    rw [frame, ← hm, nativeSL2.map_mul]
  rw [hframe, native_determinant, ← mul_div_assoc] at hO
  let a := m * (I.A.axis (I.q j).val.1).matrix
  have hD := (div_pos_iff_of_pos_right (mul_pos
    (mul_pos (matrixWeight_pos a (ThinPartFermi.lift L (0, s)))
      (matrixWeight_pos a (ThinPartFermi.lift L (0, I.t j)))) (matrixWeight_pos a p))).mp hO
  rw [determinant_normalized] at hD
  have hr := inward_at_vertex G j
  change 0 < inwardSign (I.q j).val.2 * p.re at hr
  have hL : 0 < L := (I.A.axis (I.q j).val.1).positive
  have hneg : side j = false → Real.exp (L * s) ^ 2 - Real.exp (L * I.t j) ^ 2 < 0 := by
    intro hs
    have he := Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left (I.hst j) hL)
    have hss : s = I.s j := by simp [s, hs]
    rw [hss]
    exact sub_neg.mpr ((sq_lt_sq₀ (Real.exp_pos _).le (Real.exp_pos _).le).mpr he)
  have hpos : side j = true → 0 < Real.exp (L * s) ^ 2 - Real.exp (L * I.t j) ^ 2 := by
    intro hs
    have he := Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left (I.hts j) hL)
    have hss : s = I.s j + 1 := by simp [s, hs]
    rw [hss]
    exact sub_pos.mpr ((sq_lt_sq₀ (Real.exp_pos _).le (Real.exp_pos _).le).mpr he)
  cases hsign : side j <;> cases hbank : (I.q j).val.2
  · have hpr : p.re < 0 := by simpa [hbank, inwardSign] using hr
    have h := mul_pos_of_neg_of_neg (hneg hsign) hpr
    have ho : 0 < orientation G.hexagon := (mul_pos_iff_of_pos_right h).mp hD
    rw [if_pos ho]
  · have hpr : 0 < p.re := by simpa [hbank, inwardSign] using hr
    have h := mul_neg_of_neg_of_pos (hneg hsign) hpr
    have hn : orientation G.hexagon < 0 := by
      rcases mul_pos_iff.mp hD with ho | ho
      · exact (lt_asymm ho.2 h).elim
      · exact ho.1
    rw [if_neg (not_lt.mpr hn.le)] <;> rfl
  · have hpr : p.re < 0 := by simpa [hbank, inwardSign] using hr
    have h := mul_neg_of_pos_of_neg (hpos hsign) hpr
    have hn : orientation G.hexagon < 0 := by
      rcases mul_pos_iff.mp hD with ho | ho
      · exact (lt_asymm ho.2 h).elim
      · exact ho.1
    rw [if_neg (not_lt.mpr hn.le)] <;> rfl
  · have hpr : 0 < p.re := by simpa [hbank, inwardSign] using hr
    have h := mul_pos (hpos hsign) hpr
    have ho : 0 < orientation G.hexagon := (mul_pos_iff_of_pos_right h).mp hD
    rw [if_pos ho]

/-- Put the positively oriented chamber on the first model sheet. -/
def firstSheet (P : CutPants I) : Bool := if 0 < orientation P.G₀.hexagon then false else true

theorem sheet_direction (P : CutPants I) (j : Fin 3) (c : Bool) :
    (if sheet (firstSheet P) c then P.side₁ j else P.side₀ j) =
      sheet c (I.q j).val.2 := by
  have h := cuff_direction P.G₀ j
  have hc := P.complementary j
  by_cases ho : 0 < orientation P.G₀.hexagon <;>
    cases h₀ : P.side₀ j <;> cases h₁ : P.side₁ j <;> cases c <;>
    simp_all [firstSheet, sheet]

end Bolza.ThetaFamily.Dumbbell.RealizeCuffOrientation
