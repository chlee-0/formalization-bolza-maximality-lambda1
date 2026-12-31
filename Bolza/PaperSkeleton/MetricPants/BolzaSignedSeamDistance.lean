/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.HighSystolePartnerHexagonLength
import Bolza.HighSystolePartnerHexagonPants
import Bolza.ThetaFamily.Dumbbell.RealizeCutBoundary
import Bolza.HyperbolicPants.Segments
import Bolza.ThinPartCellRadial
import Bolza.PaperSkeleton.MetricPants.BolzaSeamWidth
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! Distance between signed cuff banks in the closed development
of one equilateral Bolza pair of pants. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.MetricPants.BolzaSignedSeamDistance

open Set Model Theta
open HyperbolicPolygons.Hexagon HyperbolicPolygons.Uniqueness
open HyperbolicPants.Gluing
open ActualCutInputs (CutInputs)
open ActualHexagonsClosure (ClosedPiece project)
open CutArcLift (signedBoundary)
open LiftedSides (piece)
open ThetaFamily.CuffCircle (cuffParam)
open ThetaFamily.Dumbbell.RealizeCutPants (CutPants)
open ThetaFamily.Dumbbell.RealizeCutBoundary (cut_cuff_image)
open HighSystolePartnerHexagonTiles (toPants)
open ThinPartNativeHalfspaces (pathPoint coordinates coordinates_pathPoint coordinates_continuous)
open scoped UpperHalfPlane

variable {X : GenusTwo} {l : Lengths} {D : PantsDecomposition X l}
variable {b : Bool} {I : CutInputs D b}

/-- Joint continuity of the actual segment interpolation, including endpoints. -/
private theorem continuous_pathPoint_family {T : Type*} [TopologicalSpace T]
    {p q : T → ℍ} {s : T → unitInterval}
    (hp : Continuous p) (hq : Continuous q) (hs : Continuous s) :
    Continuous (fun x => pathPoint (p x) (q x) (s x)) := by
  let f (x : T) := pathPoint (p x) (q x) (s x)
  let R := ThinPartCellRadial.coordinateHomeomorph
  have ht : Continuous (fun x => (s x : ℝ)) := continuous_subtypeVal.comp hs
  have hc : Continuous (fun x => coordinates (f x)) := by
    simp only [f, coordinates_pathPoint]
    exact ((continuous_const.sub ht).smul (coordinates_continuous.comp hp)).add
      (ht.smul (coordinates_continuous.comp hq))
  have hR : Continuous (fun x => R (f x)) := hc.subtype_mk _
  exact (R.symm.continuous.comp hR).congr (fun x => R.symm_apply_apply (f x))

private theorem closed_segment (u v : ClosedPiece D b I.z) (t : unitInterval) :
    pathPoint u.val v.val t ∈ closure (piece X.val (D.side b) I.z) := by
  let U := piece X.val (D.side b) I.z
  let F : ℍ × ℍ → ℍ := fun w => pathPoint w.1 w.2 t
  have hc : Continuous F :=
    continuous_pathPoint_family
      continuous_fst continuous_snd continuous_const
  have hs : U ×ˢ U ⊆ F ⁻¹' closure U := fun w hw =>
    subset_closure (LiftedPieceConvex.pathPoint_mem_piece I.A b I.z I.hz hw.1 hw.2 t)
  have hcl := closure_minimal hs (isClosed_closure.preimage hc)
  rw [closure_prod_eq] at hcl
  exact hcl (show (u.val, v.val) ∈ closure U ×ˢ closure U from ⟨u.property, v.property⟩)

/-- The pants metric is bounded above by the native distance
between two points in the same closed development. -/
theorem model_dist_le (P : CutPants I) (u v : ClosedPiece D b I.z) :
    dist (toPants P u) (toPants P v) ≤ dist u.val v.val := by
  obtain ⟨f, h₀, h₁, hins, hdist⟩ := HyperbolicPants.Segments.exists_segment u.val v.val
  have hf : Continuous f := by
    apply (LipschitzWith.of_dist_le_mul (K := ⟨dist u.val v.val, dist_nonneg⟩) ?_).continuous
    intro s t
    rw [hdist]
    exact le_rfl
  have hclosed (t : unitInterval) : f t ∈ closure (piece X.val (D.side b) I.z) := by
    have ht := hins t
    rw [ThinPartFanMeasure.spoke_eq_range] at ht
    obtain ⟨s, hs⟩ := ht
    exact hs ▸ closed_segment (I := I) u v s
  let F : C(unitInterval, ClosedPiece D b I.z) :=
    ⟨fun t => ⟨f t, hclosed t⟩, hf.subtype_mk _⟩
  have hF₀ : F 0 = u := Subtype.ext h₀
  have hF₁ : F 1 = v := Subtype.ext h₁
  have h := HighSystolePartnerHexagonLength.pants_dist_le_segment P F _ hdist
  simpa only [hF₀, hF₁] using h

private theorem model_cuff (P : CutPants I) (i : Fin 3) (u : ClosedPiece D b I.z)
    (hu : project D b I.z u ∈ signedBoundary I.hz (I.q i)) :
    toPants P u ∈ range (cuffParam P.G₀.hexagon i) := by
  rw [← cut_cuff_image P i] at hu
  obtain ⟨p, hp, he⟩ := hu
  change P.equiv.symm (project D b I.z u) ∈ _
  rwa [← he, P.equiv.symm_apply_apply]

private theorem seam_cosh_eq (H : RightAngledHexagon)
    (hLength : ∀ i, H.length (cuffIndex i) = BolzaFN.a) (i : Fin 3) :
    Real.cosh (H.length (seamIndex i)) = BolzaFN.D := by
  have h := hexagon_cosine (rotate H (cuffIndex i))
  have h₂ : cuffIndex i + 2 = cuffIndex (i + 1) := by fin_cases i <;> decide +kernel
  have h₄ : cuffIndex i + 4 = cuffIndex (i + 2) := by fin_cases i <;> decide +kernel
  simp only [rotate_length, add_zero, h₂, h₄, hLength] at h
  apply BolzaFN.seam_of_hexagon
  change Real.cosh (H.length (cuffIndex i + 1)) * Real.sinh BolzaFN.a ^ 2 =
    Real.cosh BolzaFN.a + Real.cosh BolzaFN.a * Real.cosh BolzaFN.a
  nlinarith only [h]

/-- Distinct banks in the equilateral cut have native distance
strictly greater than twice the reference collar width. -/
theorem distinct_banks_separated (P : CutPants I)
    (hLength : ∀ k, l.val k = WPLeaf.bolzaLength)
    {i j : Fin 3} (hij : i ≠ j) (u v : ClosedPiece D b I.z)
    (hu : project D b I.z u ∈ signedBoundary I.hz (I.q i))
    (hv : project D b I.z v ∈ signedBoundary I.hz (I.q j)) :
    2 * (9 / 16 : ℝ) < dist u.val v.val := by
  have hHalf (k : Fin 3) : P.G₀.hexagon.length (cuffIndex k) = BolzaFN.a := by
    rw [P.length₀, hLength, BolzaFN.length_eq]
    ring
  have hWide (k : Fin 3) : 2 * (9 / 16 : ℝ) < P.G₀.hexagon.length (seamIndex k) :=
    BolzaSeamWidth.two_width_lt (P.G₀.hexagon.length_pos _).le (seam_cosh_eq _ hHalf k)
  have horder : ∀ i j : Fin 3, i ≠ j → j = i + 1 ∨ i = j + 1 := by decide +kernel
  rcases horder i j hij with rfl | rfl
  · apply (hWide i).trans_le
    simpa only [rotate_length, seamIndex] using
      (HighSystolePartnerHexagonPants.seam_le_dist_cuffs _ i
        (model_cuff P i u hu) (model_cuff P (i + 1) v hv)).trans (model_dist_le P u v)
  · rw [dist_comm]
    apply (hWide j).trans_le
    simpa only [rotate_length, seamIndex] using
      (HighSystolePartnerHexagonPants.seam_le_dist_cuffs _ j
        (model_cuff P j v hv) (model_cuff P (j + 1) u hu)).trans (model_dist_le P v u)

end Bolza.PaperSkeleton.MetricPants.BolzaSignedSeamDistance

#print axioms Bolza.PaperSkeleton.MetricPants.BolzaSignedSeamDistance.model_dist_le
#print axioms Bolza.PaperSkeleton.MetricPants.BolzaSignedSeamDistance.distinct_banks_separated
