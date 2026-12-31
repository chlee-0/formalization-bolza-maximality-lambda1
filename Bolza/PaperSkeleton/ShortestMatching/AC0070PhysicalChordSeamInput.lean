/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.ShortestMatching.AC0070PhysicalChordSewn

/-! Adapter for the exact crossing and arclength declarations.
They are parameters on the original base. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.ShortestMatching.AC0070PhysicalChordSeamInput

open Set
open scoped UpperHalfPlane
open HyperbolicPolygons.Hexagon HyperbolicPolygons.Coordinates HyperbolicPolygons.Lines
open HyperbolicPants.Gluing HyperbolicPants.HexagonFaces
open ThetaFamily.CuffCircle ThetaFamily.DoubleCuffCoverage ThetaFamily.DoubleCuffs
open ThetaFamily.Reflection (reflect)
open ThetaFamily.ReflectionNormal (coord_reflect)
open ThinPartFanMeasure (spoke)
open AC0070PhysicalChordClearance (StrictSpokeScore)
open AC0070PhysicalChordSewn (exists_sewn_path_of_upstream)

/-- The statement of DevelopedSeam.exists_spoke_crossing_seam_side. -/
def SeamCrossing : Prop :=
  ∀ (H : RightAngledHexagon) (i : Fin 3) (p q : Piece H),
    ∃ w ∈ H.side (seamIndex i),
      w ∈ spoke p.val (reflect (H.line (seamIndex i)) q.val) ∧
      dist p.val w + dist w (reflect (H.line (seamIndex i)) q.val) =
        dist p.val (reflect (H.line (seamIndex i)) q.val)

/-- The statement of DevelopedSeam.exists_arclength_line. -/
def ArclengthLine : Prop :=
  ∀ p q : ℍ, ∃ F : ℝ → ℍ, Isometry F ∧ F 0 = p ∧ F (dist p q) = q ∧
    ∀ u : unitInterval, F (dist p q * u) ∈ spoke p q

/-- Adjacent cuff points remain distinct after the seam reflection. -/
theorem reflected_cuff_endpoint_ne (H : RightAngledHexagon) (i : Fin 3)
    (p q : Piece H) (hp : p.val ∈ H.side (cuffIndex i))
    (hq : q.val ∈ H.side (cuffIndex (i + 1))) :
    p.val ≠ reflect (H.line (seamIndex i)) q.val := by
  let J := H.line (seamIndex i)
  let C := H.line (cuffIndex i)
  have hperp : C.Perpendicular J := H.right_angle (cuffIndex i)
  have hJ := coord_reflect J q.val
  have hform : form (coord (reflect J q.val)) C.outward = form (coord q.val) C.outward := by
    have hzero : form J.outward C.outward = 0 := (form_comm _ _).trans hperp
    rw [hJ, form_sub_left, form_smul_left, hzero, mul_zero, sub_zero]
  intro he
  have hpC : form (coord p.val) C.outward = 0 := H.side_subset_line _ hp
  rw [show p.val = reflect J q.val from he, hform] at hpC
  have hqC : q.val ∈ H.side (cuffIndex i) :=
    (mem_side_iff H _ _).mpr ⟨q.property, hpC⟩
  have hmem (k : Fin 3) (hk : q.val ∈ H.side (cuffIndex k)) :
      left H q ∈ range (cuffParam H k) := by
    rw [cuffParam_range, cuff_range_pieces]
    exact Or.inl ⟨q, hk, rfl⟩
  exact disjoint_left.mp (cuffParam_disjoint H (by fin_cases i <;> decide +kernel))
    (hmem i hqC) (hmem (i + 1) hq)

/-- Apply the verified seam statements to distinct cuff endpoints.
The returned path has the developed distance as its full parameter length. -/
theorem exists_sewn_developed_chord_of_upstream (S : StrictSpokeScore)
    (crossing : SeamCrossing) (arclength : ArclengthLine)
    (H : RightAngledHexagon) (i : Fin 3) (p q : Piece H)
    (hp : p.val ∈ H.side (cuffIndex i)) (hq : q.val ∈ H.side (cuffIndex (i + 1))) :
    let R := reflect (H.line (seamIndex i))
    let L := dist p.val (R q.val)
    ∃ (F : ℝ → ℍ) (s : ℝ) (c : Path (left H p) (right H q)),
      Isometry F ∧ F 0 = p.val ∧ F L = R q.val ∧ 0 < L ∧
      s ∈ Icc (0 : ℝ) L ∧ F s ∈ H.side (seamIndex i) ∧ Function.Injective c ∧
      (∀ u : unitInterval, u ≠ 0 → u ≠ 1 → ∀ k, c u ∉ range (cuffParam H k)) ∧
      ∀ u : unitInterval,
        (L * (u : ℝ) ≤ s → ∃ z : Piece H, z.val = F (L * u) ∧ c u = left H z) ∧
        (s < L * (u : ℝ) → ∃ z : Piece H, z.val = R (F (L * u)) ∧ c u = right H z) := by
  let R := reflect (H.line (seamIndex i))
  let L := dist p.val (R q.val)
  obtain ⟨w, hw, hspoke, _⟩ := crossing H i p q
  obtain ⟨F, hF, h₀, h₁, _⟩ := arclength p.val (R q.val)
  have hL : 0 < L := dist_pos.mpr (reflected_cuff_endpoint_ne H i p q hp hq)
  obtain ⟨s, c, hs, hsw, hc, hclear, hlegs⟩ :=
    exists_sewn_path_of_upstream S H i p q hp hq F hF hL h₀ h₁ hw hspoke
  exact ⟨F, s, c, hF, h₀, h₁, hL, hs, hsw.symm ▸ hw, hc, hclear, hlegs⟩

end Bolza.PaperSkeleton.ShortestMatching.AC0070PhysicalChordSeamInput
