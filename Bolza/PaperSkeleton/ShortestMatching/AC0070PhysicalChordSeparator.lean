/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.ShortestMatching.AC0070PhysicalChordDistances
import Bolza.PaperSkeleton.ShortestMatching.AC0070PhysicalChordFoldPoints
import Bolza.PaperSkeleton.ShortestMatching.AC0070PhysicalChordSeamInput
import Bolza.PaperSkeleton.ShortestMatching.AC0070PhysicalChordSlit
import Bolza.PaperSkeleton.ShortestMatching.AC0070PhysicalChordWord
import Bolza.PaperSkeleton.ShortestMatching.AC0070PhysicalChord
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! Assemble the separator on the same three developed fold lifts
for the case in which the outgoing fold is on the first hexagon. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.ShortestMatching.AC0070PhysicalChordSeparator

open Set Model Theta
open scoped UpperHalfPlane
open BersDraft.Hyperelliptic BersDraft.HyperellipticQuotientBasic
open BersDraft.HyperellipticQuotientBranchArc (BranchArc project_mem_branch_values)
open BersDraft.HyperellipticQuotientBranchChart (exists_branch_chart)
open BersDraft.HyperellipticQuotientBranchProjection (projectCover)
open BersDraft.HyperellipticQuotientG4ConstructContact (reverseBranchArc reverseBranchArc_range)
open BersDraft.HyperellipticQuotientThetaSwapModel (thetaHyperelliptic)
open BersDraft.HyperellipticQuotientSphereThetaFibers (pantMap)
open HyperbolicPolygons.Hexagon
open HyperbolicPants.Gluing HyperbolicPants.CuffPath
open ThetaFamily.CuffCircle
open ThetaFamily.DoubleDecomposition.CuffCurve (closedDoubleCuff)
open ThetaFamily.OrbitSurface.ConcreteAtlas (thetaHexagon)
open ThetaFamily.Reflection (reflect)
open ThetaFamily.Symmetry.ClosedDoubleFamily (closedDoubleFamily)
open MatchedPants (Slits slitLengths)
open SeamPathDistance (foldAddress)
open PeakTriple.SpokeDevelop (Edge castArc)
open PeakTriple.SpokeEdgeReversed (reverse_edge)
open AC0070PhysicalChordClearance (StrictSpokeScore)
open AC0070PhysicalChordSeamInput (SeamCrossing ArclengthLine)
open AC0070PhysicalChordDistances
open AC0070PhysicalChordSlit

private theorem fixed_of_edge_start {X : GenusTwo} {h : Hyperelliptic X}
    {x y : Space h} {α : BranchArc h x y} {o b : ℍ} (E : Edge α o b) :
    X.val.projection o ∈ fixedPoints h := by
  have he := E.projects 0
  change projectCover h (E.line (α.length * 0)) = α.path 0 at he
  rw [mul_zero, E.start] at he
  apply (project_mem_branch_values h _).mp
  change projectCover h o ∈ project h '' fixedPoints h
  rw [he]
  exact (α.branch_iff 0).mpr (Or.inl rfl)

private theorem fixed_of_edge_finish {X : GenusTwo} {h : Hyperelliptic X}
    {x y : Space h} {α : BranchArc h x y} {o b : ℍ} (E : Edge α o b) :
    X.val.projection b ∈ fixedPoints h :=
  fixed_of_edge_start (reverse_edge E)

/-- The developed chord and the actual adjacent slit use one common
lift. Their word gives the literal 7.537 comparison for the outgoing
fold in the first hexagon. No quotient endpoint distances are used
in the exact three-point computation. -/
theorem separating_test_first_bank_of_upstream {X : GenusTwo} {h : Hyperelliptic X}
    {t : Triple} {ends : Fin 3 × Fin 2 ≃ ↥(fixedPoints h)}
    (S : StrictSpokeScore) (crossing : SeamCrossing) (arclength : ArclengthLine)
    (slits : Slits h ends)
    (E : @IsometryEquiv X.val.carrier (closedDoubleFamily (slitLengths slits) t).val.carrier
      (intrinsicPseudoMetric X.val) (intrinsicPseudoMetric (closedDoubleFamily (slitLengths slits) t).val))
    (Q : Space h ≃ₜ Space (thetaHyperelliptic (slitLengths slits) t))
    (hConj : ∀ x, E (h.ι x) = (thetaHyperelliptic (slitLengths slits) t).ι (E x))
    (hSquare : ∀ x, Q (project h x) = project (thetaHyperelliptic (slitLengths slits) t) (E x))
    (hTrace : ∀ j, Q '' range (slits j).path =
      project (thetaHyperelliptic (slitLengths slits) t) ''
        range (closedDoubleCuff (slitLengths slits) t j).path)
    (hlevel : KYGlobal.ShortestMatching.level ≤ lambda1 X.val)
    (i : Fin 3) (x y : ℝ) (hx : x ≤ 0)
    (ht₀ : ((2 * x : ℝ) : AddCircle (period (thetaHexagon (slitLengths slits)) i)) =
      (t i : AddCircle (period (thetaHexagon (slitLengths slits)) i)))
    (ht₁ : ((2 * y : ℝ) : AddCircle (period (thetaHexagon (slitLengths slits)) (i + 1))) =
      (t (i + 1) : AddCircle (period (thetaHexagon (slitLengths slits)) (i + 1)))) :
    let H := thetaHexagon (slitLengths slits)
    let ai := H.length (cuffIndex i)
    let aj := H.length (cuffIndex (i + 1))
    let ak := H.length (cuffIndex (i + 2))
    |x| ≤ ai / 2 → |y| ≤ aj / 2 →
    Real.cosh ((7537 / 1000 : ℝ) / 4) ^ 2 * Real.sinh ai ^ 2 <
      KYGlobal.FoldWord.disc (Real.cosh ai) (Real.cosh aj) (Real.cosh ak) * Real.cosh x ^ 2 := by
  let l := slitLengths slits
  let H := thetaHexagon l
  let j := i + 1
  let ai := H.length (cuffIndex i)
  let aj := H.length (cuffIndex j)
  let ak := H.length (cuffIndex (i + 2))
  change |x| ≤ ai / 2 → |y| ≤ aj / 2 → _
  intro hxcap hycap
  obtain ⟨v, hv, hpFold⟩ := (AC0070PhysicalChordFoldPoints.outgoing_near_fold_banks H i x hxcap).1 hx
  obtain ⟨u, far, hqFold, _⟩ := AC0070PhysicalChordFoldPoints.exists_incoming_fold_pair H j y hycap
  let p := half H i v
  let q := half H j u
  let z := half H j (unitInterval.symm u)
  let R := reflect (H.line (seamIndex i))
  obtain ⟨w, hw, hline, _⟩ := crossing H i p q
  obtain ⟨F, hF, h₀, h₁, _⟩ := arclength p.val (R q.val)
  have hL : 0 < dist p.val (R q.val) :=
    dist_pos.mpr (AC0070PhysicalChordSeamInput.reflected_cuff_endpoint_ne H i p q
      (half_mem_side H i v) (half_mem_side H j u))
  obtain ⟨M, _, k, β, _, hβk, _, ⟨D⟩, _, hcross, hM₀, hM₁⟩ :=
    AC0070PhysicalChord.exists_marked_branch_chord_of_upstream S slits E Q hConj hSquare hTrace
      i p q (half_mem_side _ _ _) (half_mem_side _ _ _) x y false far ht₀ ht₁
      hpFold hqFold F hF hL h₀ h₁ hw hline
  obtain ⟨G, hG, hpoints, hmark⟩ := exists_marked_incoming_axis Q i M hM₀ hM₁
  have ho : G (-(aj * (u : ℝ))) = M (R q.val) := (hpoints u).2
  have hb : G (aj * (unitInterval.symm u : ℝ)) = M z.val := (hpoints _).1
  have αtrace : Q '' range (slits j).path = pantMap l t '' range (cuffParam H j) :=
    (hTrace j).trans (AC0070PhysicalChord.projected_cuff_image l t j).symm
  have hl : (slits j).length = aj := by
    change (slits j).length = H.length (cuffIndex j)
    rw [show H.length (cuffIndex j) = l.val j / 2 from
      HyperbolicPants.Lengths.hexagon_length l.val l.property j]
    change (slits j).length = 2 * (slits j).length / 2
    ring
  have hstart : projectCover h (G (-(aj * (u : ℝ)))) = project h (ends (j, 0)).val ∨
      projectCover h (G (-(aj * (u : ℝ)))) = project h (ends (j, 1)).val := by
    rw [ho, hβk]
    fin_cases k
    · exact Or.inl rfl
    · exact Or.inr rfl
  obtain ⟨_, α, hα, ⟨Dα⟩⟩ := exists_oriented_slit_edge_of_marked_incoming_axis Q
    (ends (j, 0)).property (ends (j, 1)).property (slits j) i u αtrace G hG hmark hstart hl
  have Eα : Edge α (M (R q.val)) (M z.val) := by
    exact ⟨Dα.line, Dα.unit_speed, Dα.start.trans ho, Dα.finish.trans hb, Dα.projects⟩
  have hproj : projectCover h (M (R q.val)) = project h (X.val.projection (M (R q.val))) := rfl
  let Aα := castArc α (hproj.symm.trans (congrArg (projectCover h) ho.symm)) (Eq.refl _)
  let Aβ := castArc (reverseBranchArc β) hproj.symm (Eq.refl _)
  let Fα : Edge Aα (M (R q.val)) (M z.val) :=
    ⟨Eα.line, Eα.unit_speed, Eα.start, Eα.finish, Eα.projects⟩
  let Dβ := reverse_edge D
  let Fβ : Edge Aβ (M (R q.val)) (M p.val) :=
    ⟨Dβ.line, Dβ.unit_speed, Dβ.start, Dβ.finish, Dβ.projects⟩
  have hmeet : range Aα.path ∩ range Aβ.path = {project h (X.val.projection (M (R q.val)))} := by
    change range α.path ∩ range (reverseBranchArc β).path = _
    rw [reverseBranchArc_range, hα, inter_comm, hcross, ← hβk]
    rfl
  obtain ⟨O⟩ := exists_branch_chart h _ (fixed_of_edge_start Fα)
  obtain ⟨A⟩ := exists_branch_chart h _ (fixed_of_edge_finish Fβ)
  obtain ⟨B⟩ := exists_branch_chart h _ (fixed_of_edge_finish Fα)
  let r := -dist (start H j).val q.val
  let r' := dist (start H j).val z.val
  have hd := exact_three_cosh H i M p q z
    (half_mem_side H i v) (half_mem_side H j u) (half_mem_side H j (unitInterval.symm u))
  have hbo : Real.cosh (dist (M z.val) (M (R q.val))) = Real.cosh aj := by
    rw [M.dist_eq]
    exact cosh_dist_complementary_cuff_points H i u
  have hr : Real.cosh (r - r') = Real.cosh aj := hd.1.symm.trans hbo
  have hpdist : -dist (finish H i).val p.val = x := by
    change -dist (finish H i) (half H i v) = x
    have hfinish : dist (finish H i) (half H i v) =
        dist (half H i 1) (half H i v) :=
      congrArg (fun p : Piece H => dist p (half H i v)) (half H i).target.symm
    rw [hfinish, half_dist]
    change -(ai * |1 - (v : ℝ)|) = x
    rw [abs_of_nonneg (sub_nonneg.mpr v.property.2), mul_sub, mul_one, hv]
    ring
  dsimp only at hd
  rw [hpdist, cosh_cyclic_seam] at hd
  exact AC0070PhysicalChordWord.separating_test_7537_of_developed_chord
    (fixed_of_edge_start Fα) Fα Fβ hmeet O A B hlevel (H.length_pos _) (H.length_pos _)
    hr hbo hd.2.1 hd.2.2

end Bolza.PaperSkeleton.ShortestMatching.AC0070PhysicalChordSeparator
