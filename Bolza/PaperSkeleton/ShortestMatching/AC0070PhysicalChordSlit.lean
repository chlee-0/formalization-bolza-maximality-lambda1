/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientSphereThetaFibers
import Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientArcLift
import Bolza.PaperSkeleton.BersDraft.HighSystoleGeometryFig14ChordEdge
import Bolza.ThetaFamily.DoubleAtlasCuffFoot
import Bolza.PeakTriple.SpokeEdgeReversed
import Mathlib.Tactic.Ring

/-! The original slit on the incoming cuff develops between the two
complementary fold lifts in the same seam development as the chord. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.ShortestMatching.AC0070PhysicalChordSlit

open Set Model Theta
open scoped UpperHalfPlane
open BersDraft.Hyperelliptic BersDraft.HyperellipticQuotientBasic
open BersDraft.HyperellipticQuotientBranchArc (BranchArc)
open BersDraft.HyperellipticQuotientBranchProjection (projectCover)
open BersDraft.HyperellipticQuotientThetaSwapModel (thetaHyperelliptic)
open BersDraft.HyperellipticQuotientSphereThetaFibers (pantMap)
open BersDraft.HyperellipticQuotientArcLift (lift_branchArc)
open BersDraft.HighSystoleGeometryFig14ChordEdge (edge_of_cuff_chord)
open BersDraft.HyperellipticQuotientG4ConstructContact (reverseBranchArc reverseBranchArc_range)
open HyperbolicPolygons.Hexagon
open HyperbolicPants.Gluing HyperbolicPants.CuffPath
open ThetaFamily.CuffCircle
open ThetaFamily.DoubleAtlasCuffArclength (half_cuff_axis cuffParam_left_half)
open ThetaFamily.DoubleAtlasCuffFoot (reflect_start_half cuffParam_negative_half)
open ThetaFamily.OrbitSurface.ConcreteAtlas (thetaHexagon)
open ThetaFamily.Reflection (reflect)
open PeakTraceLemmasLineChord (chord_eq_line_segment)
open PeakTriple.SpokeDevelop (Edge)
open ThinPartNativeHalfspaces (pathPoint)

private theorem preceding_index (i : Fin 3) : (i + 1) - 1 = i := add_sub_cancel_right i 1

/-- The entire unfolded incoming half-cuff has the prescribed quotient
marking, with arclength from the selected seam foot on both banks. -/
theorem exists_marked_incoming_axis {X : GenusTwo} {h : Hyperelliptic X}
    {l : Lengths} {t : Triple} (Q : Space h ≃ₜ Space (thetaHyperelliptic l t))
    (i : Fin 3) (M : ℍ ≃ᵢ ℍ)
    (hM₀ : ∀ p : Piece (thetaHexagon l),
      Q (projectCover h (M p.val)) = pantMap l t (left (thetaHexagon l) p))
    (hM₁ : ∀ p : Piece (thetaHexagon l),
      Q (projectCover h (M (reflect ((thetaHexagon l).line (seamIndex i)) p.val))) =
        pantMap l t (right (thetaHexagon l) p)) :
    let H := thetaHexagon l
    let j := i + 1
    let a := H.length (cuffIndex j)
    ∃ G : ℝ → ℍ, Isometry G ∧
      (∀ u : unitInterval,
        G (a * (u : ℝ)) = M (half H j u).val ∧
        G (-(a * (u : ℝ))) = M (reflect (H.line (seamIndex i)) (half H j u).val)) ∧
      ∀ s ∈ Icc (-a) a,
        Q (projectCover h (G s)) = pantMap l t (cuffParam H j (s : AddCircle (period H j))) := by
  let H := thetaHexagon l
  let j := i + 1
  let a := H.length (cuffIndex j)
  have ha : 0 < a := H.length_pos _
  obtain ⟨F, hF, haxis, hpos⟩ := half_cuff_axis H j
  have hneg (u : unitInterval) :
      F (-(a * (u : ℝ))) = reflect (H.line (seamIndex i)) (half H j u).val := by
    have he := (reflect_start_half H j F hF haxis hpos u).symm
    simpa only [j, preceding_index] using he
  refine ⟨M ∘ F, M.isometry.comp hF, fun u => ⟨congrArg M (hpos u), congrArg M (hneg u)⟩, ?_⟩
  intro s hs
  change Q (projectCover h (M (F s))) = pantMap l t (cuffParam H j (s : AddCircle (period H j)))
  by_cases hsign : 0 ≤ s
  · let u : unitInterval := ⟨s / a, div_nonneg hsign ha.le, (div_le_one ha).mpr hs.2⟩
    have hu : a * (u : ℝ) = s := by
      change a * (s / a) = s
      rw [mul_comm, div_mul_cancel₀ _ ha.ne']
    calc
      Q (projectCover h (M (F s))) =
          Q (projectCover h (M (half H j u).val)) := by rw [← hu, hpos]
      _ = pantMap l t (left H (half H j u)) := hM₀ _
      _ = pantMap l t (cuffParam H j (s : AddCircle (period H j))) := by
        rw [← hu, cuffParam_left_half]
  · let u : unitInterval := ⟨-s / a, div_nonneg (neg_nonneg.mpr (le_of_not_ge hsign)) ha.le,
      (div_le_one ha).mpr (by simpa only [neg_neg] using neg_le_neg hs.1)⟩
    have hu : -(a * (u : ℝ)) = s := by
      change -(a * (-s / a)) = s
      rw [mul_comm, div_mul_cancel₀ _ ha.ne', neg_neg]
    calc
      Q (projectCover h (M (F s))) =
          Q (projectCover h (M (reflect (H.line (seamIndex i)) (half H j u).val))) := by
        rw [← hu, hneg]
      _ = pantMap l t (right H (half H j u)) := hM₁ _
      _ = pantMap l t (cuffParam H j (s : AddCircle (period H j))) := by
        rw [← hu, cuffParam_negative_half]

private theorem projection_of_fixed_value {X : GenusTwo} {h : Hyperelliptic X}
    {o : ℍ} {x : X.val.carrier} (hx : x ∈ fixedPoints h)
    (ho : projectCover h o = project h x) : X.val.projection o = x :=
  ((project_eq h x (X.val.projection o)).mp ho.symm).elim id (fun he => he.trans hx)

/-- Develop the supplied marked slit from the reflected bank to the
original bank, at exactly the two complementary fold parameters. -/
theorem slit_edge_of_marked_incoming_axis {X : GenusTwo} {h : Hyperelliptic X}
    {l : Lengths} {t : Triple} (Q : Space h ≃ₜ Space (thetaHyperelliptic l t))
    {x y : X.val.carrier} (hx : x ∈ fixedPoints h) (hy : y ∈ fixedPoints h)
    (α : BranchArc h (project h x) (project h y)) (i : Fin 3) (u : unitInterval)
    (htrace : Q '' range α.path = pantMap l t '' range (cuffParam (thetaHexagon l) (i + 1)))
    (G : ℝ → ℍ) (hG : Isometry G) :
    let H := thetaHexagon l
    let j := i + 1
    let a := H.length (cuffIndex j)
    let o := G (-(a * (u : ℝ)))
    let b := G (a * (unitInterval.symm u : ℝ))
    (∀ s ∈ Icc (-a) a,
      Q (projectCover h (G s)) = pantMap l t (cuffParam H j (s : AddCircle (period H j)))) →
    projectCover h o = project h x → α.length = a → Nonempty (Edge α o b) := by
  let H := thetaHexagon l
  let j := i + 1
  let a := H.length (cuffIndex j)
  let s := -(a * (u : ℝ))
  let r := a * (unitInterval.symm u : ℝ)
  show (∀ v ∈ Icc (-a) a,
      Q (projectCover h (G v)) = pantMap l t (cuffParam H j (v : AddCircle (period H j)))) →
    projectCover h (G s) = project h x → α.length = a → Nonempty (Edge α (G s) (G r))
  intro hmark hstart hlen
  have ha : 0 < a := H.length_pos _
  have hs : -a ≤ s := neg_le_neg (mul_le_of_le_one_right ha.le u.property.2)
  have hr : r ≤ a := mul_le_of_le_one_right ha.le (unitInterval.symm u).property.2
  have hsr : s ≤ r := (neg_nonpos.mpr (mul_nonneg ha.le u.property.1)).trans
    (mul_nonneg ha.le (unitInterval.symm u).property.1)
  obtain ⟨c, hc, _, _, _⟩ := lift_branchArc h α
  have hsub : range (pathPoint (G s) (G r)) ⊆ X.val.projection ⁻¹' range c.path := by
    rw [chord_eq_line_segment G hG hsr]
    rintro _ ⟨v, hv, rfl⟩
    change X.val.projection (G v) ∈ range c.path
    rw [hc]
    change projectCover h (G v) ∈ range α.path
    have hmem : Q (projectCover h (G v)) ∈ Q '' range α.path := by
      rw [htrace, hmark v ⟨hs.trans hv.1, hv.2.trans hr⟩]
      exact mem_image_of_mem _ (mem_range_self _)
    obtain ⟨z, hz, he⟩ := hmem
    exact Q.injective he ▸ hz
  have hd : dist (G s) (G r) = α.length := by
    rw [hG.dist_eq, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hsr), neg_sub, hlen]
    change a * (unitInterval.symm u : ℝ) - -(a * (u : ℝ)) = a
    rw [unitInterval.coe_symm_eq]
    ring
  exact edge_of_cuff_chord α hx hy c hc.symm (projection_of_fixed_value hx hstart) hsub hd

/-- Use the stored slit orientation or its reversal according to
the actual incoming fold label. The path range is unchanged. -/
theorem exists_oriented_slit_edge_of_marked_incoming_axis {X : GenusTwo} {h : Hyperelliptic X}
    {l : Lengths} {t : Triple} (Q : Space h ≃ₜ Space (thetaHyperelliptic l t))
    {x y : X.val.carrier} (hx : x ∈ fixedPoints h) (hy : y ∈ fixedPoints h)
    (α : BranchArc h (project h x) (project h y)) (i : Fin 3) (u : unitInterval)
    (htrace : Q '' range α.path = pantMap l t '' range (cuffParam (thetaHexagon l) (i + 1)))
    (G : ℝ → ℍ) (hG : Isometry G) :
    let H := thetaHexagon l
    let j := i + 1
    let a := H.length (cuffIndex j)
    let o := G (-(a * (u : ℝ)))
    let b := G (a * (unitInterval.symm u : ℝ))
    (∀ s ∈ Icc (-a) a,
      Q (projectCover h (G s)) = pantMap l t (cuffParam H j (s : AddCircle (period H j)))) →
    (projectCover h o = project h x ∨ projectCover h o = project h y) →
    α.length = a →
    ∃ (v : Space h) (β : BranchArc h (projectCover h o) v),
      range β.path = range α.path ∧ Nonempty (Edge β o b) := by
  dsimp only
  intro hmark hstart hlen
  rcases hstart with h | h
  · obtain ⟨E⟩ := slit_edge_of_marked_incoming_axis Q hx hy α i u htrace G hG hmark h hlen
    refine ⟨_, PeakTriple.SpokeDevelop.castArc α h rfl, rfl, ?_⟩
    exact ⟨⟨E.line, E.unit_speed, E.start, E.finish, E.projects⟩⟩
  · have hrev : Q '' range (reverseBranchArc α).path =
        pantMap l t '' range (cuffParam (thetaHexagon l) (i + 1)) := by
      rw [reverseBranchArc_range]
      exact htrace
    obtain ⟨E⟩ := slit_edge_of_marked_incoming_axis Q hy hx (reverseBranchArc α) i u hrev
      G hG hmark h hlen
    refine ⟨_, PeakTriple.SpokeDevelop.castArc (reverseBranchArc α) h rfl, reverseBranchArc_range α, ?_⟩
    exact ⟨⟨E.line, E.unit_speed, E.start, E.finish, E.projects⟩⟩

end Bolza.PaperSkeleton.ShortestMatching.AC0070PhysicalChordSlit
