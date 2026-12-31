/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.ShortestMatching.AC0070PhysicalChordLift
import Bolza.PaperSkeleton.ShortestMatching.AC0070PhysicalChordSewn
import Bolza.PaperSkeleton.ShortestMatching.PantChord
import Bolza.PeakTriple.SpokeDevelop
import Mathlib.Tactic.FinCases

/-!
The cross-seam chord on the marked theta double is part of the S42
argument. The cutoff is 7.537. The separator test uses the developed
seam and its exact distance formula.

The marking comes from the quotient square and deck conjugacy of the
ordered marked window. The arclength and seam contact here are those
of the specified developed line through the two chosen folds.
-/

noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.ShortestMatching.AC0070PhysicalChord

open Set Model Theta
open scoped UpperHalfPlane
open BersDraft.Hyperelliptic BersDraft.HyperellipticQuotientBasic
open BersDraft.HyperellipticQuotientBranchProjection (projectCover)
open BersDraft.HyperellipticQuotientBranchArc (BranchArc project_mem_branch_values)
open BersDraft.HyperellipticQuotientSphereThetaFibers (pantMap)
open BersDraft.HyperellipticQuotientThetaSwapModel (thetaHyperelliptic)
open HyperbolicPants.Gluing
open ThetaFamily.CuffCircle (cuffParam period)
open ThetaFamily.DoubleDecomposition.CuffCurve (closedDoubleCuff closedDoubleCuff_range)
open ThetaFamily.DoubleDecomposition.SewnSides (sewnCuff)
open ThetaFamily.OrbitSurface.ConcreteAtlas (thetaHexagon)
open ThetaFamily.OrbitSurface.ClosedDouble (closedDoubleHomeomorph closedDoubleSurface)
open ThetaFamily.Reflection (reflect)
open ThetaFamily.Symmetry.ClosedDoubleFamily (closedDoubleFamily)
open ThinPartFanMeasure (spoke)
open MatchedPants (Slits)
open SeamPathDistance (foldAddress physicalFold physicalFold_is_endpoint)
open PeakTriple.SpokeDevelop (Edge)

private theorem marking_branch_image {X : GenusTwo} {h : Hyperelliptic X}
    {l : Lengths} {t : Triple}
    (g : X.val.carrier ≃ (closedDoubleFamily l t).val.carrier)
    (Q : Space h ≃ₜ Space (thetaHyperelliptic l t))
    (hConj : ∀ x, g (h.ι x) = (thetaHyperelliptic l t).ι (g x))
    (hSquare : ∀ x, Q (project h x) = project (thetaHyperelliptic l t) (g x)) :
    Q '' (project h '' fixedPoints h) =
      project (thetaHyperelliptic l t) '' fixedPoints (thetaHyperelliptic l t) := by
  ext y
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    refine ⟨g x, ?_, (hSquare x).symm⟩
    change h.ι x = x at hx
    change (thetaHyperelliptic l t).ι (g x) = g x
    rw [← hConj, hx]
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨x, rfl⟩ := g.surjective y
    refine ⟨project h x, ⟨x, ?_, rfl⟩, hSquare x⟩
    change h.ι x = x
    apply g.injective
    exact (hConj x).trans hy

/-- The quotient image of a labelled model cuff is its image in the
original pant coordinates. -/
theorem projected_cuff_image (l : Lengths) (t : Triple) (i : Fin 3) :
    pantMap l t '' range (cuffParam (thetaHexagon l) i) =
      project (thetaHyperelliptic l t) '' range (closedDoubleCuff l t i).path := by
  let E := closedDoubleHomeomorph l t
  let q : (closedDoubleSurface l t).carrier → Space (thetaHyperelliptic l t) :=
    project (thetaHyperelliptic l t)
  have hCuff : E.symm '' sewnCuff (thetaHexagon l) t i =
      (range (closedDoubleCuff l t i).path : Set (closedDoubleSurface l t).carrier) :=
    (congrFun E.image_symm (sewnCuff (thetaHexagon l) t i)).trans
      (closedDoubleCuff_range l t i).symm
  calc
    pantMap l t '' range (cuffParam (thetaHexagon l) i) =
        q '' (E.symm '' sewnCuff (thetaHexagon l) t i) := by
      rw [sewnCuff, range_comp, image_image, image_image] <;> rfl
    _ = _ := congrArg (fun A : Set (closedDoubleSurface l t).carrier => q '' A) hCuff

/-- The sewn cross-seam path gives a developed branch arc whose endpoints
are folds of the same marked matching. Its quotient trace meets each
incident slit only at its selected fold. -/
theorem exists_marked_branch_chord_of_upstream {X : GenusTwo} {h : Hyperelliptic X}
    {l : Lengths} {t : Triple} {ends : Fin 3 × Fin 2 ≃ ↥(fixedPoints h)}
    (S : AC0070PhysicalChordClearance.StrictSpokeScore) (slits : Slits h ends)
    (E : @IsometryEquiv X.val.carrier (closedDoubleFamily l t).val.carrier
      (intrinsicPseudoMetric X.val) (intrinsicPseudoMetric (closedDoubleFamily l t).val))
    (Q : Space h ≃ₜ Space (thetaHyperelliptic l t))
    (hConj : ∀ x, E (h.ι x) = (thetaHyperelliptic l t).ι (E x))
    (hSquare : ∀ x, Q (project h x) = project (thetaHyperelliptic l t) (E x))
    (hTrace : ∀ i, Q '' range (slits i).path =
      project (thetaHyperelliptic l t) '' range (closedDoubleCuff l t i).path)
    (i : Fin 3) (p q : Piece (thetaHexagon l))
    (hp : p.val ∈ (thetaHexagon l).side (cuffIndex i))
    (hq : q.val ∈ (thetaHexagon l).side (cuffIndex (i + 1)))
    (r₀ r₁ : ℝ) (far₀ far₁ : Bool)
    (ht₀ : ((2 * r₀ : ℝ) : AddCircle (period (thetaHexagon l) i)) =
      (t i : AddCircle (period (thetaHexagon l) i)))
    (ht₁ : ((2 * r₁ : ℝ) : AddCircle (period (thetaHexagon l) (i + 1))) =
      (t (i + 1) : AddCircle (period (thetaHexagon l) (i + 1))))
    (hpFold : left (thetaHexagon l) p = cuffParam (thetaHexagon l) i
      (foldAddress (thetaHexagon l) i r₀ true far₀))
    (hqFold : right (thetaHexagon l) q = cuffParam (thetaHexagon l) (i + 1)
      (foldAddress (thetaHexagon l) (i + 1) r₁ false far₁))
    (F : ℝ → ℍ) (hF : Isometry F) {L : ℝ} (hL : 0 < L)
    (h₀ : F 0 = p.val) (h₁ : F L = reflect ((thetaHexagon l).line (seamIndex i)) q.val)
    {w : ℍ} (hw : w ∈ (thetaHexagon l).side (seamIndex i))
    (hline : w ∈ spoke p.val (reflect ((thetaHexagon l).line (seamIndex i)) q.val)) :
    ∃ (M : ℍ ≃ᵢ ℍ) (e f : Fin 2)
      (β : BranchArc h (projectCover h (M p.val))
        (projectCover h (M (reflect ((thetaHexagon l).line (seamIndex i)) q.val)))),
      projectCover h (M p.val) = project h (ends (i, e)).val ∧
      projectCover h (M (reflect ((thetaHexagon l).line (seamIndex i)) q.val)) =
        project h (ends (i + 1, f)).val ∧
      β.length = L ∧ Nonempty (Edge β (M p.val)
        (M (reflect ((thetaHexagon l).line (seamIndex i)) q.val))) ∧
      (range β.path ∩ range (slits i).path = {project h (ends (i, e)).val}) ∧
      (range β.path ∩ range (slits (i + 1)).path = {project h (ends (i + 1, f)).val}) ∧
      (∀ z : Piece (thetaHexagon l),
        Q (projectCover h (M z.val)) = pantMap l t (left (thetaHexagon l) z)) ∧
      (∀ z : Piece (thetaHexagon l),
        Q (projectCover h (M (reflect ((thetaHexagon l).line (seamIndex i)) z.val))) =
          pantMap l t (right (thetaHexagon l) z)) := by
  let H := thetaHexagon l
  let R := reflect (H.line (seamIndex i))
  obtain ⟨M, hM₀, hM₁⟩ := AC0070PhysicalChordLift.exists_aligned_marked_lift E Q hSquare i
  obtain ⟨s, c, _, _, hc, hclear, hlegs⟩ :=
    AC0070PhysicalChordSewn.exists_sewn_path_of_upstream S H i p q hp hq F hF hL h₀ h₁ hw hline
  let g := @IsometryEquiv.toEquiv X.val.carrier (closedDoubleFamily l t).val.carrier
    (intrinsicPseudoMetric X.val) (intrinsicPseudoMetric (closedDoubleFamily l t).val) E
  have hlabel (j : Fin 3) (r : ℝ) (hr : ((2 * r : ℝ) : AddCircle (period H j)) =
      (t j : AddCircle (period H j))) (out far : Bool) :
      ∃ d : Fin 2, physicalFold Q j r out far = project h (ends (j, d)).val := by
    rcases physicalFold_is_endpoint slits g Q hConj hSquare j (hTrace j) r hr out far with h | h
    · exact ⟨0, h⟩
    · exact ⟨1, h⟩
  obtain ⟨e, he⟩ := hlabel i r₀ ht₀ true far₀
  obtain ⟨f, hf⟩ := hlabel (i + 1) r₁ ht₁ false far₁
  have ho : projectCover h (M p.val) = project h (ends (i, e)).val := by
    apply Q.injective
    rw [hM₀, hpFold, ← he]
    exact (Q.apply_symm_apply _).symm
  have ha : projectCover h (M (R q.val)) = project h (ends (i + 1, f)).val := by
    apply Q.injective
    rw [hM₁, hqFold, ← hf]
    exact (Q.apply_symm_apply _).symm
  let G := M ∘ F
  have hdev (u : unitInterval) : Q (projectCover h (G (L * u))) = pantMap l t (c u) := by
    by_cases hu : L * (u : ℝ) ≤ s
    · obtain ⟨z, hz, hcz⟩ := (hlegs u).1 hu
      change Q (projectCover h (M (F (L * u)))) = _
      rw [← hz, hcz, hM₀]
    · obtain ⟨z, hz, hcz⟩ := (hlegs u).2 (lt_of_not_ge hu)
      have hz' : R z.val = F (L * u) := by
        rw [hz]
        exact ThetaFamily.ReflectionNormal.reflect_involutive _ _
      change Q (projectCover h (M (F (L * u)))) = _
      rw [← hz', hcz, hM₁]
  have hg₀ : G 0 = M p.val := congrArg M h₀
  have hg₁ : G L = M (R q.val) := congrArg M h₁
  have hfix₀ : X.val.projection (G 0) ∈ fixedPoints h := by
    apply (project_mem_branch_values h _).mp
    change projectCover h (G 0) ∈ _
    rw [hg₀, ho]
    exact mem_image_of_mem _ (ends (i, e)).property
  have hfix₁ : X.val.projection (G L) ∈ fixedPoints h := by
    apply (project_mem_branch_values h _).mp
    change projectCover h (G L) ∈ _
    rw [hg₁, ha]
    exact mem_image_of_mem _ (ends (i + 1, f)).property
  have hstart : c 0 ∈ range (cuffParam H i) := by rw [c.source, hpFold]; exact mem_range_self _
  have hend : c 1 ∈ range (cuffParam H (i + 1)) := by rw [c.target, hqFold]; exact mem_range_self _
  have hij : i ≠ i + 1 := by fin_cases i <;> decide +kernel
  let β := PantChord.branchArc_of_pant_path Q (marking_branch_image g Q hConj hSquare)
    G (M.isometry.comp hF) hL c hc hdev hij hstart hend hclear hfix₀ hfix₁
  have hβ (u : unitInterval) : Q (β.path u) = pantMap l t (c u) := hdev u
  have hpath : Q '' range β.path = range (pantMap l t ∘ c) := by
    rw [← range_comp]
    exact congrArg range (funext hβ)
  have hcut : range β.path ∩ range (slits i).path = {project h (ends (i, e)).val} := by
    apply Q.injective.image_injective
    rw [image_inter Q.injective, hpath, hTrace, ← projected_cuff_image, image_singleton]
    have hh := PantChord.intersection_start_cuff (l := l) (t := t)
      c hij hstart hend (fun u hu hv => hclear u hu hv i)
    have hc₀ : pantMap l t (c 0) = Q (project h (ends (i, e)).val) := by
      rw [c.source, ← ho, hM₀]
    rwa [hc₀] at hh
  have hcutEnd : range β.path ∩ range (slits (i + 1)).path =
      {project h (ends (i + 1, f)).val} := by
    let cRev : unitInterval → Pants H := c ∘ unitInterval.symm
    have hrange : range (pantMap l t ∘ cRev) = range (pantMap l t ∘ c) :=
      unitInterval.symm_bijective.surjective.range_comp (pantMap l t ∘ c)
    have hstartRev : cRev 0 ∈ range (cuffParam H (i + 1)) := by
      simpa only [cRev, Function.comp_apply, unitInterval.symm_zero] using hend
    have hendRev : cRev 1 ∈ range (cuffParam H i) := by
      simpa only [cRev, Function.comp_apply, unitInterval.symm_one] using hstart
    have hclearRev (u : unitInterval) (hu : u ≠ 0) (hv : u ≠ 1) :
        cRev u ∉ range (cuffParam H (i + 1)) :=
      hclear (unitInterval.symm u)
        (fun h => hv (unitInterval.symm_involutive.injective (h.trans unitInterval.symm_one.symm)))
        (fun h => hu (unitInterval.symm_involutive.injective (h.trans unitInterval.symm_zero.symm)))
        (i + 1)
    have hc₁ : pantMap l t (cRev 0) = Q (project h (ends (i + 1, f)).val) := by
      simp only [cRev, Function.comp_apply, unitInterval.symm_zero, c.target]
      rw [← ha, hM₁]
    have hh := PantChord.intersection_start_cuff (l := l) (t := t)
      cRev hij.symm hstartRev hendRev hclearRev
    rw [hrange, hc₁] at hh
    apply Q.injective.image_injective
    rw [image_inter Q.injective, hpath, hTrace, ← projected_cuff_image, image_singleton]
    exact hh
  let B := PeakTriple.SpokeDevelop.castArc β
    (congrArg (projectCover h) hg₀.symm) (congrArg (projectCover h) hg₁.symm)
  have hB : range B.path = range β.path := rfl
  exact ⟨M, e, f, B, ho, ha, rfl, ⟨⟨G, M.isometry.comp hF, hg₀, hg₁, fun _ => rfl⟩⟩,
    by rw [hB]; exact hcut, by rw [hB]; exact hcutEnd, hM₀, hM₁⟩

end Bolza.PaperSkeleton.ShortestMatching.AC0070PhysicalChord
