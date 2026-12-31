/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.ShortestMatching.MatchedPants
import Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientSphereThetaFibers
import Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientThetaSwapCuffs
import Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientBranchProjection
import Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientSegmentCover
import Bolza.ThetaFamily.DoubleAtlasCuffPair
import Mathlib.Analysis.SpecialFunctions.Arcosh

/-! Signed seam paths.
The outgoing seam at cuff i ends at the incoming foot of cuff i + 1. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.ShortestMatching.SeamPathDistance

open Set Model Theta
open BersDraft.Hyperelliptic BersDraft.HyperellipticQuotientBasic
open BersDraft.HyperellipticQuotientMetric
open BersDraft.HyperellipticQuotientBranchProjection (projectCover)
open BersDraft.HyperellipticQuotientSegmentCover (projection_dist_le)
open BersDraft.HyperellipticQuotientBranchArc
open BersDraft.HyperellipticQuotientSphereThetaFibers (pantMap modelHomeomorph)
open BersDraft.HyperellipticQuotientThetaSwapCuffs (swap_cuffParam)
open BersDraft.HyperellipticQuotientThetaSwapModel
open HyperbolicPolygons.Hexagon
open HyperbolicPants.Gluing
open ThetaFamily.CuffCircle ThetaFamily.Double ThetaFamily.DoubleTopology
open ThetaFamily.DoubleAtlasBall (pieceInclusion)
open ThetaFamily.DoubleAtlasCuffPair (cyclic_cuff_cosh_le)
open ThetaFamily.DoubleDecomposition.SewnSides (sewnCuff)
open ThetaFamily.DoubleDecomposition.CuffCurve (closedDoubleCuff closedDoubleCuff_range)
open ThetaFamily.OrbitSurface.ConcreteAtlas (thetaHexagon)
open ThetaFamily.OrbitSurface.ClosedDouble (closedDoubleHomeomorph)
open ThetaFamily.Symmetry.ClosedDoubleFamily (closedDoubleFamily)
open MatchedPants (Slits)
open scoped UpperHalfPlane

/-- Signed offsets measured from one specified seam foot. The zero offset
label chooses the same signed representative at either foot, including a tie. -/
def offset (a r : ℝ) (far : Bool) : ℝ :=
  if far then (if 0 ≤ r then r - a else r + a) else r

/-- An incoming foot is at arclength zero and an outgoing foot is at the
half-period. Changing feet exchanges the nearest and far addresses. -/
def foldAddress (H : RightAngledHexagon) (i : Fin 3) (r : ℝ) (outgoing far : Bool) :
    AddCircle (period H i) :=
  (r : AddCircle (period H i)) +
    if outgoing = far then 0 else (H.length (cuffIndex i) : AddCircle (period H i))

private theorem half_add_half (H : RightAngledHexagon) (i : Fin 3) :
    let a := (H.length (cuffIndex i) : AddCircle (period H i))
    a + a = 0 := by
  change (H.length (cuffIndex i) : AddCircle (period H i)) + _ = _
  rw [← AddCircle.coe_add, show H.length (cuffIndex i) + H.length (cuffIndex i) =
    period H i by unfold period; ring, AddCircle.coe_period]

private theorem far_offset_coe (H : RightAngledHexagon) (i : Fin 3) (r : ℝ) :
    (offset (H.length (cuffIndex i)) r true : AddCircle (period H i)) =
      (r : AddCircle (period H i)) + (H.length (cuffIndex i) : AddCircle (period H i)) := by
  change ((if 0 ≤ r then r - H.length (cuffIndex i) else r + H.length (cuffIndex i) : ℝ) :
    AddCircle (period H i)) = _
  by_cases hr : 0 ≤ r
  · rw [if_pos hr, AddCircle.coe_sub, sub_eq_add_neg,
      neg_eq_of_add_eq_zero_right (half_add_half H i)]
  · rw [if_neg hr, AddCircle.coe_add]

/-- The chosen closed arclength representative reaches the marked address. -/
theorem foldAddress_eq_offset (H : RightAngledHexagon) (i : Fin 3) (r : ℝ)
    (outgoing far : Bool) :
    (((if outgoing then H.length (cuffIndex i) else 0) +
      offset (H.length (cuffIndex i)) r far : ℝ) : AddCircle (period H i)) =
      foldAddress H i r outgoing far := by
  cases outgoing <;> cases far
  · simp [foldAddress, offset]
  · simp [foldAddress, far_offset_coe]
  · simp [foldAddress, offset, AddCircle.coe_add, add_comm]
  · change ((H.length (cuffIndex i) + offset (H.length (cuffIndex i)) r true : ℝ) :
      AddCircle (period H i)) = (r : AddCircle (period H i)) + 0
    rw [AddCircle.coe_add, far_offset_coe, add_left_comm, half_add_half]

theorem offset_abs (a r : ℝ) (ha : 0 < a) (hr : |r| ≤ a / 2) :
    |offset a r false| = |r| ∧ |offset a r true| = a - |r| := by
  refine ⟨rfl, ?_⟩
  change |if 0 ≤ r then r - a else r + a| = a - |r|
  by_cases hs : 0 ≤ r
  · have hsub : r - a ≤ 0 := by linarith only [(abs_le.mp hr).2, ha]
    simp only [if_pos hs, abs_of_nonpos hsub, abs_of_nonneg hs]
    ring
  · have hneg : r ≤ 0 := (lt_of_not_ge hs).le
    have hadd : 0 ≤ r + a := by linarith only [(abs_le.mp hr).1, ha]
    simp only [if_neg hs, abs_of_nonneg hadd, abs_of_nonpos hneg]
    ring

private theorem offset_le (a r : ℝ) (ha : 0 < a) (hr : |r| ≤ a / 2) (b : Bool) :
    |offset a r b| ≤ a := by
  cases b
  · rw [(offset_abs a r ha hr).1]
    linarith
  · rw [(offset_abs a r ha hr).2]
    exact sub_le_self _ (abs_nonneg _)

private theorem address_fixed (H : RightAngledHexagon) (t : Triple) (i : Fin 3) (r : ℝ)
    (ht : ((2 * r : ℝ) : AddCircle (period H i)) = (t i : AddCircle (period H i)))
    (outgoing far : Bool) :
    ThetaFamily.Fold.fold (period H i) (t i) (foldAddress H i r outgoing far) =
      foldAddress H i r outgoing far := by
  have h : ThetaFamily.Fold.fold (period H i) (2 * r) (foldAddress H i r outgoing far) =
      foldAddress H i r outgoing far := by
    apply (ThetaFamily.Fold.fold_fixed_iff _ _ _).mpr
    have ha : period H i / 2 = H.length (cuffIndex i) := by unfold period; ring
    have hr : 2 * r / 2 = r := by ring
    rw [hr, ha]
    by_cases he : outgoing = far
    · exact Or.inl (by simp [foldAddress, he])
    · exact Or.inr (by simp [foldAddress, he, AddCircle.coe_add])
  change ((2 * r : ℝ) : AddCircle (period H i)) - foldAddress H i r outgoing far = _ at h
  rw [ht] at h
  exact h

private theorem address_ne (H : RightAngledHexagon) (i : Fin 3) (r : ℝ) :
    foldAddress H i r false false ≠ foldAddress H i r true false := by
  have ha : period H i / 2 = H.length (cuffIndex i) := by unfold period; ring
  have hr : 2 * r / 2 = r := by ring
  simpa [hr, ha, foldAddress, AddCircle.coe_add] using
    (ThetaFamily.Fold.fold_fixed_distinct (period H i) (2 * r) (period_pos H i))

private def sewnFold (l : Lengths) (t : Triple) (i : Fin 3) (r : ℝ) (outgoing far : Bool) :
    Double (thetaHexagon l) t :=
  incl (thetaHexagon l) t false (cuffParam (thetaHexagon l) i
    (foldAddress (thetaHexagon l) i r outgoing far))

private def modelFold (l : Lengths) (t : Triple) (i : Fin 3) (r : ℝ) (outgoing far : Bool) :
    (closedDoubleFamily l t).val.carrier :=
  (modelHomeomorph l t).symm (sewnFold l t i r outgoing far)

variable {X : GenusTwo} {h : Hyperelliptic X} {l : Lengths} {t : Triple}

/-- The chosen fold is read on the original quotient via its checked cover square. -/
def physicalFold (Q : Space h ≃ₜ Space (thetaHyperelliptic l t))
    (i : Fin 3) (r : ℝ) (outgoing far : Bool) : Space h :=
  Q.symm (pantMap l t (cuffParam (thetaHexagon l) i
    (foldAddress (thetaHexagon l) i r outgoing far)))

private theorem modelFold_fixed (i : Fin 3) (r : ℝ)
    (ht : ((2 * r : ℝ) : AddCircle (period (thetaHexagon l) i)) = (t i : AddCircle (period (thetaHexagon l) i)))
    (outgoing far : Bool) :
    (thetaHyperelliptic l t).ι (modelFold l t i r outgoing far) =
      modelFold l t i r outgoing far := by
  apply (modelHomeomorph l t).injective
  change closedDoubleHomeomorph l t ((thetaHyperelliptic l t).ι
    ((closedDoubleHomeomorph l t).symm (sewnFold l t i r outgoing far))) =
    closedDoubleHomeomorph l t ((closedDoubleHomeomorph l t).symm (sewnFold l t i r outgoing far))
  simp only [thetaHyperelliptic_apply, thetaSwap_conj, Homeomorph.apply_symm_apply,
    sewnFold, swap_cuffParam, address_fixed _ _ _ _ ht]

/-- At a shared cuff, the nearest label at the incoming foot is the far label
at the outgoing foot, and conversely. The nearest labels are distinct. The
statement uses closed offsets, so it also covers the half-twist boundary tie. -/
theorem physicalFold_switch (Q : Space h ≃ₜ Space (thetaHyperelliptic l t))
    (i : Fin 3) (r : ℝ)
    (ht : ((2 * r : ℝ) : AddCircle (period (thetaHexagon l) i)) = (t i : AddCircle (period (thetaHexagon l) i))) :
    physicalFold Q i r false false = physicalFold Q i r true true ∧
    physicalFold Q i r false true = physicalFold Q i r true false ∧
    physicalFold Q i r false false ≠ physicalFold Q i r true false := by
  refine ⟨rfl, rfl, ?_⟩
  intro he
  have hp : project (thetaHyperelliptic l t) (modelFold l t i r false false) =
      project (thetaHyperelliptic l t) (modelFold l t i r true false) :=
    Q.symm.injective he
  have hp' : modelFold l t i r true false = modelFold l t i r false false :=
    ((project_eq (thetaHyperelliptic l t) _ _).mp hp).elim id
      (fun hf => hf.trans (modelFold_fixed i r ht false false))
  exact address_ne _ i r ((cuffParam_injective _ i)
    ((incl_closedEmbedding _ _ false).injective
      ((modelHomeomorph l t).symm.injective hp'.symm)))

/-- The remaining development datum. Both closed hexagons of the first
model pant develop to the native cover of X. The projections must agree with
the same quotient marking Q used for the physical fold addresses. -/
structure FirstPantLifts (Q : Space h ≃ₜ Space (thetaHyperelliptic l t)) where
  motion : Bool → (ℍ ≃ᵢ ℍ)
  projects : ∀ b (p : Piece (thetaHexagon l)),
    Q.symm (pantMap l t (pieceInclusion (thetaHexagon l) b p)) =
      projectCover h (motion b p.val)

private theorem projectCover_dist_le (h : Hyperelliptic X) (p q : ℍ) :
    dist (projectCover h p) (projectCover h q) ≤ dist p q := by
  letI := intrinsicFiniteMetric X.val
  change dist (project h (X.val.projection p)) (project h (X.val.projection q)) ≤ _
  rw [dist_project]
  exact (min_le_left _ _).trans (projection_dist_le X.val p q)

private theorem pant_projection_dist_le (Q : Space h ≃ₜ Space (thetaHyperelliptic l t))
    (D : FirstPantLifts Q) (p q : Pants (thetaHexagon l)) :
    dist (Q.symm (pantMap l t p)) (Q.symm (pantMap l t q)) ≤ dist p q := by
  let H := thetaHexagon l
  let F : Pants H → Space h := Q.symm ∘ pantMap l t
  have hb (b : Bool) (u v : Piece H) :
      dist (F (pieceInclusion H b u)) (F (pieceInclusion H b v)) ≤ dist u v := by
    change dist (Q.symm (pantMap l t (pieceInclusion H b u)))
      (Q.symm (pantMap l t (pieceInclusion H b v))) ≤ dist u v
    rw [D.projects, D.projects]
    change dist (projectCover h (D.motion b u.val)) (projectCover h (D.motion b v.val)) ≤
      dist u.val v.val
    exact (projectCover_dist_le h _ _).trans_eq ((D.motion b).dist_eq u.val v.val)
  have hc (u v : Piece H) : dist (F (left H u)) (F (right H v)) ≤ dist (left H u) (right H v) := by
    obtain ⟨w, hw⟩ := dist_across H u v
    have hseam := seam_identified H w.val w.property
    calc
      _ ≤ dist (F (left H u)) (F (left H w.val)) +
          dist (F (left H w.val)) (F (right H v)) := dist_triangle _ _ _
      _ ≤ _ := by
        rw [hw]
        refine add_le_add (hb false u w.val) ?_
        rw [hseam, dist_comm (F (right H w.val)) (F (right H v))]
        exact hb true v w.val
  have hcover (z : Pants H) : z ∈ range (left H) ∪ range (right H) := by
    rw [range_left_union_right]
    exact mem_univ _
  change dist (F p) (F q) ≤ _
  rcases hcover p with ⟨u, rfl⟩ | ⟨u, rfl⟩ <;> rcases hcover q with ⟨v, rfl⟩ | ⟨v, rfl⟩
  · rw [(left_isometry H).dist_eq]
    exact hb false u v
  · exact hc u v
  · rw [dist_comm (F (right H u)), dist_comm (right H u)]
    exact hc v u
  · rw [(right_isometry H).dist_eq]
    exact hb true u v

/-- The negative Lorentz product for the developed endpoints of seam i. -/
def developedCosh (H : RightAngledHexagon) (i : Fin 3) (x y : ℝ) : ℝ :=
  Real.cosh (H.length (seamIndex i)) * Real.cosh x * Real.cosh y + Real.sinh x * Real.sinh y

/-- On the same physical quotient, the nearest or far fold distance is bounded
by the developed seam length. The endpoints use the outgoing foot of cuff i
and the incoming foot of cuff i + 1. -/
theorem physicalFold_dist_le (Q : Space h ≃ₜ Space (thetaHyperelliptic l t))
    (D : FirstPantLifts Q) (r : Triple) (i : Fin 3) (e f : Bool)
    (hi : |r i| ≤ (thetaHexagon l).length (cuffIndex i) / 2)
    (hj : |r (i + 1)| ≤ (thetaHexagon l).length (cuffIndex (i + 1)) / 2) :
    let H := thetaHexagon l
    let x := offset (H.length (cuffIndex i)) (r i) e
    let y := offset (H.length (cuffIndex (i + 1))) (r (i + 1)) f
    dist (physicalFold Q i (r i) true e) (physicalFold Q (i + 1) (r (i + 1)) false f) ≤
      Real.arcosh (developedCosh H i x y) := by
  let H := thetaHexagon l
  let x := offset (H.length (cuffIndex i)) (r i) e
  let y := offset (H.length (cuffIndex (i + 1))) (r (i + 1)) f
  let p := cuffParam H i (foldAddress H i (r i) true e)
  let q := cuffParam H (i + 1) (foldAddress H (i + 1) (r (i + 1)) false f)
  have hcos : Real.cosh (dist p q) ≤ developedCosh H i x y := by
    have hp := foldAddress_eq_offset H i (r i) true e
    have hq := foldAddress_eq_offset H (i + 1) (r (i + 1)) false f
    have hq' : (y : AddCircle (period H (i + 1))) = foldAddress H (i + 1) (r (i + 1)) false f := by
      simpa only [Bool.false_eq_true, if_false, zero_add] using hq
    change Real.cosh (dist (cuffParam H i (foldAddress H i (r i) true e))
      (cuffParam H (i + 1) (foldAddress H (i + 1) (r (i + 1)) false f))) ≤ _
    rw [← hp, ← hq']
    exact cyclic_cuff_cosh_le H i (offset_le _ _ (H.length_pos _) hi e)
      (offset_le _ _ (H.length_pos _) hj f)
  have harg := (Real.one_le_cosh (dist p q)).trans hcos
  have hUpper : dist p q ≤ Real.arcosh (developedCosh H i x y) := by
    apply (Real.cosh_strictMonoOn.le_iff_le dist_nonneg (Real.arcosh_nonneg harg)).mp
    rw [Real.cosh_arcosh harg]
    exact hcos
  exact (pant_projection_dist_le Q D p q).trans hUpper

/-- On the matching double the physical folds are actual labelled slit
endpoints. This uses exactly the deck conjugacy, quotient square and
folded-cuff trace correspondence from the marking. -/
theorem physicalFold_is_endpoint {ends : Fin 3 × Fin 2 ≃ ↥(fixedPoints h)}
    (slits : Slits h ends)
    (g : X.val.carrier ≃ (closedDoubleFamily l t).val.carrier)
    (Q : Space h ≃ₜ Space (thetaHyperelliptic l t))
    (hConj : ∀ x, g (h.ι x) = (thetaHyperelliptic l t).ι (g x))
    (hSquare : ∀ x, Q (project h x) = project (thetaHyperelliptic l t) (g x))
    (i : Fin 3)
    (hTrace : Q '' range (slits i).path =
      project (thetaHyperelliptic l t) '' range (closedDoubleCuff l t i).path)
    (r : ℝ) (ht : ((2 * r : ℝ) : AddCircle (period (thetaHexagon l) i)) = (t i : AddCircle (period (thetaHexagon l) i)))
    (outgoing far : Bool) :
    physicalFold Q i r outgoing far = project h (ends (i, 0)).val ∨
      physicalFold Q i r outgoing far = project h (ends (i, 1)).val := by
  let y := modelFold l t i r outgoing far
  obtain ⟨x, hx⟩ := g.surjective y
  have hfix : x ∈ fixedPoints h := by
    change h.ι x = x
    apply g.injective
    rw [hConj, hx]
    exact modelFold_fixed i r ht outgoing far
  have hQx : Q (project h x) = project (thetaHyperelliptic l t) y := (hSquare x).trans (congrArg _ hx)
  have hPhysical : physicalFold Q i r outgoing far = project h x := by
    change Q.symm (project (thetaHyperelliptic l t) y) = _
    rw [← hQx, Q.symm_apply_apply]
  have hCuff : y ∈ range (closedDoubleCuff l t i).path := by
    rw [closedDoubleCuff_range]
    change closedDoubleHomeomorph l t ((closedDoubleHomeomorph l t).symm
      (sewnFold l t i r outgoing far)) ∈ sewnCuff (thetaHexagon l) t i
    rw [Homeomorph.apply_symm_apply]
    exact ⟨_, rfl⟩
  have hImage : Q (project h x) ∈ Q '' range (slits i).path := by
    rw [hTrace, hQx]
    exact mem_image_of_mem _ hCuff
  obtain ⟨_, ⟨s, rfl⟩, hs⟩ := hImage
  have hs' : (slits i).path s = project h x := Q.injective hs
  have hBranch : (slits i).path s ∈ project h '' fixedPoints h := ⟨x, hfix, hs'.symm⟩
  rw [hPhysical, ← hs']
  rcases ((slits i).branch_iff s).mp hBranch with rfl | rfl
  · exact Or.inl (slits i).path.source
  · exact Or.inr (slits i).path.target

end Bolza.PaperSkeleton.ShortestMatching.SeamPathDistance
