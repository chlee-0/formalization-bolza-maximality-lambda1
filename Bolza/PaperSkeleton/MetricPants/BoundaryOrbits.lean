/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.MetricPants.ActualCollars
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.MetricPants.BoundaryOrbits

open Set Topology Model Theta ClosedGeodesicsLoops
open Straightening.Carriers Straightening.Simplicity
open MetricPants.CuffLifts MetricPants.FermiStrips MetricPants.LiftedSides
open MetricPants.ActualCollars
open scoped UpperHalfPlane

variable {X : GenusTwo} {l : Lengths} {D : PantsDecomposition X l}

def liftedAxis (A : Collars D) (i : Fin 3) (k : X.val.group) : Set ℍ :=
  (k : ℍ ≃ᵢ ℍ) '' carrier (A.deck.element i)

/-- A labelled whole axis contained in the frontier of the chosen lift. -/
structure BoundaryLift (A : Collars D) (b : Bool) (z : ℍ) where
  label : Fin 3
  axis : Set ℍ
  lifted : ∃ k : X.val.group, liftedAxis A label k = axis
  incident : axis ⊆ frontier (piece X.val (D.side b) z)

variable {A : Collars D} {b : Bool} {z : ℍ}

private theorem image_mul (k m : X.val.group) (V : Set ℍ) :
    (k : ℍ ≃ᵢ ℍ) '' ((m : ℍ ≃ᵢ ℍ) '' V) = ((k * m : X.val.group) : ℍ ≃ᵢ ℍ) '' V :=
  image_image _ _ _

private theorem axis_translate (i : Fin 3) (k m : X.val.group) :
    (k : ℍ ≃ᵢ ℍ) '' liftedAxis A i m = liftedAxis A i (k * m) :=
  image_mul k m _

/-- Orbit relation of the stabilizer of the connected lift. -/
def orbitSetoid (A : Collars D) (b : Bool) (z : ℍ) : Setoid (BoundaryLift A b z) where
  r U V := U.label = V.label ∧ ∃ k : stabilizer X.val (piece X.val (D.side b) z),
    (k.val : ℍ ≃ᵢ ℍ) '' U.axis = V.axis
  iseqv := by
    refine ⟨fun U => ⟨rfl, 1, image_id _⟩, ?_, ?_⟩
    · rintro U V ⟨h, k, hk⟩
      refine ⟨h.symm, k⁻¹, ?_⟩
      rw [← hk]
      change ((k.val⁻¹ : X.val.group) : ℍ ≃ᵢ ℍ) '' ((k.val : ℍ ≃ᵢ ℍ) '' U.axis) = _
      rw [image_mul, inv_mul_cancel]
      exact image_id _
    · rintro U V W ⟨h, k, hk⟩ ⟨h', m, hm⟩
      refine ⟨h.trans h', m * k, ?_⟩
      change ((m.val * k.val : X.val.group) : ℍ ≃ᵢ ℍ) '' U.axis = _
      rw [← image_mul, hk, hm]

abbrev Orbits (A : Collars D) (b : Bool) (z : ℍ) := Quotient (orbitSetoid A b z)

def upstairsHalf (A : Collars D) (i : Fin 3) (k : X.val.group) (s : Bool) : Set ℍ :=
  (k : ℍ ≃ᵢ ℍ) '' half (A.axis i) A.width s

private theorem proj_upstairsHalf (i : Fin 3) (k : X.val.group) (s : Bool) :
    X.val.projection '' upstairsHalf A i k s = halfImage A A.width (i, s) := by
  rw [upstairsHalf, halfImage, image_image]
  congr 1
  exact funext fun w => projection_invariant X.val k w

private theorem same_axis_power (i : Fin 3) {k m : X.val.group}
    (h : liftedAxis A i k = liftedAxis A i m) :
    ∃ n : ℤ, m = k * A.deck.element i ^ n := by
  have he : liftedAxis A i (k⁻¹ * m) = carrier (A.deck.element i) := by
    rw [← axis_translate, ← h, axis_translate, inv_mul_cancel, liftedAxis]
    exact image_id _
  obtain ⟨n, hn⟩ := (A.deck.primitive i).2 _ he
  exact ⟨n, by rw [← hn, mul_inv_cancel_left]⟩

private theorem half_power (i : Fin 3) (n : ℤ) (s : Bool) :
    ((A.deck.element i ^ n : X.val.group) : ℍ ≃ᵢ ℍ) '' half (A.axis i) A.width s =
      half (A.axis i) A.width s := by
  apply Subset.antisymm
  · rintro _ ⟨_, ⟨⟨r, t⟩, hp, rfl⟩, rfl⟩
    exact ⟨(r, t + (n : ℝ)), ⟨hp.1, mem_univ _⟩, chart_add_int _ _ _ _⟩
  · rintro _ ⟨⟨r, t⟩, hp, rfl⟩
    refine ⟨chart (A.axis i) (r, t - (n : ℝ)),
      ⟨(r, t - (n : ℝ)), ⟨hp.1, mem_univ _⟩, rfl⟩, ?_⟩
    rw [← chart_add_int (A.axis i) r (t - (n : ℝ)) n, sub_add_cancel]

private theorem same_axis_half (i : Fin 3) {k m : X.val.group}
    (he : liftedAxis A i k = liftedAxis A i m) (s : Bool) :
    upstairsHalf A i k s = upstairsHalf A i m s := by
  obtain ⟨n, rfl⟩ := same_axis_power i he
  rw [upstairsHalf, upstairsHalf, ← image_mul, half_power]

private theorem half_into_piece {i : Fin 3} {k : X.val.group} {s : Bool}
    {w : ℍ} (hw : w ∈ piece X.val (D.side b) z)
    (hw' : w ∈ upstairsHalf A i k s) :
    upstairsHalf A i k s ⊆ piece X.val (D.side b) z := by
  have hy : X.val.projection w ∈ halfImage A A.width (i, s) := by
    rw [← proj_upstairsHalf i k s]
    exact mem_image_of_mem _ hw'
  have hy' : X.val.projection w ∈ D.side b := piece_mem_projects hw
  have hadj := adjacent_of_half_meets A b le_rfl hy' hy
  have hs : upstairsHalf A i k s ⊆ X.val.projection ⁻¹' D.side b := by
    intro v hv
    apply hadj
    rw [← proj_upstairsHalf i k s]
    exact mem_image_of_mem _ hv
  have hc : IsPreconnected (upstairsHalf A i k s) :=
    (half_connected (A.axis i) A.positive s).isPreconnected.image
      (k : ℍ ≃ᵢ ℍ) (k : ℍ ≃ᵢ ℍ).continuous.continuousOn
  have he : piece X.val (D.side b) z = piece X.val (D.side b) w := connectedComponentIn_eq hw
  rw [he]
  exact hc.subset_connectedComponentIn hw' hs

private theorem axis_frontier_of_half {i : Fin 3} {k : X.val.group} {s : Bool}
    (h : upstairsHalf A i k s ⊆ piece X.val (D.side b) z) :
    liftedAxis A i k ⊆ frontier (piece X.val (D.side b) z) := by
  rintro _ ⟨w, hw, rfl⟩
  refine ⟨?_, ?_⟩
  · apply closure_mono h
    exact image_closure_subset_closure_image (k : ℍ ≃ᵢ ℍ).continuous
      (mem_image_of_mem _ (carrier_subset_closure_half (A.axis i) A.positive s hw))
  · intro hc
    have hs : X.val.projection ((k : ℍ ≃ᵢ ℍ) w) ∈ D.side b :=
      piece_mem_projects (interior_subset hc)
    rw [projection_invariant] at hs
    have ht : X.val.projection w ∈ range (D.curves i).path := by
      rw [← projected_carrier A.deck]
      exact mem_image_of_mem _ hw
    have hunion : X.val.projection w ∈ D.side false ∪ D.side true := by
      cases b
      · exact Or.inl hs
      · exact Or.inr hs
    rw [D.complement] at hunion
    exact hunion (mem_iUnion.mpr ⟨i, ht⟩)

private theorem inward_of_incident {i : Fin 3} {k : X.val.group} {x : ℍ}
    (hx : x ∈ liftedAxis A i k) (hfront : x ∈ frontier (piece X.val (D.side b) z)) :
    ∃ s, upstairsHalf A i k s ⊆ piece X.val (D.side b) z := by
  let E := (chart (A.axis i)).trans (k : ℍ ≃ᵢ ℍ).toHomeomorph
  let strip := Ioo (-A.width) A.width ×ˢ (univ : Set ℝ)
  obtain ⟨u, hu, rfl⟩ := hx
  rw [← axisCarrier_eq_carrier (A.axis i)] at hu
  obtain ⟨a, rfl⟩ := hu
  have hn : E '' strip ∈ 𝓝 ((k : ℍ ≃ᵢ ℍ) (ClosedGeodesicsAxis.axisLift (A.axis i) a)) :=
    (E.isOpenMap _ (isOpen_Ioo.prod isOpen_univ)).mem_nhds
      ⟨(0, a), ⟨⟨neg_lt_zero.mpr A.positive, A.positive⟩, mem_univ _⟩,
        congrArg (k : ℍ ≃ᵢ ℍ) (chart_axis (A.axis i) a)⟩
  obtain ⟨v, ⟨⟨r, t⟩, hv, rfl⟩, hv'⟩ := mem_closure_iff_nhds.mp hfront.1 _ hn
  rcases lt_trichotomy r 0 with hn | he | hp
  · exact ⟨false, half_into_piece hv' ⟨_, ⟨(r, t), ⟨⟨hv.1.1, hn⟩, hv.2⟩, rfl⟩, rfl⟩⟩
  · subst r
    have hs : X.val.projection (E (0, t)) ∈ D.side b := piece_mem_projects hv'
    have htrace : X.val.projection (E (0, t)) ∈ range (D.curves i).path := by
      rw [← projected_carrier A.deck]
      change X.val.projection ((k : ℍ ≃ᵢ ℍ) (chart (A.axis i) (0, t))) ∈ _
      rw [projection_invariant]
      exact mem_image_of_mem _ ((chart_carrier _ _).mpr rfl)
    have hU : X.val.projection (E (0, t)) ∈ D.side false ∪ D.side true := by
      cases b
      · exact Or.inl hs
      · exact Or.inr hs
    rw [D.complement] at hU
    exact (hU (mem_iUnion.mpr ⟨i, htrace⟩)).elim
  · exact ⟨true, half_into_piece hv' ⟨_, ⟨(r, t), ⟨⟨hp, hv.1.2⟩, hv.2⟩, rfl⟩, rfl⟩⟩

private theorem one_inward {i : Fin 3} {k : X.val.group}
    (hk : liftedAxis A i k ⊆ frontier (piece X.val (D.side b) z)) :
    ∃ s, upstairsHalf A i k s ⊆ piece X.val (D.side b) z := by
  have hx : (k : ℍ ≃ᵢ ℍ) (chart (A.axis i) (0, 0)) ∈ liftedAxis A i k :=
    mem_image_of_mem _ ((chart_carrier _ _).mpr rfl)
  exact inward_of_incident hx (hk hx)

theorem frontier_covered (A : Collars D) (b : Bool) (z : ℍ) :
    frontier (piece X.val (D.side b) z) = ⋃ U : BoundaryLift A b z, U.axis := by
  refine Subset.antisymm ?_ ?_
  · intro w hw
    obtain ⟨i, hi⟩ := mem_iUnion.mp (frontier_projects_to_cuffs D b hw)
    change w ∈ X.val.projection ⁻¹' range (D.curves i).path at hi
    rw [preimage_cuff A.deck] at hi
    obtain ⟨k, hk⟩ := mem_iUnion.mp hi
    rw [carrier_conj] at hk
    obtain ⟨s, hs⟩ := inward_of_incident (show w ∈ liftedAxis A i k from hk) hw
    exact mem_iUnion.mpr ⟨⟨i, liftedAxis A i k, ⟨k, rfl⟩, axis_frontier_of_half hs⟩, hk⟩
  · intro w hw
    obtain ⟨U, hU⟩ := mem_iUnion.mp hw
    exact U.incident hU

private theorem inward_unique {i : Fin 3} {k : X.val.group} {s t : Bool}
    (hs : upstairsHalf A i k s ⊆ piece X.val (D.side b) z)
    (ht : upstairsHalf A i k t ⊆ piece X.val (D.side b) z) : s = t := by
  let E := (chart (A.axis i)).trans (k : ℍ ≃ᵢ ℍ).toHomeomorph
  let f : ℍ → ℝ := fun w => (E.symm w).1
  have hf : Continuous f := continuous_fst.comp E.symm.continuous
  have f_ne (w : ℍ) (hw : w ∈ piece X.val (D.side b) z) : f w ≠ 0 := by
    intro h0
    have ha : w ∈ liftedAxis A i k := by
      exact ⟨chart (A.axis i) (E.symm w), (chart_carrier _ _).mpr h0, E.apply_symm_apply w⟩
    exact (axis_frontier_of_half hs ha).2 ((piece_open (D.openSide b)).interior_eq.symm ▸ hw)
  have hC : IsPreconnected (piece X.val (D.side b) z) := isPreconnected_connectedComponentIn
  have hsign := hC.mapsTo_Ioi_or_Iio hf.continuousOn f_ne
  by_contra hne
  have hpoint (d : Bool) : E (if d then A.width / 2 else -(A.width / 2), 0) ∈
      upstairsHalf A i k d := by
    cases d
    · let q : ThinPartFermi.Plane := (-(A.width / 2), 0)
      refine ⟨chart (A.axis i) q, ⟨q, ?_, rfl⟩, rfl⟩
      change (-A.width < -(A.width / 2) ∧ -(A.width / 2) < 0) ∧ (0 : ℝ) ∈ univ
      exact ⟨⟨by linarith [A.positive], by linarith [A.positive]⟩, mem_univ _⟩
    · let q : ThinPartFermi.Plane := (A.width / 2, 0)
      refine ⟨chart (A.axis i) q, ⟨q, ?_, rfl⟩, rfl⟩
      change (0 < A.width / 2 ∧ A.width / 2 < A.width) ∧ (0 : ℝ) ∈ univ
      exact ⟨⟨by linarith [A.positive], by linarith [A.positive]⟩, mem_univ _⟩
  rcases hsign with h | h <;> cases s <;> cases t
  · exact hne rfl
  · have he := h (hs (hpoint false))
    change 0 < (E.symm (E (-(A.width / 2), 0))).1 at he
    rw [E.symm_apply_apply] at he
    linarith [A.positive]
  · have he := h (ht (hpoint false))
    change 0 < (E.symm (E (-(A.width / 2), 0))).1 at he
    rw [E.symm_apply_apply] at he
    linarith [A.positive]
  · exact hne rfl
  · exact hne rfl
  · have he := h (ht (hpoint true))
    change (E.symm (E (A.width / 2, 0))).1 < 0 at he
    rw [E.symm_apply_apply] at he
    linarith [A.positive]
  · have he := h (hs (hpoint true))
    change (E.symm (E (A.width / 2, 0))).1 < 0 at he
    rw [E.symm_apply_apply] at he
    linarith [A.positive]
  · exact hne rfl

private theorem axis_orbit_iff_inward (U V : BoundaryLift A b z)
    {k m : X.val.group} {s t : Bool} (hk : liftedAxis A U.label k = U.axis)
    (hm : liftedAxis A V.label m = V.axis)
    (hs : upstairsHalf A U.label k s ⊆ piece X.val (D.side b) z)
    (ht : upstairsHalf A V.label m t ⊆ piece X.val (D.side b) z) :
    (orbitSetoid A b z).r U V ↔ (U.label, s) = (V.label, t) := by
  constructor
  · rintro ⟨hl, j, hj⟩
    have he : liftedAxis A V.label (j.val * k) = liftedAxis A V.label m := by
      rw [← hl, ← axis_translate, hk, hj, hl, hm]
    have hsub : upstairsHalf A V.label (j.val * k) s ⊆ piece X.val (D.side b) z := by
      have hjC := (mem_stabilizer j.val _).mp j.property
      calc
        upstairsHalf A V.label (j.val * k) s =
            (j.val : ℍ ≃ᵢ ℍ) '' upstairsHalf A U.label k s := by
          rw [← hl, upstairsHalf, upstairsHalf, image_mul]
        _ ⊆ (j.val : ℍ ≃ᵢ ℍ) '' piece X.val (D.side b) z := image_mono hs
        _ = _ := hjC
    rw [same_axis_half V.label he s] at hsub
    exact Prod.ext hl (inward_unique hsub ht)
  · intro he
    have hl : U.label = V.label := congrArg (fun p : Fin 3 × Bool => p.1) he
    have hst : s = t := congrArg (fun p : Fin 3 × Bool => p.2) he
    subst t
    rw [← hl] at hm ht
    let j := m * k⁻¹
    obtain ⟨w, hw⟩ := (half_connected (A.axis U.label) A.positive s).nonempty
    have hmap : (j : ℍ ≃ᵢ ℍ) ((k : ℍ ≃ᵢ ℍ) w) = (m : ℍ ≃ᵢ ℍ) w := by
      change ((j * k : X.val.group) : ℍ ≃ᵢ ℍ) w = _
      rw [show j * k = m by dsimp [j]; group]
    have hj := fiber_motion_mem j (hs (mem_image_of_mem _ hw)) (ht (mem_image_of_mem _ hw)) hmap
    refine ⟨hl, ⟨j, hj⟩, ?_⟩
    change (j : ℍ ≃ᵢ ℍ) '' U.axis = V.axis
    rw [← hk, axis_translate, show j * k = m by dsimp [j]; group, hm]

private theorem chosenLift_incident (U : BoundaryLift A b z) :
    liftedAxis A U.label (Classical.choose U.lifted) ⊆ frontier (piece X.val (D.side b) z) := by
  rw [Classical.choose_spec U.lifted]
  exact U.incident

private def signData (U : BoundaryLift A b z) : X.val.group × Bool :=
  (Classical.choose U.lifted, Classical.choose (one_inward (chosenLift_incident U)))

private theorem signData_lift (U : BoundaryLift A b z) :
    liftedAxis A U.label (signData U).1 = U.axis := Classical.choose_spec U.lifted

private theorem signData_inward (U : BoundaryLift A b z) :
    upstairsHalf A U.label (signData U).1 (signData U).2 ⊆ piece X.val (D.side b) z :=
  Classical.choose_spec (one_inward (chosenLift_incident U))

private def toAdjacent (U : BoundaryLift A b z) : Adjacent A b :=
  ⟨(U.label, (signData U).2), by
    rw [← proj_upstairsHalf U.label (signData U).1 (signData U).2]
    rintro _ ⟨w, hw, rfl⟩
    exact piece_mem_projects (signData_inward U hw)⟩

private theorem adjacent_eq_iff (U V : BoundaryLift A b z) :
    (orbitSetoid A b z).r U V ↔ toAdjacent U = toAdjacent V := by
  rw [axis_orbit_iff_inward U V (signData_lift U) (signData_lift V)
    (signData_inward U) (signData_inward V)]
  change (toAdjacent U).val = (toAdjacent V).val ↔ toAdjacent U = toAdjacent V
  exact ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩

private theorem toAdjacent_surjective (hz : X.val.projection z ∈ D.side b) :
    Function.Surjective (toAdjacent (A := A) (b := b) (z := z)) := by
  rintro ⟨⟨i, s⟩, hi⟩
  obtain ⟨w, hw⟩ := (half_connected (A.axis i) A.positive s).nonempty
  have hp : X.val.projection w ∈ D.side b := hi (mem_image_of_mem _ hw)
  rw [← piece_projects hz (D.openSide b) (D.connectedSide b)] at hp
  obtain ⟨w', hw', hw''⟩ := hp
  obtain ⟨k, hk⟩ := (projection_eq_iff_deck X.val w w').mp hw''.symm
  have hsub : upstairsHalf A i k s ⊆ piece X.val (D.side b) z :=
    half_into_piece hw' ⟨w, hw, hk⟩
  let U : BoundaryLift A b z := ⟨i, liftedAxis A i k, ⟨k, rfl⟩, axis_frontier_of_half hsub⟩
  refine ⟨U, Subtype.ext (Prod.ext (by rfl) ?_)⟩
  have he : upstairsHalf A i (signData U).1 (signData U).2 ⊆ piece X.val (D.side b) z :=
    signData_inward U
  rw [same_axis_half i (signData_lift U) (signData U).2] at he
  exact inward_unique he hsub

/-- Orbits of lifted axes carry exactly the signed half-collar labels of
the side. Distinct signs over a self-glued cuff give distinct orbits. -/
@[no_expose] def orbitEquivAdjacent (A : Collars D) (b : Bool) (z : ℍ)
    (hz : X.val.projection z ∈ D.side b) : Orbits A b z ≃ Adjacent A b := by
  let f : Orbits A b z → Adjacent A b :=
    Quotient.lift toAdjacent (fun U V h => (adjacent_eq_iff U V).mp h)
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · intro x y
    refine Quotient.inductionOn₂ x y fun U V h => ?_
    exact Quotient.sound ((adjacent_eq_iff U V).mpr h)
  · intro y
    obtain ⟨U, hU⟩ := toAdjacent_surjective hz y
    exact ⟨Quotient.mk _ U, hU⟩

private theorem orbitEquivAdjacent_mk (U : BoundaryLift A b z)
    (hz : X.val.projection z ∈ D.side b) :
    orbitEquivAdjacent A b z hz (Quotient.mk _ U) = toAdjacent U := by
  unfold orbitEquivAdjacent
  calc
    _ = Quotient.lift toAdjacent (fun V W h => (adjacent_eq_iff V W).mp h)
        (Quotient.mk (orbitSetoid A b z) U) := Equiv.ofBijective_apply _ _ _
    _ = _ := Quotient.lift_mk _ _ U

theorem orbitEquivAdjacent_label (U : BoundaryLift A b z)
    (hz : X.val.projection z ∈ D.side b) :
    ((orbitEquivAdjacent A b z hz (Quotient.mk _ U)).val).1 = U.label := by
  simp only [orbitEquivAdjacent_mk, toAdjacent]

theorem orbitEquivAdjacent_inward (U : BoundaryLift A b z)
    (hz : X.val.projection z ∈ D.side b) :
    ∃ k : X.val.group, liftedAxis A U.label k = U.axis ∧
      upstairsHalf A U.label k ((orbitEquivAdjacent A b z hz (Quotient.mk _ U)).val.2) ⊆
        piece X.val (D.side b) z := by
  rw [orbitEquivAdjacent_mk U hz]
  exact ⟨_, signData_lift U, signData_inward U⟩

end Bolza.PaperSkeleton.MetricPants.BoundaryOrbits
