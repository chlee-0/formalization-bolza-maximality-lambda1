/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.MetricPants.ReferenceArcContacts
public import Bolza.PaperSkeleton.MetricPants.OpenReferenceArcs
public import Bolza.PaperSkeleton.MetricPants.TrimmedCollarBands
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.MetricPants.TrimmedReferenceCores

open Set Topology Model Theta
open MetricPants.ActualCollars MetricPants.ActualEnds MetricPants.EndComparison
open MetricPants.CutArcLift MetricPants.CutSideHomeomorph MetricPants.LiftedSides
open MetricPants.CutCollarLift MetricPants.CutClosedCollar MetricPants.CutCollarTails
open MetricPants.OpenReferenceArcs MetricPants.ReferenceArcContacts MetricPants.TrimmedCollarBands
open scoped UpperHalfPlane

variable {X : GenusTwo} {l : Lengths} {D : PantsDecomposition X l}
variable {A : Collars D} {b : Bool} {z : ℍ}
variable {hz : X.val.projection z ∈ D.side b} {R : ℝ}

/-- The compact middle of one open arc after trimming at the common
radius. Both contacts retain their actual angular coordinates. -/
structure Core (q : Fin 3 ≃ Adjacent A b) (T : ∀ i, InwardLift hz (q i))
    (hR : R < A.width) (δ : Width) (hδ : δ.val ≤ R) (i : Fin 3)
    (γ : C(Parameter, cutInterior X.val (piece X.val (D.side b) z))) where
  start : Parameter
  finish : Parameter
  ordered : start < finish
  startAngle : UnitAddCircle
  finishAngle : UnitAddCircle
  start_contact : closedCollar (T i) hR (⟨δ.val, δ.property.le, hδ⟩, startAngle) = (γ start).val
  finish_contact : closedCollar (T (i + 1)) hR (⟨δ.val, δ.property.le, hδ⟩, finishAngle) = (γ finish).val
  avoids : ∀ t : Parameter, start < t → t < finish → ∀ j,
    (γ t).val ∉ closedBand (T j) hR δ.val

private theorem tail_window {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) :
    ∃ a b : Parameter, a < b ∧ a.val < ε ∧ 1 - η < b.val := by
  let s : ℝ := min ε (1 / 2) / 2
  let t : ℝ := min η (1 / 2) / 2
  have hs : 0 < s := half_pos (lt_min hε (by norm_num))
  have ht : 0 < t := half_pos (lt_min hη (by norm_num))
  have hs' : s ≤ 1 / 4 := by dsimp [s]; linarith only [min_le_right ε (1 / 2 : ℝ)]
  have ht' : t ≤ 1 / 4 := by dsimp [t]; linarith only [min_le_right η (1 / 2 : ℝ)]
  let a : Parameter := ⟨s, hs, by linarith only [hs']⟩
  let b : Parameter := ⟨1 - t, by linarith only [ht'], by linarith only [ht]⟩
  refine ⟨a, b, ?_, ?_, ?_⟩
  · change s < 1 - t
    linarith only [hs', ht']
  · change s < ε
    dsimp [s]
    linarith only [min_le_left ε (1 / 2 : ℝ), hε]
  · change 1 - η < 1 - t
    dsimp [t]
    linarith only [min_le_left η (1 / 2 : ℝ), hη]

private theorem left_sample (a : Parameter) {ε : ℝ} (hε : 0 < ε) :
    ∃ t : Parameter, t ≤ a ∧ t.val < ε := by
  have h : 0 < min a.val ε := lt_min a.property.1 hε
  obtain ⟨u, hu, hu'⟩ := exists_between h
  have hle : u < a.val := hu'.trans_le (min_le_left _ _)
  exact ⟨⟨u, hu, hle.trans a.property.2⟩, hle.le, hu'.trans_le (min_le_right _ _)⟩

private theorem right_sample (b : Parameter) {ε : ℝ} (hε : 0 < ε) :
    ∃ t : Parameter, b ≤ t ∧ 1 - ε < t.val := by
  have h : max b.val (1 - ε) < 1 := max_lt b.property.2 (sub_lt_self _ hε)
  obtain ⟨u, hu, hu'⟩ := exists_between h
  have hle : b.val < u := (le_max_left _ _).trans_lt hu
  exact ⟨⟨u, b.property.1.trans hle, hu'⟩, hle.le, (le_max_right _ _).trans_lt hu⟩

private theorem left_contact_coordinate {q : Adjacent A b} (T : InwardLift hz q)
    (hR : R < A.width) (δ : Width) (hδ : δ.val ≤ R)
    (γ : C(Parameter, cutInterior X.val (piece X.val (D.side b) z)))
    {u a : Parameter} (hua : u < a) (hu : (γ u).val ∈ closedBand T hR δ.val)
    (havoid : ∀ t : Parameter, u < t → t ≤ a → (γ t).val ∉ closedBand T hR δ.val) :
    ∃ θ : UnitAddCircle, closedCollar T hR (⟨δ.val, δ.property.le, hδ⟩, θ) = (γ u).val := by
  let S := sideHomeomorph X.val hz (D.openSide b) (D.connectedSide b)
  let U : Set Parameter := (S ∘ γ) ⁻¹' actualTail A b δ q
  have hU : IsOpen U := ((actualEnds A b).open_tail δ q).preimage (S.continuous.comp γ.continuous)
  have hsub : U ⊆ (fun t => (γ t).val) ⁻¹' closedBand T hR δ.val :=
    fun t ht => tail_into_closedBand T hR δ hδ (γ t) ht
  exact closedBand_outer_coordinate T hR δ hδ (γ u) hu
    (last_contact_not_open hU hsub hua havoid)

private theorem right_contact_coordinate {q : Adjacent A b} (T : InwardLift hz q)
    (hR : R < A.width) (δ : Width) (hδ : δ.val ≤ R)
    (γ : C(Parameter, cutInterior X.val (piece X.val (D.side b) z)))
    {d v : Parameter} (hdv : d < v) (hv : (γ v).val ∈ closedBand T hR δ.val)
    (havoid : ∀ t : Parameter, d ≤ t → t < v → (γ t).val ∉ closedBand T hR δ.val) :
    ∃ θ : UnitAddCircle, closedCollar T hR (⟨δ.val, δ.property.le, hδ⟩, θ) = (γ v).val := by
  let S := sideHomeomorph X.val hz (D.openSide b) (D.connectedSide b)
  let U : Set Parameter := (S ∘ γ) ⁻¹' actualTail A b δ q
  have hU : IsOpen U := ((actualEnds A b).open_tail δ q).preimage (S.continuous.comp γ.continuous)
  have hsub : U ⊆ (fun t => (γ t).val) ⁻¹' closedBand T hR δ.val :=
    fun t ht => tail_into_closedBand T hR δ hδ (γ t) ht
  exact closedBand_outer_coordinate T hR δ hδ (γ v) hv
    (first_contact_not_open hU hsub hdv havoid)

private theorem trim_one (q : Fin 3 ≃ Adjacent A b) (T : ∀ i, InwardLift hz (q i))
    (hR : R < A.width) (δ : Width) (hδ : δ.val ≤ R) (i : Fin 3)
    (γ : C(Parameter, cutInterior X.val (piece X.val (D.side b) z)))
    (a d : Parameter) (had : a < d)
    (hleft : ∀ t : Parameter, t ≤ a → (γ t).val ∈ range (closedCollar (T i) hR))
    (hright : ∀ t : Parameter, d ≤ t → (γ t).val ∈ range (closedCollar (T (i + 1)) hR))
    (hmiddle : ∀ t : Parameter, a ≤ t → t ≤ d → ∀ j, (γ t).val ∉ closedBand (T j) hR δ.val)
    (hstart : ∃ ε > 0, ∀ t : Parameter, t.val < ε → (γ t).val ∈ closedBand (T i) hR δ.val)
    (hfinish : ∃ ε > 0, ∀ t : Parameter, 1 - ε < t.val →
      (γ t).val ∈ closedBand (T (i + 1)) hR δ.val) :
    Nonempty (Core q T hR δ hδ i γ) := by
  obtain ⟨ε, hε, hs⟩ := hstart
  obtain ⟨η, hη, hf⟩ := hfinish
  obtain ⟨s, hsa, hsε⟩ := left_sample a hε
  obtain ⟨t, hdt, htη⟩ := right_sample d hη
  have hγ : Continuous (fun x => (γ x).val) := continuous_subtypeVal.comp γ.continuous
  obtain ⟨u, _, hua, hu, hu'⟩ := last_contact
    ((closedBand_isClosed (T i) hR δ.val).preimage hγ) hsa (hs s hsε)
    (hmiddle a le_rfl had.le i)
  obtain ⟨v, hdv, _, hv, hv'⟩ := first_contact
    ((closedBand_isClosed (T (i + 1)) hR δ.val).preimage hγ) hdt
    (hmiddle d had.le le_rfl (i + 1)) (hf t htη)
  obtain ⟨α, hα⟩ := left_contact_coordinate (T i) hR δ hδ γ hua hu hu'
  obtain ⟨β, hβ⟩ := right_contact_coordinate (T (i + 1)) hR δ hδ γ hdv hv hv'
  refine ⟨⟨u, v, hua.trans (had.trans hdv), α, β, hα, hβ, ?_⟩⟩
  intro x hux hxv j hxj
  have hxj' := closedBand_subset_collar (T j) hR δ.val hxj
  by_cases hxa : x ≤ a
  · by_cases e : i = j
    · subst j
      exact hu' x hux hxa hxj
    · exact disjoint_left.mp
        (closedCollars_disjoint (T i) (T j) hR (fun h => e (q.injective h)))
        (hleft x hxa) hxj'
  by_cases hdx : d ≤ x
  · by_cases e : i + 1 = j
    · rw [← e] at hxj
      exact hv' x hdx hxv hxj
    · exact disjoint_left.mp
        (closedCollars_disjoint (T (i + 1)) (T j) hR (fun h => e (q.injective h)))
        (hright x hdx) hxj'
  exact hmiddle x (le_of_lt (lt_of_not_ge hxa)) (le_of_lt (lt_of_not_ge hdx)) j hxj

private theorem choose_width (q : Fin 3 ≃ Adjacent A b) (T : ∀ i, InwardLift hz (q i))
    (hR : R < A.width) (hR₀ : 0 < R)
    (γ : Fin 3 → C(Parameter, cutInterior X.val (piece X.val (D.side b) z)))
    (a d : Fin 3 → Parameter) :
    ∃ (δ : Width), δ.val ≤ R ∧
      ∀ i (t : Parameter), a i ≤ t → t ≤ d i → ∀ j, (γ i t).val ∉ closedBand (T j) hR δ.val := by
  let S := sideHomeomorph X.val hz (D.openSide b) (D.connectedSide b)
  let K : Set (D.side b) := ⋃ i, (S ∘ γ i) '' Icc (a i) (d i)
  have hK : IsCompact K := isCompact_iUnion fun i =>
    (parameter_Icc_compact (a i) (d i)).image (S.continuous.comp (γ i).continuous)
  obtain ⟨r, hr⟩ := (actualEnds A b).escapes K hK
  let τ : Width := ⟨min R r.val, lt_min hR₀ r.property⟩
  let δ : Width := ⟨τ.val / 2, half_pos τ.property⟩
  have hτ : τ.val ≤ R := min_le_left _ _
  have hτr : τ ≤ r := by
    change min R r.val ≤ r.val
    exact min_le_right R r.val
  have hδ : δ.val < τ.val := half_lt_self τ.property
  refine ⟨δ, hδ.le.trans hτ, ?_⟩
  intro i t h₀ h₁ j hj
  have ht := closedBand_into_wider_tail (T j) hR τ hτ hδ (γ i t) hj
  exact disjoint_left.mp hr
    (mem_iUnion.mpr ⟨q j, (actualEnds A b).monotone_tail (q j) hτr ht⟩)
    (mem_iUnion.mpr ⟨i, mem_image_of_mem (S ∘ γ i) ⟨h₀, h₁⟩⟩)

/-- Choose a common small radius and trim all three open arcs at the
first and last contacts with those closed collars. -/
theorem exists_trimmed_cores (A : Collars D) (b : Bool) (z : ℍ)
    (hz : X.val.projection z ∈ D.side b) {R : ℝ} (hR : R < A.width) (hR₀ : 0 < R) :
    ∃ (q : Fin 3 ≃ Adjacent A b) (T : ∀ i, InwardLift hz (q i))
      (γ : Fin 3 → C(Parameter, cutInterior X.val (piece X.val (D.side b) z)))
      (δ : Width) (hδ : δ.val ≤ R),
      (∀ i, Function.Injective (γ i)) ∧
      (Pairwise fun i j => Disjoint (range (γ i)) (range (γ j))) ∧
      Nonempty (∀ i, Core q T hR δ hδ i (γ i)) := by
  classical
  obtain ⟨q, T, γ, hγi, hγd, hnear⟩ := exists_open_reference_arcs A b z hz hR
  let Rw : Width := ⟨R, hR₀⟩
  have hw (i : Fin 3) : ∃ a d : Parameter, a < d ∧
      (∀ t : Parameter, t ≤ a → (γ i t).val ∈ range (closedCollar (T i) hR)) ∧
      (∀ t : Parameter, d ≤ t → (γ i t).val ∈ range (closedCollar (T (i + 1)) hR)) := by
    obtain ⟨⟨ε, hε, hs⟩, ⟨η, hη, hf⟩⟩ := hnear Rw le_rfl i
    obtain ⟨a, d, had, ha, hd⟩ := tail_window hε hη
    refine ⟨a, d, had, ?_, ?_⟩
    · intro t hta
      obtain ⟨u, _, _, hu⟩ := hs t (lt_of_le_of_lt (show t.val ≤ a.val from hta) ha)
      exact ⟨u, hu⟩
    · intro t hdt
      obtain ⟨u, _, _, hu⟩ := hf t (hd.trans_le (show d.val ≤ t.val from hdt))
      exact ⟨u, hu⟩
  choose a d hwin using hw
  obtain ⟨δ, hδ, hmid⟩ := choose_width q T hR hR₀ γ a d
  have hc (i : Fin 3) : Nonempty (Core q T hR δ hδ i (γ i)) := by
    obtain ⟨had, hleft, hright⟩ := hwin i
    obtain ⟨⟨ε, hε, hs⟩, ⟨η, hη, hf⟩⟩ := hnear δ hδ i
    refine trim_one q T hR δ hδ i (γ i) (a i) (d i) had hleft hright (hmid i)
      ⟨ε, hε, ?_⟩ ⟨η, hη, ?_⟩
    · intro t ht
      obtain ⟨u, _, hu, he⟩ := hs t ht
      exact ⟨u, hu.le, he⟩
    · intro t ht
      obtain ⟨u, _, hu, he⟩ := hf t ht
      exact ⟨u, hu.le, he⟩
  exact ⟨q, T, γ, δ, hδ, hγi, hγd, ⟨fun i => Classical.choice (hc i)⟩⟩

end Bolza.PaperSkeleton.MetricPants.TrimmedReferenceCores
