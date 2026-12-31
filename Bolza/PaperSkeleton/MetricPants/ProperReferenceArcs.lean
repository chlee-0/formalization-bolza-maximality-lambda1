/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.MetricPants.ReferenceArcAttachment

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.MetricPants.ProperReferenceArcs

open Set Topology Model Theta
open MetricPants.ActualCollars MetricPants.LiftedSides MetricPants.CutArcLift
open MetricPants.CutCollarLift MetricPants.CutClosedCollar MetricPants.EndComparison
open MetricPants.TrimmedReferenceCores MetricPants.ReferenceArcContacts MetricPants.ReferenceRadialPaths
open MetricPants.ReferenceArcAttachment
open scoped UpperHalfPlane

variable {X : GenusTwo} {l : Lengths} {D : PantsDecomposition X l}
variable {A : Collars D} {b : Bool} {z : ℍ}
variable {hz : X.val.projection z ∈ D.side b} {R : ℝ} {hR : R < A.width}
variable {q : Fin 3 ≃ Adjacent A b} {T : ∀ i, InwardLift hz (q i)}
variable {δ : Width} {hδ : δ.val ≤ R} {i j : Fin 3}
variable {γ η : C(Parameter, cutInterior X.val (piece X.val (D.side b) z))}

private theorem ray_contacts_agree {θ φ : UnitAddCircle} {w : Cut A b z}
    (hw : w ∈ ray (T i) hR δ θ) (hw' : w ∈ ray (T j) hR δ φ) :
    contact (T i) hR δ hδ θ = contact (T j) hR δ hδ φ := by
  by_cases he : i = j
  · subst j
    exact congrArg (contact (T i) hR δ hδ) (ray_angle_eq (T i) hR δ hw hw')
  · exact False.elim (disjoint_left.mp (rays_disjoint_of_ne (T := T) (hR := hR) (δ := δ) he θ φ) hw hw')

private theorem core_contact_of_ray (K : Core q T hR δ hδ i γ)
    (j : Fin 3) {θ : UnitAddCircle} {w : Cut A b z}
    (hw : w ∈ range (corePath K)) (hr : w ∈ ray (T j) hR δ θ) :
    ∃ t : Parameter, (γ t).val = contact (T j) hR δ hδ θ := by
  rcases corePath_meets_band K j hw (ray_subset_band (T j) hR δ θ hr) with h | h
  · have hu : w ∈ ray (T i) hR δ K.startAngle :=
      (K.start_contact.trans h.symm) ▸ contact_mem_ray (T i) hR δ hδ K.startAngle
    exact ⟨K.start, K.start_contact.symm.trans (ray_contacts_agree (hδ := hδ) hu hr)⟩
  · have hv : w ∈ ray (T (i + 1)) hR δ K.finishAngle :=
      (K.finish_contact.trans h.symm) ▸ contact_mem_ray (T (i + 1)) hR δ hδ K.finishAngle
    exact ⟨K.finish, K.finish_contact.symm.trans (ray_contacts_agree (hδ := hδ) hv hr)⟩

private theorem attached_point_cases (K : Core q T hR δ hδ i γ) {w : Cut A b z}
    (hw : w ∈ range (attachedPath K)) :
    w ∈ range (corePath K) ∨
      ∃ (j : Fin 3) (θ : UnitAddCircle) (t : Parameter),
        w ∈ ray (T j) hR δ θ ∧ (γ t).val = contact (T j) hR δ hδ θ := by
  rw [attachedPath_range] at hw
  rcases hw with (hL | hM) | hR'
  · exact Or.inr ⟨i, K.startAngle, K.start, leftPath_range K hL, K.start_contact.symm⟩
  · exact Or.inl hM
  · exact Or.inr ⟨i + 1, K.finishAngle, K.finish, rightPath_range K hR', K.finish_contact.symm⟩

/-- Distinct open arcs remain disjoint after trimming and radial
attachment, including where they approach the same signed cuff. -/
theorem attachedPaths_disjoint (K : Core q T hR δ hδ i γ) (L : Core q T hR δ hδ j η)
    (hd : Disjoint (range γ) (range η)) : Disjoint (range (attachedPath K)) (range (attachedPath L)) := by
  have hne (s t : Parameter) (he : (γ s).val = (η t).val) : False :=
    disjoint_left.mp hd (mem_range_self s) ⟨t, (Subtype.ext he).symm⟩
  apply disjoint_left.mpr
  intro w hw hw'
  rcases attached_point_cases K hw with hs | ⟨k, θ, s, hrs, hcs⟩
  · rcases attached_point_cases L hw' with ht | ⟨m, φ, t, hrt, hct⟩
    · obtain ⟨s, _, _, he⟩ := corePath_range K hs
      obtain ⟨t, _, _, he'⟩ := corePath_range L ht
      exact hne s t (he.trans he'.symm)
    · obtain ⟨s, he⟩ := core_contact_of_ray K m hs hrt
      exact hne s t (he.trans hct.symm)
  · rcases attached_point_cases L hw' with ht | ⟨m, φ, t, hrt, hct⟩
    · obtain ⟨t, he⟩ := core_contact_of_ray L k ht hrs
      exact hne s t (hcs.trans he.symm)
    · exact hne s t (hcs.trans ((ray_contacts_agree (hδ := hδ) hrs hrt).trans hct.symm))

/-- A cyclic system of three proper embedded reference arcs in the
actual closed cut. Each signed cuff is used at two distinct feet. -/
theorem exists_proper_reference_arcs (A : Collars D) (b : Bool) (z : ℍ)
    (hz : X.val.projection z ∈ D.side b) :
    ∃ (q : Fin 3 ≃ Adjacent A b) (α : Fin 3 → C(unitInterval, Cut A b z)),
      (∀ i, Function.Injective (α i)) ∧
      (∀ i, α i 0 ∈ signedBoundary hz (q i)) ∧
      (∀ i, α i 1 ∈ signedBoundary hz (q (i + 1))) ∧
      (∀ i (t : unitInterval), 0 < t.val → t.val < 1 →
        α i t ∈ cutInterior X.val (piece X.val (D.side b) z)) ∧
      Pairwise fun i j => Disjoint (range (α i)) (range (α j)) := by
  obtain ⟨q, T, γ, δ, hδ, hγi, hγd, ⟨K⟩⟩ :=
    exists_trimmed_cores A b z hz (half_lt_self A.positive) (half_pos A.positive)
  let α : Fin 3 → C(unitInterval, Cut A b z) := fun i => (attachedPath (K i)).toContinuousMap
  refine ⟨q, α, fun i => attachedPath_injective (K i) (hγi i), ?_, ?_, ?_, ?_⟩
  · intro i
    change attachedPath (K i) 0 ∈ signedBoundary hz (q i)
    rw [(attachedPath (K i)).source]
    exact foot_mem_boundary (T i) _ δ hδ (K i).startAngle
  · intro i
    change attachedPath (K i) 1 ∈ signedBoundary hz (q (i + 1))
    rw [(attachedPath (K i)).target]
    exact foot_mem_boundary (T (i + 1)) _ δ hδ (K i).finishAngle
  · exact fun i t ht₀ ht₁ => attachedPath_interior (K i) (hγi i) t ht₀ ht₁
  · intro i j hij
    exact attachedPaths_disjoint (K i) (K j) (hγd hij)

end Bolza.PaperSkeleton.MetricPants.ProperReferenceArcs
