/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.MetricPants.TrimmedReferenceCores
public import Bolza.PaperSkeleton.MetricPants.ReferenceRadialPaths
public import Bolza.PaperSkeleton.MetricPants.ReferencePathJoin

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.MetricPants.ReferenceArcAttachment

open Set Topology Model Theta
open MetricPants.ActualCollars MetricPants.EndComparison MetricPants.LiftedSides
open MetricPants.CutArcLift MetricPants.CutPieceCover MetricPants.CutCollarLift
open MetricPants.CutClosedCollar MetricPants.CutCollarTails
open MetricPants.TrimmedCollarBands MetricPants.TrimmedReferenceCores MetricPants.ReferenceRadialPaths
open MetricPants.ReferenceArcContacts MetricPants.ReferencePathJoin
open scoped UpperHalfPlane

variable {X : GenusTwo} {l : Lengths} {D : PantsDecomposition X l}
variable {A : Collars D} {b : Bool} {z : ℍ}
variable {hz : X.val.projection z ∈ D.side b} {R : ℝ} {hR : R < A.width}
variable {q : Fin 3 ≃ Adjacent A b} {T : ∀ i, InwardLift hz (q i)}
variable {δ : Width} {hδ : δ.val ≤ R} {i : Fin 3}
variable {γ : C(Parameter, cutInterior X.val (piece X.val (D.side b) z))}

theorem ne_next (i : Fin 3) : i ≠ i + 1 := fun h =>
  (by decide +kernel : (0 : Fin 3) ≠ 1) (add_left_cancel ((add_zero i).trans h))

def leftPath (K : Core q T hR δ hδ i γ) :
    Path (foot (T i) hR δ hδ K.startAngle) (γ K.start).val :=
  let p := radialPath (T i) hR δ hδ K.startAngle
  { toFun := p
    continuous_toFun := p.continuous
    source' := p.source
    target' := p.target.trans K.start_contact }

def rightPath (K : Core q T hR δ hδ i γ) :
    Path (γ K.finish).val (foot (T (i + 1)) hR δ hδ K.finishAngle) :=
  let p := (radialPath (T (i + 1)) hR δ hδ K.finishAngle).symm
  { toFun := p
    continuous_toFun := p.continuous
    source' := p.source.trans K.finish_contact
    target' := p.target }

def coreMap (γ : C(Parameter, cutInterior X.val (piece X.val (D.side b) z))) :
    C(Parameter, CutPiece X.val (piece X.val (D.side b) z)) :=
  ⟨fun t => (γ t).val, continuous_subtypeVal.comp γ.continuous⟩

def corePath (K : Core q T hR δ hδ i γ) : Path (γ K.start).val (γ K.finish).val :=
  middlePath (coreMap γ) K.start K.finish K.ordered.le

/-- The trimmed middle path with its signed radial attachments. -/
def attachedPath (K : Core q T hR δ hδ i γ) :
    Path (foot (T i) hR δ hδ K.startAngle) (foot (T (i + 1)) hR δ hδ K.finishAngle) :=
  ((leftPath K).trans (corePath K)).trans (rightPath K)

theorem leftPath_range (K : Core q T hR δ hδ i γ) :
    range (leftPath K) ⊆ ray (T i) hR δ K.startAngle :=
  radialPath_range (T i) hR δ hδ K.startAngle

private theorem rightPath_range_eq (K : Core q T hR δ hδ i γ) :
    range (rightPath K) = range (radialPath (T (i + 1)) hR δ hδ K.finishAngle) :=
  Path.symm_range (radialPath (T (i + 1)) hR δ hδ K.finishAngle)

theorem rightPath_range (K : Core q T hR δ hδ i γ) :
    range (rightPath K) ⊆ ray (T (i + 1)) hR δ K.finishAngle := by
  rw [rightPath_range_eq K]
  exact radialPath_range (T (i + 1)) hR δ hδ K.finishAngle

theorem corePath_range (K : Core q T hR δ hδ i γ) {w : Cut A b z}
    (hw : w ∈ range (corePath K)) :
    ∃ t : Parameter, K.start ≤ t ∧ t ≤ K.finish ∧ (γ t).val = w := by
  obtain ⟨t, rfl⟩ := hw
  have he : (γ (affineParameter K.start K.finish K.ordered.le t)).val = corePath K t :=
    (middlePath_apply (coreMap γ) K.start K.finish K.ordered.le t).symm
  exact ⟨affineParameter K.start K.finish K.ordered.le t,
    (affineParameter_bounds K.start K.finish K.ordered.le t).1,
    (affineParameter_bounds K.start K.finish K.ordered.le t).2, he⟩

theorem attachedPath_range (K : Core q T hR δ hδ i γ) :
    range (attachedPath K) = range (leftPath K) ∪ range (corePath K) ∪ range (rightPath K) := by
  rw [attachedPath, Path.trans_range, Path.trans_range]

theorem corePath_meets_band (K : Core q T hR δ hδ i γ) (j : Fin 3) {w : Cut A b z}
    (hw : w ∈ range (corePath K)) (hband : w ∈ closedBand (T j) hR δ.val) :
    w = (γ K.start).val ∨ w = (γ K.finish).val := by
  obtain ⟨s, hs, hs', he⟩ := corePath_range K hw
  by_cases h₀ : K.start = s
  · exact Or.inl (he.symm.trans (congrArg (fun t => (γ t).val) h₀.symm))
  by_cases h₁ : s = K.finish
  · exact Or.inr (he.symm.trans (congrArg (fun t => (γ t).val) h₁))
  exact False.elim (K.avoids s (lt_of_le_of_ne hs h₀) (lt_of_le_of_ne hs' h₁) j (he.symm ▸ hband))

theorem rays_disjoint_of_ne {j k : Fin 3} (hne : j ≠ k) (θ φ : UnitAddCircle) :
    Disjoint (ray (T j) hR δ θ) (ray (T k) hR δ φ) :=
  (closedCollars_disjoint (T j) (T k) hR (fun h => hne (q.injective h))).mono
    ((ray_subset_band (T j) hR δ θ).trans (closedBand_subset_collar (T j) hR δ.val))
    ((ray_subset_band (T k) hR δ φ).trans (closedBand_subset_collar (T k) hR δ.val))

private theorem left_meets_core (K : Core q T hR δ hδ i γ)
    (w : Cut A b z) (hw : w ∈ range (leftPath K)) (hc : w ∈ range (corePath K)) :
    w = (γ K.start).val := by
  have hL := leftPath_range K hw
  rcases corePath_meets_band K i hc (ray_subset_band (T i) hR δ K.startAngle hL) with h | h
  · exact h
  · have hR' : w ∈ ray (T (i + 1)) hR δ K.finishAngle :=
      ((K.finish_contact.trans h.symm) ▸
        contact_mem_ray (T (i + 1)) hR δ hδ K.finishAngle)
    exact False.elim (disjoint_left.mp
      (rays_disjoint_of_ne (hR := hR) (T := T) (δ := δ) (ne_next i) K.startAngle K.finishAngle) hL hR')

private theorem core_meets_right (K : Core q T hR δ hδ i γ)
    (w : Cut A b z) (hc : w ∈ range (corePath K)) (hw : w ∈ range (rightPath K)) :
    w = (γ K.finish).val := by
  have hR' := rightPath_range K hw
  rcases corePath_meets_band K (i + 1) hc (ray_subset_band (T (i + 1)) hR δ K.finishAngle hR') with h | h
  · have hL : w ∈ ray (T i) hR δ K.startAngle :=
      ((K.start_contact.trans h.symm) ▸ contact_mem_ray (T i) hR δ hδ K.startAngle)
    exact False.elim (disjoint_left.mp
      (rays_disjoint_of_ne (hR := hR) (T := T) (δ := δ) (ne_next i) K.startAngle K.finishAngle) hL hR')
  · exact h

theorem attachedPath_injective (K : Core q T hR δ hδ i γ) (hγ : Function.Injective γ) :
    Function.Injective (attachedPath K) := by
  have hL : Function.Injective (leftPath K) :=
    radialPath_injective (T i) hR δ hδ K.startAngle
  have hM : Function.Injective (corePath K) :=
    middlePath_injective (coreMap γ) (fun _ _ he => hγ (Subtype.ext he)) _ _ K.ordered
  have hR' : Function.Injective (rightPath K) :=
    (radialPath_injective (T (i + 1)) hR δ hδ K.finishAngle).comp
      unitInterval.symm_involutive.injective
  apply trans_injective ((leftPath K).trans (corePath K)) (rightPath K)
    (trans_injective _ _ hL hM (left_meets_core K)) hR'
  intro w hw hwr
  rw [Path.trans_range] at hw
  rcases hw with hw | hw
  · exact False.elim (disjoint_left.mp
      (rays_disjoint_of_ne (hR := hR) (T := T) (δ := δ) (ne_next i) K.startAngle K.finishAngle)
      (leftPath_range K hw) (rightPath_range K hwr))
  · exact core_meets_right K w hw hwr

theorem attachedPath_interior (K : Core q T hR δ hδ i γ) (hγ : Function.Injective γ)
    (t : unitInterval) (ht₀ : 0 < t.val) (ht₁ : t.val < 1) :
    attachedPath K t ∈ cutInterior X.val (piece X.val (D.side b) z) := by
  have hw : attachedPath K t ∈ range (attachedPath K) := mem_range_self t
  rw [attachedPath_range] at hw
  have hi := attachedPath_injective K hγ
  rcases hw with (hL | hM) | hR'
  · rcases radialPath_range_interior_or_foot (T i) hR δ hδ K.startAngle hL with h | h
    · exact h
    · have ht := hi (h.trans (attachedPath K).source.symm)
      exact False.elim ((ne_of_gt ht₀) (congrArg Subtype.val ht))
  · obtain ⟨s, _, _, hs⟩ := corePath_range K hM
    exact hs ▸ (γ s).property
  · rw [rightPath_range_eq K] at hR'
    rcases radialPath_range_interior_or_foot (T (i + 1)) hR δ hδ K.finishAngle hR' with h | h
    · exact h
    · have ht := hi (h.trans (attachedPath K).target.symm)
      exact False.elim ((ne_of_lt ht₁) (congrArg Subtype.val ht))

end Bolza.PaperSkeleton.MetricPants.ReferenceArcAttachment
