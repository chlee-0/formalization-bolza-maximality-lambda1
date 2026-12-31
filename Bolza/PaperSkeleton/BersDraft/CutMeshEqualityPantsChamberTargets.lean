/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsSectorTarget
public import Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsLabelledTargetCaps
public import Bolza.CutMeshPlanarNormalChamberSourceDisk

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsChamberTargets

open Set Metric
open CutMeshPlanarNormalAllChamberArcs CutMeshPlanarNormalChamberSourceDisk
open CutMeshPlanarNormalDiskChambers CutMeshPlanarNormalLevelWindow
open CutMeshEqualityPantsLabelledTargetCaps CutMeshEqualityPantsSectorTarget
open CutMeshEqualityPantsCappedSectorFibresWave44 (cappedSectorAngle)

variable {ι : Type} {p q : ι → ℂ} {r : ι → ℝ}
variable {F : ∀ i, (LevelInterval (r i) × unitInterval) ≃ₜ ↥(closedBand (p i) (q i) (r i))}
variable {hr : ∀ i, 0 < r i}
variable {hR : ∀ i t u, (F i (t, u)).val ∈ sphere (0 : ℂ) 1 ↔ u = 0 ∨ u = 1}
variable {orders : ChamberOrders F hr} {capped : ChamberIndex p q r → Bool}

def chamberSignLabel (label : Fin 3 ↪ ChamberIndex p q r) : Fin 3 ↪ (ι → Bool) where
  toFun i := (label i).val
  inj' := by
    intro i j h
    exact label.injective (Subtype.ext h)

abbrev ChamberTarget (A : ChamberSourceDisk hR orders capped)
    (g : ChamberSector orders → unitInterval → unitInterval) (hm : ∀ j, Monotone (g j))
    (K : (ι → Bool) → Set ℂ) (s : ChamberIndex p q r) :=
  SectorTarget (fun j => A.angleChart ⟨s, j⟩) (capped s) (fun j => g ⟨s, j⟩)
    (fun j => hm ⟨s, j⟩) (closure (strictChamber p q r s.val)) (K s.val) (orders s).chart

/-- Select targets using the same normalized sources and the cap assigned to
each of the three cuff chambers. Chambers without a cuff are filled. -/
theorem exists_labelled_chamberTargets [Finite ι] (A : ChamberSourceDisk hR orders capped)
    (g : ChamberSector orders → unitInterval → unitInterval) (hm : ∀ j, Monotone (g j))
    (label : Fin 3 ↪ ChamberIndex p q r)
    (hlabel : ∀ s, capped s = true ↔ s ∈ range label)
    (cap : Fin 3 → Set ℂ)
    (hcap : ∀ i, IsCompact (cap i) ∧ Convex ℝ (cap i) ∧ (interior (cap i)).Nonempty)
    (hsub : ∀ i, cap i ⊆ interior (closure (strictChamber p q r (label i).val)))
    (hangle : ∀ i, ∃ (n : ℕ) (a d : Fin (n + 1) → unitInterval) (had : ∀ l, a l < d l),
      ∀ j, g ⟨label i, j⟩ =
        cappedSectorAngle a d had (orders (label i)).marks j (A.angleChart ⟨label i, j⟩))
    (s : ChamberIndex p q r) :
    Nonempty (ChamberTarget A g hm (labelledTargetCap (chamberSignLabel label) cap) s) := by
  classical
  have hc := strictChamber_closure_compact_convex p q r s.val
  by_cases hs : s ∈ range label
  · obtain ⟨i, rfl⟩ := hs
    have hb := (hlabel (label i)).mpr (mem_range_self i)
    have hset : labelledTargetCap (chamberSignLabel label) cap (label i).val = cap i :=
      labelledTargetCap_label (chamberSignLabel label) cap i
    obtain ⟨n, a, d, had, h⟩ := hangle i
    unfold ChamberTarget
    rw [hb, hset]
    exact exists_synchronized_capped_target a d had (fun j => A.angleChart ⟨label i, j⟩)
      (fun j => A.angleChart_val ⟨label i, j⟩) (fun j => g ⟨label i, j⟩)
      (fun j => hm ⟨label i, j⟩) (funext h) hc.1 hc.2 (hcap i).1
      (hcap i).2.1 (hcap i).2.2 (hsub i) (orders (label i)).chart
  · have hb : capped s = false := by
      cases he : capped s
      · rfl
      · exact (hs ((hlabel s).mp he)).elim
    have hn : s.val ∉ range (chamberSignLabel label) := by
      rintro ⟨i, hi⟩
      exact hs ⟨i, Subtype.ext hi⟩
    have hi := strictChamber_closure_interior_nonempty p q r s.val s.property
    unfold ChamberTarget
    rw [hb, labelledTargetCap_empty (chamberSignLabel label) cap hn]
    exact exists_filled_target (fun j => A.angleChart ⟨s, j⟩) (fun j => g ⟨s, j⟩)
      (fun j => hm ⟨s, j⟩) hc.1 hc.2 hi (orders s).chart

end Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsChamberTargets
