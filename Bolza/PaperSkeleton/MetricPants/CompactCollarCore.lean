/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.MetricPants.SignedCollarBoundary
public import Mathlib.Topology.LocallyFinite

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.MetricPants.CompactCollarCore

open Set Topology Model Theta
open MetricPants.ActualCollars MetricPants.ActualEnds MetricPants.EndComparison MetricPants.LiftedSides
open MetricPants.CutPieceCover MetricPants.CutArcLift MetricPants.CutSideHomeomorph
open MetricPants.CutCollarLift MetricPants.CutClosedCollar MetricPants.CutCollarTails
open MetricPants.SignedCollarBoundary MetricPants.SignedCuffPeriodCut
open scoped UpperHalfPlane

variable {X : GenusTwo} {l : Lengths} {D : PantsDecomposition X l}
variable {A : Collars D} {b : Bool} {z : ℍ}
variable {hz : X.val.projection z ∈ D.side b} {R : ℝ}

local instance compactCoreAdjacentFinite : Finite (Adjacent A b) :=
  Finite.of_injective (fun q : Adjacent A b => q.val) Subtype.val_injective

abbrev CutInterior (A : Collars D) (b : Bool) (z : ℍ) :=
  cutInterior X.val (piece X.val (D.side b) z)

def view (hz : X.val.projection z ∈ D.side b) : CutInterior A b z ≃ₜ D.side b :=
  sideHomeomorph X.val hz (D.openSide b) (D.connectedSide b)

def sideCore (A : Collars D) (b : Bool) (δ : Width) : Set (D.side b) :=
  (⋃ q : Adjacent A b, actualTail A b δ q)ᶜ

def cutCore (hz : X.val.projection z ∈ D.side b) (δ : Width) : Set (Cut A b z) :=
  (fun p : D.side b => ((view (A := A) hz).symm p).val) '' sideCore A b δ

theorem cutCore_compact (hz : X.val.projection z ∈ D.side b) (δ : Width) :
    IsCompact (cutCore (A := A) hz δ) :=
  ((actualEnds A b).compact_core δ).image (continuous_subtypeVal.comp (view (A := A) hz).symm.continuous)

theorem cutCore_subset_interior (hz : X.val.projection z ∈ D.side b) (δ : Width) :
    cutCore (A := A) hz δ ⊆ CutInterior A b z := by
  rintro _ ⟨p, _, rfl⟩
  exact ((view (A := A) hz).symm p).property

theorem interior_mem_cutCore_iff (hz : X.val.projection z ∈ D.side b) (δ : Width)
    (p : CutInterior A b z) : p.val ∈ cutCore (A := A) hz δ ↔ view (A := A) hz p ∈ sideCore A b δ := by
  constructor
  · rintro ⟨x, hx, he⟩
    have h : (view (A := A) hz).symm x = p := Subtype.ext he
    have he' : x = view (A := A) hz p :=
      ((view (A := A) hz).apply_symm_apply x).symm.trans (congrArg (view (A := A) hz) h)
    exact he' ▸ hx
  · intro h
    exact ⟨view (A := A) hz p, h, congrArg Subtype.val ((view (A := A) hz).symm_apply_apply p)⟩

/-- On each closed collar the core has exactly the indicated lower
radial bound. This uses disjointness with all other signed collars. -/
theorem closedCollar_mem_cutCore_iff (T : ∀ q : Adjacent A b, InwardLift hz q)
    (hR : R < A.width) (δ : Width) (hδ : δ.val ≤ R)
    (q : Adjacent A b) (u : Icc (0 : ℝ) R × UnitAddCircle) :
    closedCollar (T q) hR u ∈ cutCore (A := A) hz δ ↔ δ.val ≤ u.1.val := by
  constructor
  · intro hu
    have hin := cutCore_subset_interior (A := A) hz δ hu
    have hpos : 0 < u.1.val := by
      rcases u.1.property.1.eq_or_lt with he | hp
      · exact False.elim (signedBoundary_outside hz q (closedCollar_boundary (T q) hR u he.symm) hin)
      · exact hp
    apply le_of_not_gt
    intro hlt
    let p : CutInterior A b z := ⟨closedCollar (T q) hR u, hin⟩
    have hcore : view (A := A) hz p ∉ ⋃ j : Adjacent A b, actualTail A b δ j :=
      (interior_mem_cutCore_iff hz δ p).mp hu
    exact hcore (mem_iUnion.mpr ⟨q, positive_closedCollar_into_actualTail (T q) hR δ hδ u hpos hlt⟩)
  · intro hu
    let p : CutInterior A b z :=
      ⟨closedCollar (T q) hR u, closedCollar_positive (T q) hR u (δ.property.trans_le hu)⟩
    apply (interior_mem_cutCore_iff hz δ p).mpr
    intro htail
    obtain ⟨j, hj⟩ := mem_iUnion.mp htail
    obtain ⟨v, _, hv, he⟩ := actualTail_into_closedCollar (T j) hR δ hδ p hj
    change closedCollar (T j) hR v = closedCollar (T q) hR u at he
    by_cases h : j = q
    · subst j
      have huv := (closedCollar_embedding (T q) hR).injective he
      have hval : v.1.val = u.1.val := congrArg (fun w : Icc (0 : ℝ) R × UnitAddCircle => w.1.val) huv
      exact (not_lt_of_ge hu) (hval ▸ hv)
    · exact disjoint_left.mp (closedCollars_disjoint (T j) (T q) hR h)
        ⟨v, he⟩ (mem_range_self u)

/-- The compact core at radius R and the three closed R-collars
cover the actual closed cut. -/
theorem cutCore_union_collars (T : ∀ q : Adjacent A b, InwardLift hz q)
    (R : Width) (hR : R.val < A.width) :
    cutCore (A := A) hz R ∪ (⋃ q, range (closedCollar (T q) hR)) = univ := by
  apply eq_univ_of_forall
  intro p
  by_cases hp : p ∈ CutInterior A b z
  · let v : CutInterior A b z := ⟨p, hp⟩
    by_cases hv : view (A := A) hz v ∈ sideCore A b R
    · exact Or.inl ((interior_mem_cutCore_iff hz R v).mpr hv)
    · have ht : view (A := A) hz v ∈ ⋃ q : Adjacent A b, actualTail A b R q :=
        not_not.mp hv
      obtain ⟨q, hq⟩ := mem_iUnion.mp ht
      obtain ⟨u, _, _, hu⟩ := actualTail_into_closedCollar (T q) hR R le_rfl v hq
      exact Or.inr (mem_iUnion.mpr ⟨q, u, hu⟩)
  · obtain ⟨q, hq⟩ := cut_outside_interior_signed hz p hp
    obtain ⟨t, ht⟩ := (mem_signedBoundary_iff (T q) p).mp hq
    let r : Icc (0 : ℝ) R.val := ⟨0, le_rfl, R.property.le⟩
    exact Or.inr (mem_iUnion.mpr ⟨q, (r, (t : UnitAddCircle)),
      (closedCollar_at_zero (T q) hR r rfl t).trans ht⟩)

theorem cut_compact (T : ∀ q : Adjacent A b, InwardLift hz q)
    (R : Width) (hR : R.val < A.width) : IsCompact (univ : Set (Cut A b z)) := by
  rw [← cutCore_union_collars T R hR]
  exact (cutCore_compact (A := A) hz R).union
    (isCompact_iUnion (fun q => isCompact_range (closedCollar_embedding (T q) hR).continuous))

end Bolza.PaperSkeleton.MetricPants.CompactCollarCore
