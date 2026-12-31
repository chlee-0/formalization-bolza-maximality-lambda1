/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.Theta
public import Bolza.PaperSkeleton.Straightening.Simplicity
public import Mathlib.Topology.Connected.LocallyConnected
public import Mathlib.Algebra.Group.Pointwise.Set.Basic

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.MetricPants.LiftedSides

open Set Topology Model Theta ClosedGeodesicsLoops Straightening.Simplicity
open scoped UpperHalfPlane Pointwise

/-- The connected component of the actual inverse image containing the lift. -/
def piece (X : Surface) (S : Set X.carrier) (z : ℍ) : Set ℍ :=
  connectedComponentIn (X.projection ⁻¹' S) z

variable {X : Surface} {S : Set X.carrier} {z : ℍ}

theorem piece_open (hS : IsOpen S) : IsOpen (piece X S z) :=
  (hS.preimage (projection_continuous X)).connectedComponentIn

theorem piece_mem_projects {u : ℍ} (hu : u ∈ piece X S z) : X.projection u ∈ S :=
  connectedComponentIn_subset (X.projection ⁻¹' S) z hu

theorem translate_piece (X : Surface) (S : Set X.carrier) (k : X.group) (z : ℍ) :
    (k : ℍ ≃ᵢ ℍ) '' piece X S z = piece X S ((k : ℍ ≃ᵢ ℍ) z) := by
  let e : ℍ ≃ᵢ ℍ := k
  have he (v : ℍ) : e v ∈ X.projection ⁻¹' S ↔ v ∈ X.projection ⁻¹' S := by
    simp only [mem_preimage]
    rw [projection_invariant X k v]
  by_cases hz : z ∈ X.projection ⁻¹' S
  · apply Subset.antisymm
    · have hc : IsPreconnected (e '' piece X S z) :=
        isPreconnected_connectedComponentIn.image e e.continuous.continuousOn
      refine hc.subset_connectedComponentIn (mem_image_of_mem _ (mem_connectedComponentIn hz)) ?_
      rintro _ ⟨v, hv, rfl⟩
      exact (he v).mpr (piece_mem_projects hv)
    · have H : e.symm '' piece X S (e z) ⊆ piece X S z := by
        have hc : IsPreconnected (e.symm '' piece X S (e z)) :=
          isPreconnected_connectedComponentIn.image e.symm e.symm.continuous.continuousOn
        apply hc.subset_connectedComponentIn
        · exact ⟨e z, mem_connectedComponentIn ((he z).mpr hz), e.symm_apply_apply z⟩
        · rintro _ ⟨v, hv, rfl⟩
          apply (he (e.symm v)).mp
          rw [e.apply_symm_apply]
          exact piece_mem_projects hv
      intro v hv
      exact ⟨e.symm v, H (mem_image_of_mem _ hv), e.apply_symm_apply v⟩
  · unfold piece
    rw [connectedComponentIn_eq_empty hz, connectedComponentIn_eq_empty (mt (he z).mp hz),
      image_empty]

/-- Deck motions preserving a chosen connected lift. -/
def stabilizer (X : Surface) (C : Set ℍ) : Subgroup X.group :=
  letI := ThinPartAmbientCharts.action X.group
  MulAction.stabilizer X.group C

theorem mem_stabilizer (k : X.group) (C : Set ℍ) :
    k ∈ stabilizer X C ↔ (k : ℍ ≃ᵢ ℍ) '' C = C := Iff.rfl

theorem fiber_motion_mem (k : X.group) {u v : ℍ} (hu : u ∈ piece X S z)
    (hv : v ∈ piece X S z) (h : (k : ℍ ≃ᵢ ℍ) u = v) :
    k ∈ stabilizer X (piece X S z) := by
  rw [mem_stabilizer, show piece X S z = piece X S u from connectedComponentIn_eq hu,
    translate_piece, h]
  exact (connectedComponentIn_eq hv).symm.trans (connectedComponentIn_eq hu)

theorem projection_open (X : Surface) : IsOpenMap X.projection := by
  rw [show X.projection = X.quotient ∘ ThinPartEmbeddedCollar.ambientProjection X.group from
    funext fun w => (X.projection_eq w).symm]
  exact X.quotient.isOpenMap.comp (ThinPartEmbeddedCollar.ambientProjection_open X.group)

theorem piece_projects (hz : X.projection z ∈ S) (hS : IsOpen S) (hc : IsConnected S) :
    X.projection '' piece X S z = S := by
  let U := X.projection '' piece X S z
  let J := {w : ℍ // X.projection w ∈ S ∧ X.projection w ∉ U}
  let V := ⋃ w : J, X.projection '' piece X S w.val
  have hop (w : ℍ) : IsOpen (X.projection '' piece X S w) :=
    projection_open X _ (piece_open hS)
  have hUV : Disjoint U V := by
    apply Set.disjoint_left.mpr
    intro x hx hv
    obtain ⟨w, u, hu, hux⟩ := mem_iUnion.mp hv
    obtain ⟨v, hv, hvx⟩ := hx
    obtain ⟨k, hk⟩ := (projection_eq_iff_deck X u v).mp (hux.trans hvx.symm)
    have ht : (k : ℍ ≃ᵢ ℍ) '' piece X S w.val = piece X S z := by
      rw [show piece X S w.val = piece X S u from connectedComponentIn_eq hu,
        translate_piece, hk]
      exact (connectedComponentIn_eq hv).symm
    apply w.property.2
    refine ⟨(k : ℍ ≃ᵢ ℍ) w.val, ?_, projection_invariant X k w.val⟩
    rw [← ht]
    exact mem_image_of_mem _ (mem_connectedComponentIn w.property.1)
  refine Subset.antisymm (by rintro _ ⟨u, hu, rfl⟩; exact piece_mem_projects hu) ?_
  apply hc.isPreconnected.subset_left_of_subset_union (hop z)
    (isOpen_iUnion fun w : J => hop w.val) hUV
  · intro x hx
    by_cases hin : x ∈ U
    · exact Or.inl hin
    · obtain ⟨w, rfl⟩ := projection_surjective X x
      exact Or.inr (mem_iUnion.mpr ⟨⟨w, hx, hin⟩, w, mem_connectedComponentIn hx, rfl⟩)
  · exact ⟨X.projection z, hz, z, mem_connectedComponentIn hz, rfl⟩

theorem frontier_projects_to_cuffs {Y : GenusTwo} {l : Lengths} (D : PantsDecomposition Y l)
    (b : Bool) {w z : ℍ} (hw : w ∈ frontier (piece Y.val (D.side b) z)) :
    Y.val.projection w ∈ ⋃ i, range (D.curves i).path := by
  have hx : w ∈ closure (piece Y.val (D.side b) z) := hw.1
  by_contra hn
  have hs : Y.val.projection w ∈ D.side false ∪ D.side true := by
    rw [D.complement]
    exact hn
  have hc : w ∉ piece Y.val (D.side b) z := by
    intro hc
    exact hw.2 ((piece_open (D.openSide b)).interior_eq.symm ▸ hc)
  have hsame : Y.val.projection w ∉ D.side b := by
    intro hmem
    have hu := (piece_open (D.openSide b) (z := w)).mem_nhds (mem_connectedComponentIn hmem)
    obtain ⟨v, hv₁, hv₂⟩ := mem_closure_iff_nhds.mp hx _ hu
    have hsamePiece : piece Y.val (D.side b) z = piece Y.val (D.side b) w :=
      (connectedComponentIn_eq hv₂).trans (connectedComponentIn_eq hv₁).symm
    apply hc
    rw [hsamePiece]
    exact mem_connectedComponentIn hmem
  have hother : Y.val.projection w ∈ D.side (!b) := by
    cases b
    · exact hs.resolve_left hsame
    · exact hs.resolve_right hsame
  have ho := ((D.openSide (!b)).preimage (projection_continuous Y.val)).mem_nhds hother
  obtain ⟨v, hv₁, hv₂⟩ := mem_closure_iff_nhds.mp hx _ ho
  have hv : Y.val.projection v ∈ D.side b := piece_mem_projects hv₂
  exact (by
    cases b
    · exact Set.disjoint_left.mp D.sides_disjoint hv hv₁
    · exact Set.disjoint_left.mp D.sides_disjoint hv₁ hv)

end Bolza.PaperSkeleton.MetricPants.LiftedSides
