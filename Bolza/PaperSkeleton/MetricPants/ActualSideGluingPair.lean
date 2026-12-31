/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.MetricPants.ActualSideGluingCover
public import Bolza.PaperSkeleton.MetricPants.ActualSideGluingEdges

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.MetricPants.ActualSideGluingPair

open Set Topology Model Theta HyperbolicPants.Gluing
open MetricPants.ActualCollars MetricPants.CutCollarLift MetricPants.CutPieceCover
open MetricPants.CutArcLift MetricPants.LiftedSides
open ThetaFamily.DoubleAtlasGeometry (cuffIndex_ne_seamIndex)
open MetricPants.SeamLiftData MetricPants.ProjectedSeamDisjoint
open MetricPants.SeamComplementCover MetricPants.SeamChamberOrbits
open MetricPants.ActualHexagons MetricPants.ActualHexagonsFrontier
open MetricPants.ActualHexagonsWalk MetricPants.ActualHexagonsClosure
open MetricPants.LabelledSeamWalk MetricPants.AlternatingSixEdges
open MetricPants.SignedCuffPeriodCut MetricPants.SignedCuffWalkArc
open MetricPants.ActualSideGluingCover MetricPants.ActualSideGluingEdges
open scoped UpperHalfPlane

variable {X : GenusTwo} {l : Lengths} {D : PantsDecomposition X l}
variable {A : Collars D} {b : Bool} {z : ℍ}
variable {hz : X.val.projection z ∈ D.side b}
variable {q : Fin 3 ≃ Adjacent A b} {T : ∀ c : Adjacent A b, InwardLift hz c}
variable {S : Fin 3 → SeamLift A b z} {s t : Fin 3 → ℝ}
variable {side₀ side₁ : Fin 3 → Bool}

theorem not_interior_has_edge (w : ℍ) {side : Fin 3 → Bool}
    (G : ChamberHexagon (chamber S w) q T S s t side)
    (p : Piece G.hexagon)
    (hp : cutMap w G p ∉ cutInterior X.val (piece X.val (D.side b) z)) :
    ∃ j v, p.val = G.cyclic.located.walk.path j v := by
  have hc : p.val ∈ closure (chamber S w) := G.region_eq ▸ p.property
  have hn : p.val ∉ chamber S w := by
    intro hw
    exact hp ((projects_into_interior_iff X.val _ (closedPoint w G p)).mpr
      (connectedComponentIn_subset _ _ hw).1)
  obtain ⟨j, v, hv⟩ := G.cyclic.located.walk.covers p.val
    ⟨hc, fun h => hn (interior_subset h)⟩
  exact ⟨j, v, hv.symm⟩

private theorem opposite_arc_excludes_mid (B : InwardLift hz (q 0))
    (hst : s 0 < t 0) (hts : t 0 < s 0 + 1)
    {d e : Bool} (hb : d = !e) (u v : unitInterval)
    (hu : u ∈ Ioo (0 : unitInterval) 1) :
    cuffWalkArc B (s 0) (t 0) d u ≠ cuffWalkArc B (s 0) (t 0) e v := by
  intro hv
  have hv₀ : v ≠ 0 := by
    intro h
    subst v
    rw [cuffWalkArc_start, ← cuffWalkArc_start B (s 0) (t 0) d] at hv
    exact hu.1.ne' (cuffWalkArc_injective B hst hts d hv)
  have hv₁ : v ≠ 1 := by
    intro h
    subst v
    rw [cuffWalkArc_end, ← cuffWalkArc_end B (s 0) (t 0) d] at hv
    exact hu.2.ne (cuffWalkArc_injective B hst hts d hv)
  have hv' : v ∈ Ioo (0 : unitInterval) 1 :=
    ⟨lt_of_le_of_ne v.property.1 (Ne.symm hv₀), lt_of_le_of_ne v.property.2 hv₁⟩
  have hd := cuffWalkArc_open_disjoint B hst hts
  subst d
  cases e
  · exact disjoint_left.mp hd ⟨v, hv', rfl⟩ ⟨u, hu, hv⟩
  · exact disjoint_left.mp hd ⟨u, hu, rfl⟩ ⟨v, hv', hv.symm⟩

/-- Complementary walks bound distinct projected chambers. An interior
point of one cuff arc cannot be on the boundary of the opposite walk. -/
theorem projected_chambers_ne
    (w₀ w₁ : ℍ)
    (G₀ : ChamberHexagon (chamber S w₀) q T S s t side₀)
    (G₁ : ChamberHexagon (chamber S w₁) q T S s t side₁)
    (hbit : ∀ i, side₀ i = !(side₁ i))
    (hst : ∀ i, s i < t i) (hts : ∀ i, t i < s i + 1)
    (hStart : ∀ i, cuffLabel hz (S i).startAxis = q i)
    (hEnd : ∀ i, cuffLabel hz (S i).endAxis = q (i + 1))
    (hs : ∀ i, boundaryAt (T (q i)) (s i) = incoming S i)
    (ht : ∀ i, boundaryAt (T (q i)) (t i) = outgoing S i)
    (he : ∀ i, IsEmbedding (projectedSegment (S i)))
    (hd : Pairwise (fun i j => Disjoint (range (projectedSegment (S i)))
      (range (projectedSegment (S j))))) :
    projects D b z (chamber S w₀) ≠ projects D b z (chamber S w₁) := by
  intro h
  let u : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  have hu : u ∈ Ioo (0 : unitInterval) 1 := by
    change (0 : ℝ) < 1 / 2 ∧ (1 : ℝ) / 2 < 1
    norm_num
  let p₀ : Piece G₀.hexagon := ⟨G₀.cyclic.located.walk.path (cuffIndex 0) u,
    side_subset_region _ _ (side_point G₀ hst hts he _ u)⟩
  have h₀ : cutMap w₀ G₀ p₀ = cuffWalkArc (T (q 0)) (s 0) (t 0) (side₀ 0) u := by
    simpa only [walkEdge, alternate_cuff] using edge_cutMap w₀ G₀ hst hts he (cuffIndex 0) u p₀ rfl
  have hmem : cutMap w₀ G₀ p₀ ∈ signedBoundary hz (q 0) := by
    rw [h₀]
    exact cuffWalkArc_mem (T (q 0)) (s 0) (t 0) (side₀ 0) u
  have hmap : cutMap w₀ G₀ p₀ ∈ range (cutMap w₁ G₁) := by
    rw [range_cutMap, ← h, ← range_cutMap w₀ G₀]
    exact mem_range_self p₀
  obtain ⟨p₁, hp₁⟩ := hmap
  have hn₁ : cutMap w₁ G₁ p₁ ∉ cutInterior X.val (piece X.val (D.side b) z) := by
    rw [hp₁]
    exact signedBoundary_outside hz _ hmem
  obtain ⟨j, v, hv⟩ := not_interior_has_edge w₁ G₁ p₁ hn₁
  have h₁ := edge_cutMap w₁ G₁ hst hts he j v p₁ hv
  rcases cuff_or_seam j with ⟨i, rfl⟩ | ⟨i, rfl⟩
  · rw [walkEdge, alternate_cuff] at h₁
    have hv' := h₀.symm.trans (hp₁.symm.trans h₁)
    have hi : i = 0 := by
      by_contra hn
      have hmem' : cuffWalkArc (T (q 0)) (s 0) (t 0) (side₀ 0) u ∈ signedBoundary hz (q i) := by
        rw [hv']
        exact cuffWalkArc_mem (T (q i)) (s i) (t i) (side₁ i) v
      exact disjoint_left.mp (signedBoundary_disjoint hz (q.injective.ne hn)) hmem'
        (by rwa [← h₀])
    subst i
    exact opposite_arc_excludes_mid (T (q 0)) (hst 0) (hts 0) (hbit 0) u v hu hv'
  · rw [walkEdge, alternate_seam] at h₁
    have hv' : walkEdge q T S s t side₀ (cuffIndex 0) u =
        walkEdge q T S s t side₀ (seamIndex i) v := by
      simpa only [walkEdge, alternate_cuff, alternate_seam] using h₀.symm.trans (hp₁.symm.trans h₁)
    rcases walkEdge_cross q S T s t side₀ hst hts hStart hEnd hs ht hd
        (cuffIndex_ne_seamIndex 0 i) hv' with h0 | h1
    · exact hu.1.ne' h0
    · exact hu.2.ne h1

/-- A distinct pair from the exhaustive chamber list has the same union
and closure intersection, in either order. -/
theorem match_projected_pair {U₀ U₁ V₀ V₁ W L : Set (BaseCut D b z)}
    (hU : U₀ ∪ U₁ = W) (hcl : closure U₀ ∩ closure U₁ = L)
    (h₀ : V₀ = U₀ ∨ V₀ = U₁) (h₁ : V₁ = U₀ ∨ V₁ = U₁)
    (hne : V₀ ≠ V₁) : V₀ ∪ V₁ = W ∧ closure V₀ ∩ closure V₁ = L := by
  rcases h₀ with rfl | rfl <;> rcases h₁ with rfl | rfl
  · exact (hne rfl).elim
  · exact ⟨hU, hcl⟩
  · exact ⟨(union_comm _ _).trans hU, (inter_comm _ _).trans hcl⟩
  · exact (hne rfl).elim

theorem cutInterior_dense (D : PantsDecomposition X l) (b : Bool) (z : ℍ) :
    Dense (cutInterior X.val (piece X.val (D.side b) z)) := by
  let C := piece X.val (D.side b) z
  let U : Set (closure C) := Subtype.val ⁻¹' C
  have hU : Dense U := by
    intro x
    rw [IsEmbedding.subtypeVal.closure_eq_preimage_closure_image U,
      image_preimage_eq_of_subset (show C ⊆ range (Subtype.val : closure C → ℍ) by
        rw [Subtype.range_coe]
        exact subset_closure)]
    exact x.property
  intro x
  obtain ⟨p, rfl⟩ := cutProject_surjective X.val C x
  exact image_closure_subset_closure_image (cutProject_continuous X.val C)
    ⟨p, hU p, rfl⟩

end Bolza.PaperSkeleton.MetricPants.ActualSideGluingPair
