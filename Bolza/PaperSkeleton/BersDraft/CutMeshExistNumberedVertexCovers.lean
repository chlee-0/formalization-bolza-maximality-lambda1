/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.CutMeshExistDevelopedVertexStrata
public import Bolza.PaperSkeleton.BersDraft.CutMeshExistNumberedVertexLifts

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.CutMeshExistNumberedVertexCovers

open Set Metric Topology Model Geodesics
open CutMeshPolygonMarks CutMeshExistRefinedFaces CutMeshExistRefinedFaceLabels
open CutMeshExistRefinedGraphCover CutMeshExistDevelopedVertexStrata
open CutMeshExistNumberedCuffCycles CutMeshExistNumberedVertexLifts CutMeshExistSignedLiftCover
open CutTopologyCuffAxes CutTopologyCuffCylinder CutTopologyCutCore CutTopologyCutPieces
open CutTopologySignedEdgeCopies CutTopologySignedTubeExtension
open scoped UpperHalfPlane

variable {X : Surface} {c : Fin 3 → SimpleGeodesic X}
variable {A : CuffAxes c} {D : CuffCollars c} {o : ℍ}
variable {P : MarkedPolygonFamily A D o} {k : Fin P.core.count} {n v : ℕ}

abbrev NumberedOccurrence (ν : refinedVertexLabels P k n ≃ Fin v) (a : Fin v) :=
  {p : RefinedFace P k n × Fin 3 // numberedRefinedCorner ν p.1 p.2 = a}

/-- Graph incidence at a numbered vertex recovers an occurrence of
that same number, at any common refinement depth. -/
theorem numbered_corner_of_graph (ν : refinedVertexLabels P k n ≃ Fin v) (a : Fin v)
    {t : RefinedFace P k n} {g : X.group} {z : ℍ}
    (h : (z, (ν.symm a).val) ∈ refinedGraph t g) :
    ∃ j : Fin 3, numberedRefinedCorner ν t j = a ∧
      (g : ℍ ≃ᵢ ℍ) (nativeCorner t.2.val j) = z := by
  obtain ⟨⟨s, i⟩, he⟩ := (ν.symm a).property
  change refinedCornerImage s i = (ν.symm a).val at he
  obtain ⟨j, hj, hj'⟩ := developed_corner_of_graph s i (he.symm ▸ h)
  refine ⟨j, ?_, hj⟩
  apply ν.symm.injective
  apply Subtype.ext
  exact (numberedRefinedCorner_point ν t j).trans (hj'.trans he)

/-- The numbered corner occurrences of an actual interior vertex fill a
native ball, even at an original slot or original fan vertex. -/
theorem exists_numberedInterior_cover (ν : refinedVertexLabels P k n ≃ Fin v) (a : Fin v)
    (z : ℍ) (hz : X.projection z ∈ cuffComplement c)
    (ha : (ν.symm a).val = (P.core.compression ⟨X.projection z, hz⟩).val)
    (hside : X.projection z ∈ side P.core k) :
    ∃ g : NumberedOccurrence ν a → X.group,
      (∀ p, (g p : ℍ ≃ᵢ ℍ) (nativeCorner p.val.1.2.val p.val.2) = z) ∧
      ∃ r > 0, ∀ u ∈ ball z r, ∃ p : NumberedOccurrence ν a,
        u ∈ (g p : ℍ ≃ᵢ ℍ) '' p.val.1.2.val.region := by
  let hg (p : NumberedOccurrence ν a) :=
    numberedInterior_corner_development ν a z hz ha p.val.1 p.val.2 p.property
  let g (p : NumberedOccurrence ν a) : X.group := (hg p).exists.choose
  have hcenter (p : NumberedOccurrence ν a) :
      (g p : ℍ ≃ᵢ ℍ) (nativeCorner p.val.1.2.val p.val.2) = z := (hg p).exists.choose_spec.1
  obtain ⟨_, r, hr, hcover⟩ := exists_refinedInterior_developed_cover P k n z hside
  refine ⟨g, hcenter, r, hr, fun u hu => ?_⟩
  obtain ⟨t, j, hj, hu'⟩ := hcover u hu
  have hj' : (z, (ν.symm a).val) ∈ refinedGraph t j := ha.symm ▸ hj
  obtain ⟨i, hi, hji⟩ := numbered_corner_of_graph ν a hj'
  let p : NumberedOccurrence ν a := ⟨(t, i), hi⟩
  have he : j = g p := Straightening.AxisTranslations.deck_eval_injective X _ (hji.trans (hcenter p).symm)
  exact ⟨p, he ▸ hu'⟩

/-- At a signed cut vertex the numbered occurrences cover the relative
native ball of its closed bank. Each chosen deck map is centered using
the common signed cut image. -/
theorem exists_numberedSigned_cover (ν : refinedVertexLabels P k n ≃ Fin v) (a : Fin v)
    (b : Fin 3 × Bool) (z : signedLiftDomain D b)
    (hz : X.projection z.val ∈ range (c b.1).path)
    (ha : (ν.symm a).val = signedCuffPoint D b.1 b.2 ⟨X.projection z.val, hz⟩)
    (hk : (ν.symm a).val ∈ P.core.piece k) :
    ∃ g : NumberedOccurrence ν a → X.group,
      (∀ p, (g p : ℍ ≃ᵢ ℍ) (nativeCorner p.val.1.2.val p.val.2) = z.val ∧
        (z.val, (ν.symm a).val) ∈ refinedGraph p.val.1 (g p)) ∧
      ∃ r > 0, ∀ u : signedLiftDomain D b, u.val ∈ ball z.val r →
        ∃ p : NumberedOccurrence ν a, (u.val, signedLiftChart D b u) ∈ refinedGraph p.val.1 (g p) := by
  let hg (p : NumberedOccurrence ν a) :=
    numberedSigned_corner_development ν a b z.val hz ha p.val.1 p.val.2 p.property
  let g (p : NumberedOccurrence ν a) : X.group := (hg p).exists.choose
  have hcenter (p : NumberedOccurrence ν a) :
      (g p : ℍ ≃ᵢ ℍ) (nativeCorner p.val.1.2.val p.val.2) = z.val ∧
        (z.val, (ν.symm a).val) ∈ refinedGraph p.val.1 (g p) := (hg p).exists.choose_spec
  have hchart : signedLiftChart D b z = (ν.symm a).val :=
    (signedTubeExtension_at_cuff D b.1 b.2 ⟨X.projection z.val, hz⟩).trans ha.symm
  obtain ⟨r, hr, hcover⟩ := exists_refinedSigned_developed_cover P k n b z (hchart.symm ▸ hk)
  refine ⟨g, hcenter, r, hr, fun u hu => ?_⟩
  obtain ⟨t, j, hj, hu'⟩ := hcover u hu
  have hj' : (z.val, (ν.symm a).val) ∈ refinedGraph t j := hchart ▸ hj
  obtain ⟨i, hi, hji⟩ := numbered_corner_of_graph ν a hj'
  let p : NumberedOccurrence ν a := ⟨(t, i), hi⟩
  have he : j = g p :=
    Straightening.AxisTranslations.deck_eval_injective X _ (hji.trans (hcenter p).1.symm)
  exact ⟨p, he ▸ hu'⟩

end Bolza.PaperSkeleton.BersDraft.CutMeshExistNumberedVertexCovers
