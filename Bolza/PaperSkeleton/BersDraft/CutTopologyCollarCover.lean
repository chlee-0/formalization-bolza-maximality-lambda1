/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.CutTopologyHalfPatches
public import Bolza.PaperSkeleton.BersDraft.CutTopologyOpenGluing

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.CutTopologyCollarCover

open Set Topology Model Geodesics CutTopologyCuffCylinder CutTopologyTruncation
open CutTopologyCollarRegions CutTopologyHalfPatches CutTopologyOpenGluing

variable {X : Surface} {c : Fin 3 → SimpleGeodesic X}

abbrev PatchIndex := Option (Fin 3 × Bool)

/-- The off-collar patch and the six signed tube patches. -/
def collarCover (A : CuffCollars c) {a : ℝ} (ha : 0 ≤ a) : PatchIndex → Set X.carrier
  | none => clearAt A (3 / 2)
  | some q => range (halfMap A ha q)

theorem collarCover_union (A : CuffCollars c) {a : ℝ} (ha : 0 ≤ a) (hcut : a ≤ 3 / 2) :
    (⋃ k, collarCover A ha k) = clearAt A a := by
  refine Set.Subset.antisymm ?_ ?_
  · intro x hx
    obtain ⟨k, hk⟩ := mem_iUnion.mp hx
    cases k with
    | none => exact clearAt_antitone A hcut hk
    | some q =>
        obtain ⟨p, rfl⟩ := hk
        exact (halfMap_mem_clearAt A ha q p).mpr p.1.property.1
  · intro x hx
    by_cases hwide : x ∈ clearAt A (3 / 2)
    · exact mem_iUnion.mpr ⟨none, hwide⟩
    · change ¬ x ∉ (⋃ i, bandAt A (3 / 2) i) at hwide
      have hband : x ∈ ⋃ i, bandAt A (3 / 2) i := Classical.byContradiction hwide
      obtain ⟨i, u, _, rfl⟩ := mem_iUnion.mp hband
      obtain ⟨b, p, hp⟩ := halfMap_exists A ha i u ((chart_mem_clearAt_iff A a i u).mp hx)
      exact mem_iUnion.mpr ⟨some (i, b), p, hp⟩

/-- Distinct half-tubes are disjoint, so agreement reduces to the patches
that meet the exterior of the closed radial bands. -/
theorem agree_of_fixed_exterior (A : CuffCollars c) {a : ℝ} (ha : 0 ≤ a)
    (P : PatchIndex → Patch X.carrier) (hs : ∀ k, (P k).source = collarCover A ha k)
    (hidentity : ∀ (x : X.carrier) (hx : x ∈ (P none).source),
      ((P none).chart ⟨x, hx⟩).val = x)
    (hfixed : ∀ (q : Fin 3 × Bool) (x : X.carrier) (hx : x ∈ (P (some q)).source),
      x ∈ clearAt A (3 / 2) → ((P (some q)).chart ⟨x, hx⟩).val = x) : Agree P := by
  intro i j x hi hj
  cases i with
  | none =>
    cases j with
    | none => exact (hidentity x hi).trans (hidentity x hj).symm
    | some q =>
      have hw : x ∈ clearAt A (3 / 2) := by
        rw [hs none] at hi
        exact hi
      exact (hidentity x hi).trans (hfixed q x hj hw).symm
  | some q =>
    cases j with
    | none =>
      have hw : x ∈ clearAt A (3 / 2) := by
        rw [hs none] at hj
        exact hj
      exact (hfixed q x hi hw).trans (hidentity x hj).symm
    | some q' =>
      have hq : x ∈ range (halfMap A ha q) := by
        rw [hs (some q)] at hi
        exact hi
      have hq' : x ∈ range (halfMap A ha q') := by
        rw [hs (some q')] at hj
        exact hj
      obtain ⟨p, hp⟩ := hq
      obtain ⟨p', hp'⟩ := hq'
      have he := halfMap_label_eq A ha (hp.trans hp'.symm)
      subst q'
      rfl

end Bolza.PaperSkeleton.BersDraft.CutTopologyCollarCover
