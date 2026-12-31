/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.CutTopologyCuffAxes
public import Bolza.ThinPartNativeDirichlet
import Bolza.ThinPartNativeMinimum
import Mathlib.Data.Set.Finite.Lattice

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.CutTopologyDirichletCuffs

open Set Model Geodesics ClosedGeodesics ClosedGeodesicsLoops ClosedGeodesicsFinite
open CutTopologyCuffAxes Straightening.Carriers Straightening.Simplicity
open ThinPartNativeDirichlet
open scoped UpperHalfPlane Topology

variable {X : Surface} {c : Fin 3 → SimpleGeodesic X}

/-- Lifted cuff carriers meeting a set, with their original cuff labels.
Deck translates with the same label and carrier give a single index. -/
def meetingCuffs (A : CuffAxes c) (K : Set ℍ) : Set (Fin 3 × Set ℍ) :=
  {p | (∃ g : X.group, p.2 = carrier (g * A.element p.1 * g⁻¹)) ∧ (p.2 ∩ K).Nonempty}

/-- Each carrier meeting a compact set is detected by an actual bounded deck
motion on the set. Passing to labelled carriers removes repetition. -/
theorem meetingCuffs_finite (A : CuffAxes c) {K : Set ℍ} (hK : IsCompact K) :
    (meetingCuffs A K).Finite := by
  let F (i : Fin 3) : Set X.group :=
    {g | ∃ z ∈ K, dist z ((g : ℍ ≃ᵢ ℍ) z) ≤ translationLength X (A.element i)}
  let G (i : Fin 3) : Set (Fin 3 × Set ℍ) := (fun g : X.group => (i, carrier g)) '' F i
  have hG (i : Fin 3) : (G i).Finite :=
    (ThinPartNativeMinimum.finite_motions X.group X.disjoint K hK _).image _
  apply (Set.finite_iUnion hG).subset
  rintro ⟨i, L⟩ ⟨⟨g, hg⟩, z, hzL, hzK⟩
  change L = carrier (g * A.element i * g⁻¹) at hg
  subst L
  let v := g * A.element i * g⁻¹
  have hv : translationLength X v = translationLength X (A.element i) :=
    (translationLength_eq_of_isConj X (isConj_iff.mpr ⟨g, rfl⟩)).symm
  have hz : dist z ((v : ℍ ≃ᵢ ℍ) z) = translationLength X v := hzL
  exact mem_iUnion.mpr ⟨i, v, ⟨z, hzK, (hz.trans hv).le⟩, rfl⟩

theorem dirichlet_meetingCuffs_finite (A : CuffAxes c) (x : ℍ) :
    (meetingCuffs A (cell X.group x)).Finite := by
  letI compactQuotient : CompactSpace (ThinPartEmbeddedCollar.Ambient X.group) :=
    X.quotient.symm.compactSpace
  exact meetingCuffs_finite A (cell_compact X.group x)

private theorem mem_lift_of_projection (A : CuffAxes c) (i : Fin 3) {z : ℍ}
    (hz : X.projection z ∈ range (c i).path) :
    ∃ g : X.group, z ∈ carrier (g * A.element i * g⁻¹) := by
  rw [← projected_carrier A i] at hz
  obtain ⟨w, hw, he⟩ := hz
  obtain ⟨g, hg⟩ := (projection_eq_iff_deck X w z).mp he
  exact ⟨g, (carrier_conj g (A.element i)).symm ▸ ⟨w, hw, hg⟩⟩

/-- The finite wall family detects the literal preimage of the cuffs inside
the cell, including touches and coincidences at its boundary. -/
theorem intersect_cuff_preimage (A : CuffAxes c) (K : Set ℍ) :
    K ∩ (X.projection ⁻¹' ⋃ i, range (c i).path) =
      K ∩ ⋃ p : meetingCuffs A K, p.val.2 := by
  ext z
  constructor
  · rintro ⟨hK, hz⟩
    change X.projection z ∈ ⋃ i, range (c i).path at hz
    obtain ⟨i, hi⟩ := mem_iUnion.mp hz
    obtain ⟨g, hg⟩ := mem_lift_of_projection A i hi
    let p : meetingCuffs A K :=
      ⟨(i, carrier (g * A.element i * g⁻¹)), ⟨⟨g, rfl⟩, z, hg, hK⟩⟩
    exact ⟨hK, mem_iUnion.mpr ⟨p, hg⟩⟩
  · rintro ⟨hK, hz⟩
    obtain ⟨⟨⟨i, L⟩, ⟨⟨g, hg⟩, _⟩⟩, hL⟩ := mem_iUnion.mp hz
    have hc : z ∈ carrier (g * A.element i * g⁻¹) := hg ▸ hL
    have hp : X.projection z ∈ range (c i).path :=
      projected_translate A i g ▸ mem_image_of_mem X.projection hc
    exact ⟨hK, mem_iUnion.mpr ⟨i, hp⟩⟩

end Bolza.PaperSkeleton.BersDraft.CutTopologyDirichletCuffs
