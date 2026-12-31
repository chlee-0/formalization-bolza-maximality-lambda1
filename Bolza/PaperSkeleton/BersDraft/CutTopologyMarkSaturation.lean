/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.Straightening.Simplicity
public import Bolza.ThinPartBisectorMeasure
import Bolza.ThinPartNativeMinimum

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.CutTopologyMarkSaturation

open Set Topology Metric Model
open Straightening.Simplicity ClosedGeodesicsLoops
open ThinPartNativeDirichlet ThinPartNativeMinimum ThinPartBisectorMeasure
open scoped UpperHalfPlane

/-- Keep all representatives in the closed Dirichlet cell of each marked
point on the quotient surface. -/
def saturatedMarks (X : Surface) (x : ℍ) (S : Set ℍ) : Set ℍ :=
  cell X.group x ∩ X.projection ⁻¹' (X.projection '' S)

private theorem finite_projection_fiber_in_compact (X : Surface) {K : Set ℍ} (hK : IsCompact K) (w : ℍ) :
    (K ∩ X.projection ⁻¹' {X.projection w}).Finite := by
  obtain ⟨R, _, hR⟩ := hK.isBounded.subset_closedBall_lt 0 w
  apply ((orbit_finite X.group X.disjoint w R).image (fun g : X.group => (g : ℍ ≃ᵢ ℍ) w)).subset
  rintro v ⟨hv, hproj⟩
  have h : X.projection v = X.projection w := mem_singleton_iff.mp hproj
  obtain ⟨g, hg⟩ := (projection_eq_iff_deck X w v).mp h.symm
  refine ⟨g, ?_, hg⟩
  change dist w ((g : ℍ ≃ᵢ ℍ) w) ≤ R
  rw [hg, dist_comm]
  exact mem_closedBall.mp (hR hv)

/-- Finite marked sets have finite saturation in the closed Dirichlet cell. -/
theorem saturatedMarks_finite (X : Surface) (x : ℍ) {S : Set ℍ} (hS : S.Finite) :
    (saturatedMarks X x S).Finite := by
  letI compactQuotient : CompactSpace (ThinPartEmbeddedCollar.Ambient X.group) :=
    X.quotient.symm.compactSpace
  apply (hS.biUnion (fun w _ => finite_projection_fiber_in_compact X (cell_compact X.group x) w)).subset
  rintro v ⟨hv, hvS⟩
  obtain ⟨w, hw, he⟩ := hvS
  exact mem_iUnion₂.mpr ⟨w, hw, hv, mem_singleton_iff.mpr he.symm⟩

/-- The saturation contains each original mark lying in the cell. -/
theorem subset_saturatedMarks (X : Surface) (x : ℍ) {S : Set ℍ} (hS : S ⊆ cell X.group x) :
    S ⊆ saturatedMarks X x S := fun w hw => ⟨hS hw, mem_image_of_mem X.projection hw⟩

/-- The pairing carries the marked points on one closed overlap to all
the marked points on the paired overlap. -/
theorem saturatedMarks_overlap_paired (X : Surface) (x : ℍ) (S : Set ℍ) (g : X.group) :
    (g : ℍ ≃ᵢ ℍ).symm '' (saturatedMarks X x S ∩ cellOverlap X.group x g) =
      saturatedMarks X x S ∩ cellOverlap X.group x g⁻¹ := by
  let e := (g : ℍ ≃ᵢ ℍ).symm
  have hpair : e '' cellOverlap X.group x g = cellOverlap X.group x g⁻¹ :=
    cellOverlap_paired X.group x g
  have hproj (w : ℍ) : X.projection (e w) = X.projection w := projection_invariant X g⁻¹ w
  have hcell {k : X.group} {w : ℍ} (hw : w ∈ cellOverlap X.group x k) : w ∈ cell X.group x := by
    rw [cellOverlap_eq] at hw
    exact hw.1
  ext w
  constructor
  · rintro ⟨v, ⟨hvM, hvE⟩, rfl⟩
    have hwE : e v ∈ cellOverlap X.group x g⁻¹ := hpair ▸ mem_image_of_mem e hvE
    refine ⟨⟨hcell hwE, ?_⟩, hwE⟩
    change X.projection (e v) ∈ X.projection '' S
    rw [hproj]
    exact hvM.2
  · rintro ⟨hwM, hwE⟩
    obtain ⟨v, hvE, rfl⟩ := hpair.symm ▸ hwE
    refine ⟨v, ⟨⟨hcell hvE, ?_⟩, hvE⟩, rfl⟩
    change X.projection v ∈ X.projection '' S
    rw [← hproj v]
    exact hwM.2

end Bolza.PaperSkeleton.BersDraft.CutTopologyMarkSaturation
