/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.G4TorusSidesContactMinimum
public import Bolza.G4TorusSidesIsolatedTangency
import Bolza.G4TorusSidesTangencyNeighborhood

@[expose] public section
set_option autoImplicit false

namespace Bolza.G4TorusSidesReverseTangency

open Set PaperSkeleton.Model
open G4TorusSidesContactMinimum
open G4TorusSidesIsolatedTangency (OneSidedContact)
open G4TorusSidesTangencyNeighborhood (exists_supported_tangency_removal)
open G4TorusSidesSupportedHomotopy (freeHomotopic_of_disk_support)

private theorem inverse_image_intersection {Y : Type*} [TopologicalSpace Y]
    (F : Y ≃ₜ Y) (P K : Set Y) :
    F '' (F.symm '' P ∩ K) = F '' K ∩ P := by
  rw [image_inter F.injective, image_image]
  have he : (fun x : Y => F (F.symm x)) = id := funext F.apply_symm_apply
  rw [he, image_id, inter_comm]

/-- A minimum also rules out one-sided contact read in the fixed
trace's chart. Invert the disk-supported motion of the fixed trace
to compare two ambient images of the moving trace. -/
theorem no_one_sided_contact_in_fixed_chart {X : Surface} {x z : X.carrier}
    (p : Path x x) {K : Set X.carrier}
    (hfinite : (range p ∩ K).Finite) (hmin : IsContactMinimum p K)
    (hz : z ∈ range p ∩ K) : ¬ OneSidedContact K (range p) z := by
  intro hone
  have hfinite' : (K ∩ range p).Finite := (inter_comm _ _) ▸ hfinite
  have hz' : z ∈ K ∩ range p := ⟨hz.2, hz.1⟩
  obtain ⟨A, D, H, _, _, hfix, hnew⟩ := exists_supported_tangency_removal hz' hfinite' hone
  have hinv (w : X.carrier) (hw : w ∉ A) : H.symm w = w :=
    H.injective ((H.apply_symm_apply w).trans (hfix w hw).symm)
  have hm := freeHomotopic_of_disk_support D H.symm hinv p
  let S := range (p.map H.symm.continuous) ∩ K
  have he : H '' S = (K ∩ range p) \ {z} := by
    change H '' (range (p.map H.symm.continuous) ∩ K) = _
    rw [show range (p.map H.symm.continuous) = H.symm '' range p from range_comp H.symm p,
      inverse_image_intersection, hnew]
  have hs : S.Finite :=
    (Set.finite_image_iff H.injective.injOn).mp (he.symm ▸ hfinite'.subset sdiff_subset)
  have hlt : (H '' S).ncard < (K ∩ range p).ncard := by
    rw [he]
    apply ncard_lt_ncard _ hfinite'
    rw [ssubset_def]
    exact ⟨sdiff_subset, fun h => (h hz').2 (mem_singleton z)⟩
  have hcard : (H '' S).ncard = S.ncard := Set.ncard_image_of_injective S H.injective
  rw [hcard, inter_comm K (range p)] at hlt
  exact (not_lt_of_ge (hmin H.symm hm hs)) hlt

end Bolza.G4TorusSidesReverseTangency
