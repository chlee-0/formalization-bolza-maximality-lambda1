/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.HyperellipticQuotientG9SeparatorTorusPieces
public import Bolza.PeakMarkedChart.HandleSeams

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.HyperellipticQuotientG9SeparatorSewnTorus

open Set Topology Function Bolza.PaperSkeleton.Model
open HyperellipticQuotientG9SeparatorCrossingPair HyperellipticQuotientG9SeparatorMarkedOverlap
open HyperellipticQuotientG9SeparatorCollarBands
open HyperellipticQuotientG9SeparatorTorusPieces
open Bolza.PeakMarkedChart.OverlapBands Bolza.PeakMarkedChart.OverlapHandles
open Bolza.PeakMarkedChart.HandleSeams Bolza.PeakMarkedChart.HandleQuotient

variable {X : GenusTwo} {P : CrossingPair X} {U : Set X.val.carrier}

private theorem assembled_eq_iff (M : MarkedOverlap P U)
    (H : Handle (band M.first M.r) (patch M))
    (K : Handle (band M.second M.s) (swappedPatch M))
    (hH : ∀ s : unitInterval, H.map (s, 0) = patch M (s, 0) ∧ H.map (s, 1) = patch M (s, 1))
    (hK : ∀ s : unitInterval, K.map (s, 0) = swappedPatch M (s, 0) ∧
      K.map (s, 1) = swappedPatch M (s, 1))
    (p q : Pieces) :
    assembled M H K p = assembled M H K q ↔ (modelPoint p).val = (modelPoint q).val := by
  have hfirst (a b : Square) : H.map a = patch M b ↔ first a = disk b :=
    (seam_eq_iff (patch_injective M) H hH a b).trans (first_eq_disk a b).symm
  have hsecond (a b : Square) : K.map a = patch M b ↔ second a = disk b := by
    have he : K.map a = patch M b ↔ a = (b.2, b.1) ∧ (a.2 = 0 ∨ a.2 = 1) := by
      obtain ⟨s,t⟩ := b
      exact seam_eq_iff (swappedPatch_injective M) K hK a (t,s)
    exact he.trans (second_eq_disk a b).symm
  have hcross (a b : Square) : H.map a = K.map b ↔ first a = second b :=
    (handles_eq_iff M H K hH hK a b).trans (first_eq_second a b).symm
  rcases p with p | (p | p) <;> rcases q with q | (q | q)
  · exact ((patch_injective M).eq_iff).trans disk_injective.eq_iff.symm
  · exact eq_comm.trans ((hfirst q p).trans eq_comm)
  · exact eq_comm.trans ((hsecond q p).trans eq_comm)
  · exact hfirst p q
  · exact H.embedded.injective.eq_iff.trans first_injective.eq_iff.symm
  · exact hcross p q
  · exact hsecond p q
  · exact eq_comm.trans ((hcross q p).trans eq_comm)
  · exact K.embedded.injective.eq_iff.trans second_injective.eq_iff.symm

/-- The surface neighborhood has the standard square-torus topology,
with the disk and handles carried to their labelled product rectangles. -/
theorem exists_marked_torus_homeomorph (M : MarkedOverlap P U)
    (H : Handle (band M.first M.r) (patch M))
    (K : Handle (band M.second M.s) (swappedPatch M))
    (hH : ∀ s : unitInterval, H.map (s, 0) = patch M (s, 0) ∧ H.map (s, 1) = patch M (s, 1))
    (hK : ∀ s : unitInterval, K.map (s, 0) = swappedPatch M (s, 0) ∧
      K.map (s, 1) = swappedPatch M (s, 1)) :
    ∃ E : region M ≃ₜ squareTorus, ∀ p : Pieces, E (rejoin M H K p) = modelPoint p := by
  let R := rejoin M H K
  have hmatch (p q : Pieces) : R p = R q ↔ modelPoint p = modelPoint q :=
    Subtype.ext_iff.trans ((assembled_eq_iff M H K hH hK p q).trans Subtype.ext_iff.symm)
  let f : Quotient (Setoid.ker R) → squareTorus :=
    Quotient.lift modelPoint (fun p q h => (hmatch p q).mp h)
  have hfc : Continuous f :=
    (isQuotientMap_quotient_mk' (s := Setoid.ker R)).continuous_iff.mpr modelPoint.continuous
  have hfi : Injective f := by
    intro p q
    refine Quotient.inductionOn₂ p q ?_
    intro a b h
    exact Quotient.sound ((hmatch a b).mpr h)
  have hfs : Surjective f := by
    intro p
    obtain ⟨q, hq⟩ := modelPoint_surjective p
    exact ⟨Quotient.mk _ q, hq⟩
  let E := (Equiv.ofBijective f ⟨hfi, hfs⟩).toHomeomorphOfContinuousClosed hfc hfc.isClosedMap
  let B := rejoinedHomeomorph M H K
  refine ⟨B.symm.trans E, fun p => ?_⟩
  have he : B (Quotient.mk _ p) = R p := rfl
  change f (B.symm (R p)) = modelPoint p
  rw [← he, B.symm_apply_apply] <;> rfl

/-- Arbitrarily narrow two-band neighborhoods of the crossing pair
have the topology of the product torus minus an open rectangle. -/
theorem exists_square_torus_inside (P : CrossingPair X) (U : Set X.val.carrier)
    (hU : IsOpen U) (hP : P.trace ⊆ U) :
    ∃ M : MarkedOverlap P U, region M ⊆ U ∧ Nonempty (region M ≃ₜ squareTorus) := by
  obtain ⟨M⟩ := exists_marked_overlap P U hU hP
  obtain ⟨⟨H⟩, ⟨K⟩⟩ := exists_marked_handles M
  obtain ⟨H', hH⟩ := exists_labelled_handle H
  obtain ⟨K', hK⟩ := exists_labelled_handle K
  obtain ⟨E, _⟩ := exists_marked_torus_homeomorph M H' K' hH hK
  exact ⟨M, union_subset M.first_inside M.second_inside, ⟨E⟩⟩

end Bolza.HyperellipticQuotientG9SeparatorSewnTorus
