/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.G4TorusSidesTangencyNeighborhood
import Bolza.G4TorusSidesContactGerm
import Mathlib.Data.Finset.Filter

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.G4TorusSidesTangencyIteration

open Set Topology PaperSkeleton.Model PaperSkeleton.ClosedGeodesicsHomotopy
open G4TorusSidesSupportedHomotopy G4TorusSidesIsolatedTangency
open G4TorusSidesContactGerm G4TorusSidesTangencyNeighborhood

private theorem remove_marked_contacts {X : Surface} {x : X.carrier}
    (p : Path x x) (L : Set X.carrier) (hfinite : (range p ∩ L).Finite)
    (S : Finset X.carrier) (hS : ∀ z ∈ S, z ∈ range p ∩ L ∧ OneSidedContact (range p) L z) :
    ∃ F : X.carrier ≃ₜ X.carrier,
      FreeHomotopic X p (p.map F.continuous) ∧
      range (p.map F.continuous) ∩ L = (range p ∩ L) \ (S : Set X.carrier) ∧
      ∀ z ∈ (range p ∩ L) \ (S : Set X.carrier),
        ∃ U : Set X.carrier, IsOpen U ∧ z ∈ U ∧ ∀ w ∈ U, F w = w := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    let F := Homeomorph.refl X.carrier
    have hp : p.map F.continuous = p := p.map_id
    refine ⟨F, ?_, ?_, fun z _ => ⟨univ, isOpen_univ, mem_univ z, fun _ _ => rfl⟩⟩
    · rw [hp]
      exact ContinuousMap.HomotopicWith.refl _ (p.target.trans p.source.symm)
    · simp only [hp, Finset.coe_empty, sdiff_empty] <;> rfl
  | @insert z S hzS ih =>
    obtain ⟨G, hGclass, hGtrace, hGnear⟩ := ih (fun w hw => hS w (Finset.mem_insert_of_mem hw))
    let q := p.map G.continuous
    have hq : range q ∩ L = (range p ∩ L) \ (S : Set X.carrier) := hGtrace
    have hzP := hS z (Finset.mem_insert_self z S)
    have hzR : z ∈ (range p ∩ L) \ (S : Set X.carrier) := ⟨hzP.1, hzS⟩
    have hzq : z ∈ range q ∩ L := by rw [hq]; exact hzR
    have hfq : (range q ∩ L).Finite := by
      rw [hq]
      exact hfinite.subset sdiff_subset
    obtain ⟨U, hU, hzU, hGfix⟩ := hGnear z hzR
    have htan : OneSidedContact (range q) L z := by
      change OneSidedContact (range (p.map G.continuous)) L z
      rw [show range (p.map G.continuous) = G '' range p from range_comp G p]
      exact (oneSided_iff_of_fixed_near G hU hzU hGfix).mpr hzP.2
    obtain ⟨A, D, H, hA, hAd, hHfix, hHtrace⟩ :=
      exists_supported_tangency_removal hzq hfq htan
    let F := G.trans H
    have hpF : p.map F.continuous = q.map H.continuous := rfl
    have hHrange : range (q.map H.continuous) = H '' range q := range_comp H q
    have hFtrace : range (p.map F.continuous) ∩ L = (range q ∩ L) \ {z} :=
      (congrArg (fun K : Set X.carrier => K ∩ L) hHrange).trans hHtrace
    refine ⟨F, ?_, ?_, ?_⟩
    · rw [hpF]
      exact ContinuousMap.HomotopicWith.trans hGclass (freeHomotopic_of_disk_support D H hHfix q)
    · rw [hFtrace, hq, Finset.coe_insert]
      ext w
      constructor
      · rintro ⟨⟨hw, hwS⟩, hwz⟩
        exact ⟨hw, fun h => (mem_insert_iff.mp h).elim
          (fun he => hwz (mem_singleton_iff.mpr he)) hwS⟩
      · rintro ⟨hw, hwI⟩
        exact ⟨⟨hw, fun h => hwI (mem_insert_of_mem z h)⟩,
          fun h => hwI (mem_insert_iff.mpr (Or.inl (mem_singleton_iff.mp h)))⟩
    · rintro w ⟨hw, hwI⟩
      have hwS : w ∉ S := fun h => hwI (Finset.mem_insert_of_mem h)
      have hwz : w ∉ ({z} : Set X.carrier) := fun h =>
        hwI (Finset.mem_insert.mpr (Or.inl (mem_singleton_iff.mp h)))
      have hwq : w ∈ range q ∩ L := by rw [hq]; exact ⟨hw, hwS⟩
      obtain ⟨V, hV, hwV, hG⟩ := hGnear w ⟨hw, hwS⟩
      have hwA : w ∉ A := fun h => disjoint_left.mp hAd h ⟨hwq, hwz⟩
      refine ⟨V ∩ Aᶜ, hV.inter hA.isOpen_compl, ⟨hwV, hwA⟩, ?_⟩
      rintro y ⟨hyV, hyA⟩
      change H (G y) = y
      rw [hG y hyV, hHfix y hyA]

/-- Remove all initially one-sided contacts from a finite intersection.
Every survivor has the same one-sided classification as before. -/
theorem exists_remove_all_one_sided_contacts {X : Surface} {x : X.carrier}
    (p : Path x x) (L : Set X.carrier)
    (hp : InjOn p {t : unitInterval | (t : ℝ) < 1}) (hfinite : (range p ∩ L).Finite) :
    ∃ F : X.carrier ≃ₜ X.carrier,
      FreeHomotopic X p (p.map F.continuous) ∧
      InjOn (p.map F.continuous) {t : unitInterval | (t : ℝ) < 1} ∧
      range (p.map F.continuous) ∩ L = {z ∈ range p ∩ L | ¬ OneSidedContact (range p) L z} ∧
      ∀ z ∈ range (p.map F.continuous) ∩ L,
        ¬ OneSidedContact (range (p.map F.continuous)) L z := by
  classical
  let S := hfinite.toFinset.filter (fun z => OneSidedContact (range p) L z)
  have hS (z : X.carrier) : z ∈ S ↔ z ∈ range p ∩ L ∧ OneSidedContact (range p) L z := by
    change z ∈ hfinite.toFinset.filter (fun y => OneSidedContact (range p) L y) ↔ _
    rw [Finset.mem_filter, hfinite.mem_toFinset]
  obtain ⟨F, hclass, htrace, hnear⟩ :=
    remove_marked_contacts p L hfinite S (fun z hz => (hS z).mp hz)
  refine ⟨F, hclass, ?_, ?_, ?_⟩
  · intro s hs t ht he
    change F (p s) = F (p t) at he
    exact hp hs ht (F.injective he)
  · rw [htrace]
    ext z
    constructor
    · rintro ⟨hz, hzS⟩
      exact ⟨hz, fun h => hzS ((hS z).mpr ⟨hz, h⟩)⟩
    · rintro ⟨hz, hzT⟩
      exact ⟨hz, fun h => hzT ((hS z).mp h).2⟩
  · intro z hz htan
    rw [htrace] at hz
    obtain ⟨U, hU, hzU, hfix⟩ := hnear z hz
    have ht : OneSidedContact (F '' range p) L z := by
      rw [← range_comp F p]
      exact htan
    have h := (oneSided_iff_of_fixed_near F hU hzU hfix).mp ht
    exact hz.2 ((hS z).mpr ⟨hz.1, h⟩)

end Bolza.G4TorusSidesTangencyIteration
