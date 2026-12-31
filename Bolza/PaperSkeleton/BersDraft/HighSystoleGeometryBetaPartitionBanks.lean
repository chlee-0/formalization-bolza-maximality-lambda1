/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.HighSystoleGeometryBetaDiskBanks
public import Bolza.PaperSkeleton.BersDraft.HighSystoleGeometryBetaIsolatedLift
import Bolza.PaperSkeleton.BersDraft.HighSystoleGeometryBetaAnchorLift
import Mathlib.Tactic.Choose
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.HighSystoleGeometryBetaPartitionBanks

open Set Model ClosedGeodesicsLoops
open MetricPants.LiftedSides
open HighSystoleGeometryBetaDiskBanks HighSystoleGeometryBetaIsolatedLift
open HighSystoleGeometryBetaAnchorLift
open scoped UpperHalfPlane

private theorem subset_one_translated_bank {X : Surface} {T C : Set ℍ}
    (B : OpenTraceBanks T) (k : X.group) (hc : IsPreconnected C)
    (hd : Disjoint C ((k : ℍ ≃ᵢ ℍ) '' T)) :
    ∃ b, C ⊆ (k : ℍ ≃ᵢ ℍ) '' B.bank b := by
  let e : ℍ ≃ᵢ ℍ := k
  have hu : IsOpen (e '' B.bank false) := e.toHomeomorph.isOpenMap _ (B.open_bank false)
  have hv : IsOpen (e '' B.bank true) := e.toHomeomorph.isOpenMap _ (B.open_bank true)
  have huv : Disjoint (e '' B.bank false) (e '' B.bank true) :=
    Set.disjoint_image_of_injective e.injective B.disjoint
  have hcover : e '' B.bank false ∪ e '' B.bank true = (e '' T)ᶜ := by
    rw [← Set.image_union, B.cover, Set.image_compl_eq e.bijective]
  have hsub : C ⊆ e '' B.bank false ∪ e '' B.bank true := by
    rw [hcover]
    exact fun _ hz => Set.disjoint_left.mp hd hz
  rcases hc.subset_or_subset hu hv huv hsub with h | h
  · exact ⟨false, h⟩
  · exact ⟨true, h⟩

private theorem subset_one_bank {T C : Set ℍ} (B : OpenTraceBanks T)
    (hc : IsPreconnected C) (hsub : C ⊆ Tᶜ) :
    ∃ b, C ⊆ B.bank b := by
  rw [← B.cover] at hsub
  rcases hc.subset_or_subset (B.open_bank false) (B.open_bank true) B.disjoint hsub with h | h
  · exact ⟨false, h⟩
  · exact ⟨true, h⟩

private theorem mem_forced_bank {T : Set ℍ} (B : OpenTraceBanks T) {b d : Bool} {w : ℍ}
    (hb : w ∈ B.bank b) (hd : w ∈ B.bank d) : b = d := by
  cases b <;> cases d
  · rfl
  · exact (Set.disjoint_left.mp B.disjoint hb hd).elim
  · exact (Set.disjoint_left.mp B.disjoint hd hb).elim
  · rfl

private theorem translate_projects {X : Surface} {x : X.carrier} {G : ℝ → ℍ}
    (p : Path x x) (hproj : MapsTo X.projection (range G) (range p)) (k : X.group) :
    (k : ℍ ≃ᵢ ℍ) '' range G ⊆ X.projection ⁻¹' range p := by
  rintro _ ⟨v, hv, rfl⟩
  change X.projection ((k : ℍ ≃ᵢ ℍ) v) ∈ range p
  rw [projection_invariant]
  exact hproj hv

private theorem anchor_stays_in_banks {X : Surface} {x : X.carrier} {T : Set ℍ}
    (p : Path x x) (B : OpenTraceBanks T) {u v : ℍ} {b : Bool} (hu : u ∈ B.bank b)
    (hu' : X.projection u ∉ range p) (hv : v ∈ piece X (range p)ᶜ u)
    (hT : T ⊆ X.projection ⁻¹' range p) :
    v ∈ B.bank b := by
  have hc : IsPreconnected (piece X (range p)ᶜ u) := isPreconnected_connectedComponentIn
  have hsub : piece X (range p)ᶜ u ⊆ Tᶜ :=
    fun _ hw h => piece_mem_projects hw (hT h)
  obtain ⟨d, hd⟩ := subset_one_bank B hc hsub
  have huC : u ∈ piece X (range p)ᶜ u := mem_connectedComponentIn hu'
  have he := mem_forced_bank B hu (hd huC)
  exact he.symm ▸ hd hv

/-- After regluing, lift a path from each local bank to the same old-cuff
point. The two resulting lifts lie on different banks of the selected
trace. Every distinct translated trace has both lifts on a single bank. -/
theorem exists_partition_bank_anchors {X : Surface} {x : X.carrier} {g : X.group}
    (p : Path x x) (hp : InjOn p {t : unitInterval | (t : ℝ) < 1})
    (hc : IsPreconnected (range p)ᶜ) {y : X.carrier} (hy : y ∉ range p)
    (G : C(ℝ, ℍ)) (hproj : ∀ t : unitInterval, X.projection (G (t : ℝ)) = p t)
    (hG : ∀ t, G (t + 1) = (g : ℍ ≃ᵢ ℍ) (G t))
    (B : OpenTraceBanks (range G)) :
    ∃ z : Bool → ℍ, (∀ b, X.projection (z b) = y) ∧ (∀ b, z b ∈ B.bank b) ∧
      ∀ k : X.group, (k : ℍ ≃ᵢ ℍ) '' range G ≠ range G →
        ∃ d, ∀ b, z b ∈ (k : ℍ ≃ᵢ ℍ) '' B.bank d := by
  classical
  let s : unitInterval := ⟨1 / 2, by norm_num⟩
  have hs : s ∈ Ioo (0 : unitInterval) 1 := by
    change (0 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) < 1
    norm_num
  obtain ⟨W, hWo, hWc, hsW, hW⟩ := exists_isolated_period_neighborhood p hp G hproj hs
  have hb (b : Bool) : ∃ u, u ∈ W ∧ u ∈ B.bank b :=
    _root_.mem_closure_iff.mp (B.trace_closure b (mem_range_self (s : ℝ))) W hWo hsW
  choose u huW hub using hb
  have hu (b : Bool) : X.projection (u b) ∉ range p := by
    intro he
    have hcomp : u b ∈ (range G)ᶜ := by
      rw [← B.cover]
      cases b
      · exact Or.inl (hub false)
      · exact Or.inr (hub true)
    exact hcomp (hW ⟨huW b, he⟩)
  choose z hz hpiece using fun b => exists_anchor_lift_in_component X p hc (hu b) hy
  have hT : range G ⊆ X.projection ⁻¹' range p := lifted_trace_projects p G hproj hG
  refine ⟨z, hz, fun b => anchor_stays_in_banks p B (hub b) (hu b) (hpiece b) hT, ?_⟩
  intro k hk
  have hTk := translate_projects p (lifted_trace_projects p G hproj hG) k
  have hdW : Disjoint W ((k : ℍ ≃ᵢ ℍ) '' range G) := by
    apply Set.disjoint_left.mpr
    intro v hv hkv
    exact hk (translated_trace_eq_of_meets p hp G hproj hG k ⟨v, hkv, hW ⟨hv, hTk hkv⟩⟩)
  obtain ⟨d, hd⟩ := subset_one_translated_bank B k hWc hdW
  refine ⟨d, fun b => ?_⟩
  have hDc : IsPreconnected (piece X (range p)ᶜ (u b)) := isPreconnected_connectedComponentIn
  have hD : Disjoint (piece X (range p)ᶜ (u b)) ((k : ℍ ≃ᵢ ℍ) '' range G) :=
    Set.disjoint_left.mpr (fun _ hw h => piece_mem_projects hw (hTk h))
  obtain ⟨d', hd'⟩ := subset_one_translated_bank B k hDc hD
  have huC : u b ∈ piece X (range p)ᶜ (u b) := mem_connectedComponentIn (hu b)
  have hdd : d = d' := by
    obtain ⟨a, ha, hea⟩ := hd (huW b)
    obtain ⟨a', ha', hea'⟩ := hd' huC
    have he := (k : ℍ ≃ᵢ ℍ).injective (hea.trans hea'.symm)
    exact mem_forced_bank B ha (he.symm ▸ ha')
  exact hdd.symm ▸ hd' (hpiece b)

end Bolza.PaperSkeleton.BersDraft.HighSystoleGeometryBetaPartitionBanks
