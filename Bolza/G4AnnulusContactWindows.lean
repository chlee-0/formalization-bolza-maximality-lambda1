/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.G4AnnulusContactComponents
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.Compact

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.G4AnnulusContactWindows

open Set Metric G4AnnulusContactComponents

private theorem open_window_endpoints {A : Set ℝ} (hA : IsOpen A) {x : ℝ} (hx : x ∈ A) :
    (∃ a ∈ A, a < x) ∧ (∃ b ∈ A, x < b) := by
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (hA.mem_nhds hx)
  have hL : x - r / 2 ∈ ball x r := by
    rw [mem_ball, Real.dist_eq, show x - r / 2 - x = -(r / 2) by ring,
      abs_neg, abs_of_pos (half_pos hr)]
    exact half_lt_self hr
  have hR : x + r / 2 ∈ ball x r := by
    rw [mem_ball, Real.dist_eq, show x + r / 2 - x = r / 2 by ring,
      abs_of_pos (half_pos hr)]
    exact half_lt_self hr
  exact ⟨⟨_, hball hL, by linarith⟩, ⟨_, hball hR, by linarith⟩⟩

private theorem compact_contacts_in_component {T V : Set ℝ} (hT : IsCompact T) (hV : IsOpen V)
    (F : Finset (Set ℝ))
    (hF : ∀ A ∈ F, ∃ t ∈ T, A = connectedComponentIn V t)
    (hd : ∀ A ∈ F, ∀ B ∈ F, A ≠ B → Disjoint A B)
    (hc : T ⊆ ⋃ A ∈ F, A) (A : ↥(F : Set (Set ℝ))) : IsCompact (T ∩ A.val) := by
  let W := ⋃ B : {B : Set ℝ // B ∈ F ∧ B ≠ A.val}, B.val
  have hW : IsOpen W := by
    apply isOpen_iUnion
    intro B
    obtain ⟨t, _, he⟩ := hF B.val B.property.1
    rw [he]
    exact contact_component_open hV t
  have he : T ∩ A.val = T ∩ Wᶜ := by
    ext t
    constructor
    · rintro ⟨ht, htA⟩
      refine ⟨ht, fun h => ?_⟩
      obtain ⟨B, htB⟩ := mem_iUnion.mp h
      exact disjoint_left.mp (hd B.val B.property.1 A.val A.property B.property.2) htB htA
    · rintro ⟨ht, hn⟩
      obtain ⟨B, hB, htB⟩ := mem_iUnion₂.mp (hc ht)
      by_cases hb : B = A.val
      · exact ⟨ht, hb ▸ htB⟩
      · exact (hn (mem_iUnion.mpr ⟨⟨B, hB, hb⟩, htB⟩)).elim
  rw [he]
  exact hT.inter_right hW.isClosed_compl

private theorem choose_window {T A : Set ℝ} (hA : IsOpen A) (hc : IsConnected A)
    (hT : IsCompact (T ∩ A)) (hne : (T ∩ A).Nonempty) :
    ∃ a b : ℝ, a < b ∧ Icc a b ⊆ A ∧ T ∩ A ⊆ Ioo a b ∧ a ∉ T ∧ b ∉ T := by
  obtain ⟨x, hx, hxleast⟩ := hT.exists_isLeast hne
  obtain ⟨y, hy, hygreatest⟩ := hT.exists_isGreatest hne
  obtain ⟨a, haA, hax⟩ := (open_window_endpoints hA hx.2).1
  obtain ⟨b, hbA, hyb⟩ := (open_window_endpoints hA hy.2).2
  refine ⟨a, b, hax.trans_le ((hxleast hy).trans hyb.le), hc.Icc_subset haA hbA, ?_, ?_, ?_⟩
  · exact fun _ hz => ⟨hax.trans_le (hxleast hz), (hygreatest hz).trans_lt hyb⟩
  · exact fun ha => hax.not_ge (hxleast ⟨ha, haA⟩)
  · exact fun hb => hyb.not_ge (hygreatest ⟨hb, hbA⟩)

/-- Choose actual pairwise disjoint closed parameter windows. Every
contact lies in a window interior, the endpoints are off the contact
set, and each window stays in a single component of the open region. -/
theorem exists_disjoint_contact_windows {T V : Set ℝ} (hT : IsCompact T)
    (hV : IsOpen V) (hTV : T ⊆ V) :
    ∃ (F : Finset (Set ℝ)) (a b : ↥(F : Set (Set ℝ)) → ℝ),
      (∀ i, a i < b i ∧ Icc (a i) (b i) ⊆ V ∧ a i ∉ T ∧ b i ∉ T) ∧
      Pairwise (fun i j => Disjoint (Icc (a i) (b i)) (Icc (a j) (b j))) ∧
      T ⊆ ⋃ i, Ioo (a i) (b i) := by
  obtain ⟨F, hF, hd, hc⟩ := exists_finite_contact_components hT hV hTV
  have hwin (i : ↥(F : Set (Set ℝ))) :
      ∃ a b : ℝ, a < b ∧ Icc a b ⊆ i.val ∧ T ∩ i.val ⊆ Ioo a b ∧ a ∉ T ∧ b ∉ T := by
    have hC := compact_contacts_in_component hT hV F hF hd hc i
    obtain ⟨t, ht, he⟩ := hF i.val i.property
    rw [he] at hC ⊢
    exact choose_window (contact_component_open hV t)
      (isConnected_connectedComponentIn_iff.mpr (hTV ht)) hC
      ⟨t, ht, mem_connectedComponentIn (hTV ht)⟩
  choose a b hab hsub hInt ha hb using hwin
  refine ⟨F, a, b, ?_, ?_, ?_⟩
  · intro i
    obtain ⟨t, _, he⟩ := hF i.val i.property
    have hi : i.val ⊆ V := by
      rw [he]
      exact connectedComponentIn_subset V t
    exact ⟨hab i, (hsub i).trans hi, ha i, hb i⟩
  · intro i j hn
    exact (hd i.val i.property j.val j.property (fun h => hn (Subtype.ext h))).mono
      (hsub i) (hsub j)
  · intro t ht
    obtain ⟨i, hi, hti⟩ := mem_iUnion₂.mp (hc ht)
    exact mem_iUnion.mpr ⟨⟨i, hi⟩, hInt ⟨i, hi⟩ ⟨ht, hti⟩⟩

end Bolza.G4AnnulusContactWindows
