/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith

@[expose] public section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.MetricPants.ReferenceArcContacts

open Set Metric Topology

abbrev Parameter := Ioo (0 : ℝ) 1

theorem parameter_Icc_compact (a b : Parameter) : IsCompact (Icc a b) := by
  have he : Subtype.val '' (Icc a b : Set Parameter) = Icc a.val b.val := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨t, ht, rfl⟩
      exact ht
    · intro x hx
      let t : Parameter := ⟨x, a.property.1.trans_le hx.1, hx.2.trans_lt b.property.2⟩
      exact ⟨t, hx, rfl⟩
  rw [Subtype.isCompact_iff, he]
  exact isCompact_Icc

theorem last_contact {B : Set Parameter} (hB : IsClosed B) {a b : Parameter}
    (hab : a ≤ b) (ha : a ∈ B) (hb : b ∉ B) :
    ∃ u : Parameter, a ≤ u ∧ u < b ∧ u ∈ B ∧
      ∀ t : Parameter, u < t → t ≤ b → t ∉ B := by
  have hc : IsCompact (Icc a b ∩ B) := (parameter_Icc_compact a b).inter_right hB
  have hnon : (Icc a b ∩ B).Nonempty := ⟨a, ⟨le_rfl, hab⟩, ha⟩
  obtain ⟨u, hu, hm⟩ := hc.exists_isMaxOn hnon continuous_subtypeVal.continuousOn
  have hun : u ≠ b := fun he => hb (he ▸ hu.2)
  exact ⟨u, hu.1.1, lt_of_le_of_ne hu.1.2 hun, hu.2, fun t hut htb ht =>
    (not_le_of_gt hut) ((isMaxOn_iff.mp hm) t ⟨⟨hu.1.1.trans hut.le, htb⟩, ht⟩)⟩

theorem first_contact {B : Set Parameter} (hB : IsClosed B) {a b : Parameter}
    (hab : a ≤ b) (ha : a ∉ B) (hb : b ∈ B) :
    ∃ u : Parameter, a < u ∧ u ≤ b ∧ u ∈ B ∧
      ∀ t : Parameter, a ≤ t → t < u → t ∉ B := by
  have hc : IsCompact (Icc a b ∩ B) := (parameter_Icc_compact a b).inter_right hB
  have hnon : (Icc a b ∩ B).Nonempty := ⟨b, ⟨hab, le_rfl⟩, hb⟩
  obtain ⟨u, hu, hm⟩ := hc.exists_isMinOn hnon continuous_subtypeVal.continuousOn
  have hun : a ≠ u := fun he => ha (he.symm ▸ hu.2)
  exact ⟨u, lt_of_le_of_ne hu.1.1 hun, hu.1.2, hu.2, fun t hat htu ht =>
    (not_le_of_gt htu) ((isMinOn_iff.mp hm) t ⟨⟨hat, htu.le.trans hu.1.2⟩, ht⟩)⟩

/-- A last contact has no open neighbourhood in the contact set. -/
theorem last_contact_not_open {B U : Set Parameter} (hU : IsOpen U) (hUB : U ⊆ B)
    {u b : Parameter} (hub : u < b)
    (havoid : ∀ t : Parameter, u < t → t ≤ b → t ∉ B) : u ∉ U := by
  intro hu
  have ho : IsOpen (Subtype.val '' U : Set ℝ) := isOpen_Ioo.isOpenMap_subtypeVal _ hU
  obtain ⟨ε, hε, hsub⟩ := Metric.isOpen_iff.mp ho u.val (mem_image_of_mem _ hu)
  have hlt : u.val < min b.val (u.val + ε) :=
    lt_min hub (by linarith)
  obtain ⟨x, hux, hxb⟩ := exists_between hlt
  have hxb' := hxb.trans_le (min_le_left b.val (u.val + ε))
  have hxball : x ∈ ball u.val ε := by
    rw [mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hux)]
    have h := hxb.trans_le (min_le_right b.val (u.val + ε))
    linarith
  obtain ⟨t, ht, he⟩ := hsub hxball
  exact havoid t (show u.val < t.val by rw [he]; exact hux)
    (show t.val ≤ b.val by rw [he]; exact hxb'.le) (hUB ht)

/-- A first contact has no open neighbourhood in the contact set. -/
theorem first_contact_not_open {B U : Set Parameter} (hU : IsOpen U) (hUB : U ⊆ B)
    {a u : Parameter} (hau : a < u)
    (havoid : ∀ t : Parameter, a ≤ t → t < u → t ∉ B) : u ∉ U := by
  intro hu
  have ho : IsOpen (Subtype.val '' U : Set ℝ) := isOpen_Ioo.isOpenMap_subtypeVal _ hU
  obtain ⟨ε, hε, hsub⟩ := Metric.isOpen_iff.mp ho u.val (mem_image_of_mem _ hu)
  have hlt : max a.val (u.val - ε) < u.val :=
    max_lt hau (by linarith)
  obtain ⟨x, hax, hxu⟩ := exists_between hlt
  have hax' := (le_max_left a.val (u.val - ε)).trans_lt hax
  have hxball : x ∈ ball u.val ε := by
    rw [mem_ball, Real.dist_eq, abs_of_neg (sub_neg.mpr hxu)]
    have h := (le_max_right a.val (u.val - ε)).trans_lt hax
    linarith
  obtain ⟨t, ht, he⟩ := hsub hxball
  exact havoid t (show a.val ≤ t.val by rw [he]; exact hax'.le)
    (show t.val < u.val by rw [he]; exact hxu) (hUB ht)

end Bolza.PaperSkeleton.MetricPants.ReferenceArcContacts
