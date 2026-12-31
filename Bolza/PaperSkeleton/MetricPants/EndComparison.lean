/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Mathlib.Topology.Connected.Basic
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Homeomorph.Defs

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.MetricPants.EndComparison

open Set

abbrev Width := {r : ℝ // 0 < r}

/-- A family of cofinal neighborhoods of the ends of an open cut piece.
At each width the neighborhoods are the connected components outside a
compact set. The same index is used at every smaller width. -/
structure EndBasis (Y : Type*) [TopologicalSpace Y] (I : Type*) where
  tail : Width → I → Set Y
  monotone_tail : ∀ i, Monotone (fun r => tail r i)
  connected : ∀ r i, IsConnected (tail r i)
  open_tail : ∀ r i, IsOpen (tail r i)
  disjoint : ∀ r, Pairwise (fun i j => Disjoint (tail r i) (tail r j))
  compact_core : ∀ r, IsCompact (⋃ i, tail r i)ᶜ
  escapes : ∀ K : Set Y, IsCompact K → ∃ r, Disjoint (⋃ i, tail r i) K

variable {Y I J : Type*} [TopologicalSpace Y]

theorem tail_in_one (B : EndBasis Y I) (r : Width) {U : Set Y}
    (hU : IsConnected U) (h : U ⊆ ⋃ i, B.tail r i) :
    ∃! i, U ⊆ B.tail r i := by
  classical
  obtain ⟨x, hx⟩ := hU.nonempty
  obtain ⟨i, hi⟩ := mem_iUnion.mp (h hx)
  let V := ⋃ j : {j : I // j ≠ i}, B.tail r j.val
  have hdisj : Disjoint (B.tail r i) V := by
    rw [Set.disjoint_iUnion_right]
    exact fun j => B.disjoint r (Ne.symm j.property)
  have hcover : U ⊆ B.tail r i ∪ V := by
    intro y hy
    obtain ⟨j, hj⟩ := mem_iUnion.mp (h hy)
    by_cases hji : j = i
    · exact Or.inl (hji ▸ hj)
    · exact Or.inr (mem_iUnion.mpr ⟨⟨j, hji⟩, hj⟩)
  refine ⟨i, hU.isPreconnected.subset_left_of_subset_union (B.open_tail r i)
    (isOpen_iUnion fun j : {j : I // j ≠ i} => B.open_tail r j.val) hdisj hcover
    ⟨x, hx, hi⟩, ?_⟩
  intro j hj
  by_contra hji
  exact Set.disjoint_left.mp (B.disjoint r hji) (hj hx) hi

/-- The tail systems approach the same end when each target neighborhood
contains a sufficiently small source neighborhood. -/
def Matches (B : EndBasis Y I) (E : EndBasis Y J) (i : I) (j : J) : Prop :=
  ∀ r, ∃ s, B.tail s i ⊆ E.tail r j

private theorem tails_meet (B : EndBasis Y I) (s t : Width) (i : I) :
    (B.tail s i ∩ B.tail t i).Nonempty := by
  let u : Width := ⟨min s.val t.val, lt_min s.property t.property⟩
  obtain ⟨x, hx⟩ := (B.connected u i).nonempty
  exact ⟨x, B.monotone_tail i (show u ≤ s from min_le_left _ _) hx,
    B.monotone_tail i (show u ≤ t from min_le_right _ _) hx⟩

theorem match_unique (B : EndBasis Y I) (E : EndBasis Y J) (i : I) :
    ∃! j, Matches B E i j := by
  classical
  let r₀ : Width := ⟨1, zero_lt_one⟩
  have hex (r : Width) : ∃ (s : Width) (j : J), B.tail s i ⊆ E.tail r j := by
    obtain ⟨s, hs⟩ := B.escapes _ (E.compact_core r)
    have hsub : B.tail s i ⊆ ⋃ j, E.tail r j := by
      intro x hx
      by_contra hnx
      exact Set.disjoint_left.mp hs (mem_iUnion.mpr ⟨i, hx⟩) hnx
    obtain ⟨j, hj, _⟩ := tail_in_one E r (B.connected s i) hsub
    exact ⟨s, j, hj⟩
  obtain ⟨s₀, j₀, h₀⟩ := hex r₀
  refine ⟨j₀, ?_, ?_⟩
  · intro r
    let u : Width := ⟨min r.val r₀.val, lt_min r.property r₀.property⟩
    obtain ⟨s, j, hj⟩ := hex u
    obtain ⟨x, hx, hx₀⟩ := tails_meet B s s₀ i
    have he : j = j₀ := by
      by_contra hne
      exact Set.disjoint_left.mp (E.disjoint r₀ hne)
        (E.monotone_tail j (show u ≤ r₀ from min_le_right _ _) (hj hx)) (h₀ hx₀)
    subst j
    exact ⟨s, hj.trans (E.monotone_tail j₀ (show u ≤ r from min_le_left _ _))⟩
  · intro j h
    obtain ⟨s, hs⟩ := h r₀
    obtain ⟨x, hx, hx₀⟩ := tails_meet B s s₀ i
    by_contra hne
    exact Set.disjoint_left.mp (E.disjoint r₀ hne) (hs hx) (h₀ hx₀)

private theorem matches_refl (B : EndBasis Y I) (i : I) : Matches B B i i :=
  fun r => ⟨r, Subset.rfl⟩

private theorem matches_trans {K : Type*} {B : EndBasis Y I} {E : EndBasis Y J}
    {F : EndBasis Y K} {i : I} {j : J} {k : K}
    (h : Matches B E i j) (h' : Matches E F j k) : Matches B F i k := by
  intro r
  obtain ⟨t, ht⟩ := h' r
  obtain ⟨s, hs⟩ := h t
  exact ⟨s, hs.trans ht⟩

theorem ends_equiv (B : EndBasis Y I) (E : EndBasis Y J) :
    ∃ e : I ≃ J, ∀ i, Matches B E i (e i) ∧ Matches E B (e i) i := by
  classical
  let f (i : I) : J := Classical.choose (match_unique B E i).exists
  let g (j : J) : I := Classical.choose (match_unique E B j).exists
  have hf (i : I) : Matches B E i (f i) := Classical.choose_spec (match_unique B E i).exists
  have hg (j : J) : Matches E B j (g j) := Classical.choose_spec (match_unique E B j).exists
  have hgf (i : I) : g (f i) = i :=
    (match_unique B B i).unique (matches_trans (hf i) (hg (f i))) (matches_refl B i)
  have hfg (j : J) : f (g j) = j :=
    (match_unique E E j).unique (matches_trans (hg j) (hf (g j))) (matches_refl E j)
  refine ⟨⟨f, g, hgf, hfg⟩, fun i => ⟨hf i, ?_⟩⟩
  have h := hg (f i)
  rw [hgf i] at h
  exact h

/-- Transport end neighborhoods through the supplied homeomorphism. -/
def pullback {Z : Type*} [TopologicalSpace Z] (B : EndBasis Z I) (e : Y ≃ₜ Z) :
    EndBasis Y I where
  tail r i := e ⁻¹' B.tail r i
  monotone_tail i _ _ h := preimage_mono (B.monotone_tail i h)
  connected r i := (B.connected r i).preimage_of_isOpenMap e.injective e.isOpenMap
    (by rw [e.surjective.range_eq]; exact subset_univ _)
  open_tail r i := (B.open_tail r i).preimage e.continuous
  disjoint r _ _ h := (B.disjoint r h).preimage e
  compact_core r := by
    have h := (B.compact_core r).image e.symm.continuous
    convert h using 1
    ext x
    constructor
    · intro hx
      exact ⟨e x, fun he => hx (by
        obtain ⟨i, hi⟩ := mem_iUnion.mp he
        exact mem_iUnion.mpr ⟨i, hi⟩), e.symm_apply_apply x⟩
    · rintro ⟨z, hz, rfl⟩ h
      obtain ⟨i, hi⟩ := mem_iUnion.mp h
      apply hz
      exact mem_iUnion.mpr ⟨i, by simpa only [mem_preimage, e.apply_symm_apply] using hi⟩
  escapes K hK := by
    obtain ⟨r, hr⟩ := B.escapes (e '' K) (hK.image e.continuous)
    refine ⟨r, Set.disjoint_left.mpr ?_⟩
    intro x hx hxK
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    exact Set.disjoint_left.mp hr (mem_iUnion.mpr ⟨i, hi⟩) (mem_image_of_mem _ hxK)

end Bolza.PaperSkeleton.MetricPants.EndComparison
