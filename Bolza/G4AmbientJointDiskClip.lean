/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Mathlib.Analysis.Complex.Convex
public import Mathlib.Topology.ContinuousMap.Basic
import all Bolza.G4AnnulusContactWindows
import Mathlib.Topology.Connected.Clopen

@[expose] public section
set_option autoImplicit false

namespace Bolza.G4AmbientJointDiskClip

open Set Topology
open G4AnnulusContactWindows (open_window_endpoints)

private theorem two_hits_are_extremes {F : C(ℝ, ℂ)} {J : Set ℂ} {l r : ℝ}
    (hl : F l ∈ J) (hr : F r ∈ J) (hne : F l ≠ F r)
    (hbound : ∃ p q : ℂ, range F ∩ J ⊆ {p, q}) :
    range F ∩ J ⊆ {F l, F r} := by
  obtain ⟨p, q, hbound⟩ := hbound
  intro z hz
  have hp := hbound (show F l ∈ range F ∩ J from ⟨mem_range_self l, hl⟩)
  have hq := hbound (show F r ∈ range F ∩ J from ⟨mem_range_self r, hr⟩)
  have hz' := hbound hz
  simp only [mem_insert_iff, mem_singleton_iff] at hp hq hz' ⊢
  rcases hp with hp | hp <;> rcases hq with hq | hq
  · exact (hne (hp.trans hq.symm)).elim
  · exact hz'.imp (fun h => h.trans hp.symm) (fun h => h.trans hq.symm)
  · exact hz'.symm.imp (fun h => h.trans hp.symm) (fun h => h.trans hq.symm)
  · exact (hne (hp.trans hq.symm)).elim

private theorem open_span_inside (F : C(ℝ, ℂ)) {A : Set ℂ} (hA : IsClosed A)
    {l r s : ℝ} (hs : s ∈ Ioo l r) (hsA : F s ∈ interior A)
    (havoid : ∀ t ∈ Ioo l r, F t ∉ frontier A) :
    MapsTo F (Ioo l r) (interior A) := by
  have hcover : Ioo l r ⊆ F ⁻¹' interior A ∪ F ⁻¹' Aᶜ := by
    intro t ht
    by_cases h : F t ∈ A
    · exact Or.inl ((mem_interior_iff_notMem_frontier h).mpr (havoid t ht))
    · exact Or.inr h
  exact isPreconnected_Ioo.subset_left_of_subset_union
    (isOpen_interior.preimage F.continuous) (hA.isOpen_compl.preimage F.continuous)
    ((disjoint_compl_right.mono_left interior_subset).preimage F) hcover ⟨s, hs, hsA⟩

/-- Two rim hits suffice for a full closed parameter span. Compactness
gives the extreme parameters, and the open span cannot leave the disk
without creating a third rim hit. -/
theorem exists_full_span_of_two_rim_hits (F : C(ℝ, ℂ)) (hi : Function.Injective F)
    {A : Set ℂ} (hA : IsClosed A) (hpre : IsCompact (F ⁻¹' A))
    (hvisit : (range F ∩ interior A).Nonempty)
    (hbound : ∃ p q : ℂ, range F ∩ frontier A ⊆ {p, q}) :
    ∃ l r : ℝ, l < r ∧ F ⁻¹' A = Icc l r ∧
      F l ∈ frontier A ∧ F r ∈ frontier A ∧ MapsTo F (Ioo l r) (interior A) := by
  obtain ⟨_, ⟨s, rfl⟩, hs⟩ := hvisit
  let W := F ⁻¹' interior A
  have hW : IsOpen W := isOpen_interior.preimage F.continuous
  have hsub : W ⊆ F ⁻¹' A := preimage_mono interior_subset
  have hsW : s ∈ W := hs
  obtain ⟨l, hl, hmin⟩ := hpre.exists_isLeast ⟨s, hsub hsW⟩
  obtain ⟨r, hr, hmax⟩ := hpre.exists_isGreatest ⟨s, hsub hsW⟩
  obtain ⟨⟨u, hu, hus⟩, ⟨v, hv, hsv⟩⟩ := open_window_endpoints hW hsW
  have hls : l < s := (hmin (hsub hu)).trans_lt hus
  have hsr : s < r := hsv.trans_le (hmax (hsub hv))
  have hlf : F l ∈ frontier A := by
    apply (mem_frontier_iff_notMem_interior (show F l ∈ A from hl)).mpr
    intro h
    obtain ⟨p, hp, hpl⟩ := (open_window_endpoints hW (show l ∈ W from h)).1
    exact hpl.not_ge (hmin (hsub hp))
  have hrf : F r ∈ frontier A := by
    apply (mem_frontier_iff_notMem_interior (show F r ∈ A from hr)).mpr
    intro h
    obtain ⟨q, hq, hrq⟩ := (open_window_endpoints hW (show r ∈ W from h)).2
    exact hrq.not_ge (hmax (hsub hq))
  have hlr := hls.trans hsr
  have hhits := two_hits_are_extremes hlf hrf (fun he => hlr.ne (hi he)) hbound
  have hin := open_span_inside F hA ⟨hls, hsr⟩ hs (by
    intro t ht hf
    have he := hhits (show F t ∈ range F ∩ frontier A from ⟨mem_range_self t, hf⟩)
    simp only [mem_insert_iff, mem_singleton_iff] at he
    exact he.elim (fun h => ht.1.ne (hi h).symm) (fun h => ht.2.ne (hi h)))
  refine ⟨l, r, hlr, Subset.antisymm (fun t ht => ⟨hmin ht, hmax ht⟩) ?_, hlf, hrf, hin⟩
  intro t ht
  by_cases htl : t = l
  · exact htl.symm ▸ hl
  by_cases htr : t = r
  · exact htr.symm ▸ hr
  exact hsub (hin (show t ∈ Ioo l r from
    ⟨lt_of_le_of_ne ht.1 (Ne.symm htl), lt_of_le_of_ne ht.2 htr⟩))

end Bolza.G4AmbientJointDiskClip
