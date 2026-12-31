/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.G4AnnulusSeamSectors
public import Mathlib.Topology.Subpath
import Mathlib.Topology.Connected.Clopen

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.G4AnnulusSeamArcRanges

open Set Metric TauCeti
open G4TorusSidesCrosscutRim G4AnnulusSeamSectors

private theorem gap_in_sector {C : Set ℂ} (S : SeamSectors C)
    {a b : ℂ} (u : Path a b) (hu : u.IsCrosscut (ball (0 : ℂ) 1))
    {I : Set unitInterval} (hI : IsPreconnected I) (i : Bool)
    (hgap : ∀ t ∈ I, u t ∉ C) {t : unitInterval}
    (ht : t ∈ I) (hside : u t ∈ S.region i) :
    u '' I ⊆ S.region i := by
  have hcover : S.region i ∪ S.region (!i) = Disk := by
    cases i
    · exact S.cover
    · exact (union_comm _ _).trans S.cover
  have hmeet : S.region i ∩ S.region (!i) = C := by
    cases i
    · exact S.meet
    · exact (inter_comm _ _).trans S.meet
  have hU : u '' I ⊆ S.region i ∪ S.region (!i) := by
    rw [hcover]
    exact (image_subset_range _ _).trans (cut_subset_disk hu)
  have hdis : (u '' I) ∩ (S.region i ∩ S.region (!i)) = ∅ := by
    rw [hmeet]
    exact eq_empty_of_forall_notMem (by
      rintro _ ⟨⟨s, hs, rfl⟩, hsC⟩
      exact hgap s hs hsC)
  have hconn := hI.image u u.continuous.continuousOn
  rcases isPreconnected_iff_subset_of_disjoint_closed.mp hconn _ _
      (S.jordan i).isClosed.isClosed_filledHull
      (S.jordan (!i)).isClosed.isClosed_filledHull hU hdis with h | h
  · exact h
  · exact (hgap t ht (hmeet.subset ⟨hside, h (mem_image_of_mem u ht)⟩)).elim

/-- A crosscut with exactly one seam contact and endpoints on opposite
rim banks keeps one whole subpath on each side after splitting. -/
theorem seam_half_ranges {C : Set ℂ} (S : SeamSectors C)
    {a b : ℂ} (u : Path a b) (hu : u.IsCrosscut (ball (0 : ℂ) 1))
    (t : unitInterval) (ht₀ : 0 < t) (ht₁ : t < 1)
    (hstart : a ∈ S.bank false) (hfinish : b ∈ S.bank true)
    (hhit : ∀ r : unitInterval, u r ∈ C ↔ r = t) :
    range u ∩ S.region false = range (u.subpath 0 t) ∧
      range u ∩ S.region true = range (u.subpath t 1) := by
  have hL := gap_in_sector S u hu isPreconnected_Iio false
    (fun r hr h => (mem_Iio.mp hr).ne ((hhit r).mp h))
    (show (0 : unitInterval) ∈ Iio t from ht₀) (by
      rw [u.source]
      exact subset_filledHull (Or.inr hstart))
  have hR := gap_in_sector S u hu isPreconnected_Ioi true
    (fun r hr h => (mem_Ioi.mp hr).ne' ((hhit r).mp h))
    (show (1 : unitInterval) ∈ Ioi t from ht₁) (by
      rw [u.target]
      exact subset_filledHull (Or.inr hfinish))
  have hmid : u t ∈ S.region false ∩ S.region true := S.meet.symm.subset ((hhit t).mpr rfl)
  have hleft (r : unitInterval) : u r ∈ S.region false ↔ r ≤ t := by
    constructor
    · intro hr
      by_contra hn
      have hlt := lt_of_not_ge hn
      exact hlt.ne' ((hhit r).mp (S.meet.subset ⟨hr, hR (mem_image_of_mem u hlt)⟩))
    · intro hr
      rcases lt_or_eq_of_le hr with hlt | rfl
      · exact hL (mem_image_of_mem u hlt)
      · exact hmid.1
  have hright (r : unitInterval) : u r ∈ S.region true ↔ t ≤ r := by
    constructor
    · intro hr
      by_contra hn
      have hlt := lt_of_not_ge hn
      exact hlt.ne ((hhit r).mp (S.meet.subset ⟨hL (mem_image_of_mem u hlt), hr⟩))
    · intro hr
      rcases lt_or_eq_of_le hr with hlt | h
      · exact hR (mem_image_of_mem u hlt)
      · exact h ▸ hmid.2
  rw [Path.range_subpath_of_le u 0 t ht₀.le, Path.range_subpath_of_le u t 1 ht₁.le]
  constructor
  · ext z
    constructor
    · rintro ⟨⟨r, rfl⟩, hr⟩
      exact ⟨r, ⟨r.property.1, (hleft r).mp hr⟩, rfl⟩
    · rintro ⟨r, hr, rfl⟩
      exact ⟨mem_range_self r, (hleft r).mpr hr.2⟩
  · ext z
    constructor
    · rintro ⟨⟨r, rfl⟩, hr⟩
      exact ⟨r, ⟨(hright r).mp hr, r.property.2⟩, rfl⟩
    · rintro ⟨r, hr, rfl⟩
      exact ⟨mem_range_self r, (hright r).mpr hr.1⟩

end Bolza.G4AnnulusSeamArcRanges
