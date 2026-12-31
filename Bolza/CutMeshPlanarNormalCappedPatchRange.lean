/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.CutMeshPlanarNormalChamberRimContact
public import Bolza.CutMeshPlanarNormalSphereDisks

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.CutMeshPlanarNormalCappedPatchRange

open Set Metric
open CutMeshPlanarNormalDiskChambers CutMeshPlanarNormalChamberFrontier
open CutMeshPlanarNormalChamberRimContact CutMeshPlanarNormalSphereDisks
open CutMeshPlanarNormalSphereCapInversion

variable {ι κ : Type*} [Finite ι] (p q : ι → ℂ) (r : ι → ℝ)

theorem band_disjoint_chamber_interior (hne : ∀ i, p i ≠ q i)
    (i : ι) (s : ι → Bool) :
    Disjoint (closedBand (p i) (q i) (r i)) (interior (closure (strictChamber p q r s))) := by
  apply Set.disjoint_left.mpr
  intro z hz hc
  have hs : strictChamber p q r s ⊆ weakChamber p q r s :=
    fun _ x => ⟨x.1, fun j => (x.2 j).le⟩
  have hw := interior_mono (closure_minimal hs (weakChamber_closed p q r s)) hc
  rw [interior_weakChamber p q r s hne] at hw
  have ha : |CutMeshPlanarNormalChordLine.chordSide (p i) (q i) z| ≤ r i := hz.2
  have hl : r i < signedSide (p i) (q i) (s i) z := hw.2 i
  have hx := abs_le.mp ha
  cases hb : s i
  · have hl' : r i < signedSide (p i) (q i) false z := by simpa only [hb] using hl
    change r i < -CutMeshPlanarNormalChordLine.chordSide (p i) (q i) z at hl'
    have hneg : -CutMeshPlanarNormalChordLine.chordSide (p i) (q i) z ≤ r i := by
      simpa only [neg_neg] using (neg_le_neg hx.1)
    exact (not_lt_of_ge hneg) hl'
  · have hl' : r i < signedSide (p i) (q i) true z := by simpa only [hb] using hl
    change r i < CutMeshPlanarNormalChordLine.chordSide (p i) (q i) z at hl'
    exact (not_lt_of_ge hx.2) hl'

/-- The front patches cover the disk with exactly the designated cap
interiors removed. The bands themselves remain whole. -/
theorem capped_disk_patch_cover (hr : ∀ i, 0 < r i) (hne : ∀ i, p i ≠ q i)
    (L : κ → (ι → Bool)) (cap : κ → Set ℂ)
    (hcap : ∀ k, cap k ⊆ interior (closure (strictChamber p q r (L k)))) :
    let K := ⋃ k, interior (cap k)
    (⋃ i, closedBand (p i) (q i) (r i)) ∪
      (⋃ s, closure (strictChamber p q r s) \ K) = closedBall (0 : ℂ) 1 \ K := by
  let K := ⋃ k, interior (cap k)
  have hdis : Disjoint (⋃ i, closedBand (p i) (q i) (r i)) K := by
    apply Set.disjoint_left.mpr
    intro z hb hk
    obtain ⟨i, hi⟩ := mem_iUnion.mp hb
    obtain ⟨k, hk⟩ := mem_iUnion.mp hk
    exact Set.disjoint_left.mp (band_disjoint_chamber_interior p q r hne i (L k))
      hi (hcap k (interior_subset hk))
  let bands := ⋃ i, closedBand (p i) (q i) (r i)
  let chambers := ⋃ s, closure (strictChamber p q r s)
  have h := bands_and_closed_chambers_cover p q r hr
  change bands ∪ chambers = closedBall (0 : ℂ) 1 at h
  change bands ∪ (⋃ s, closure (strictChamber p q r s) \ K) = closedBall (0 : ℂ) 1 \ K
  rw [← h]
  ext z
  constructor
  · rintro (hb | hc)
    · exact ⟨Or.inl hb, fun hk => Set.disjoint_left.mp hdis hb hk⟩
    · obtain ⟨s, hs, hn⟩ := mem_iUnion.mp hc
      exact ⟨Or.inr (mem_iUnion.mpr ⟨s, hs⟩), hn⟩
  · rintro ⟨hb | hc, hK⟩
    · exact Or.inl hb
    · obtain ⟨s, hs⟩ := mem_iUnion.mp hc
      exact Or.inr (mem_iUnion.mpr ⟨s, hs, hK⟩)

/-- Including the back disk fills exactly the complement of the
three cap interiors in the one-point plane. -/
theorem capped_sphere_patch_cover (hr : ∀ i, 0 < r i) (hne : ∀ i, p i ≠ q i)
    (L : κ → (ι → Bool)) (cap : κ → Set ℂ)
    (hcap : ∀ k, cap k ⊆ interior (closure (strictChamber p q r (L k)))) :
    let K := ⋃ k, interior (cap k)
    range roundSphereBack ∪
      (includeComplex '' ((⋃ i, closedBand (p i) (q i) (r i)) ∪
        (⋃ s, closure (strictChamber p q r s) \ K))) =
      (⋃ k, includeComplex '' interior (cap k))ᶜ := by
  let K := ⋃ k, interior (cap k)
  have hK : K ⊆ ball (0 : ℂ) 1 := by
    intro z hz
    obtain ⟨k, hk⟩ := mem_iUnion.mp hz
    have hcl : closure (strictChamber p q r (L k)) ⊆ closedBall (0 : ℂ) 1 :=
      closure_minimal (fun _ hz => hz.1) isClosed_closedBall
    have h := interior_mono hcl (hcap k (interior_subset hk))
    rwa [interior_closedBall _ one_ne_zero] at h
  change range roundSphereBack ∪
    (includeComplex '' ((⋃ i, closedBand (p i) (q i) (r i)) ∪
      (⋃ s, closure (strictChamber p q r s) \ K))) = _
  have hI : (⋃ k, includeComplex '' interior (cap k)) = includeComplex '' K := image_iUnion.symm
  rw [hI, capped_disk_patch_cover p q r hr hne L cap hcap, roundSphereBack_range]
  ext z
  constructor
  · rintro (hz | ⟨x, hx, rfl⟩) hKz
    · exact hz (image_mono hK hKz)
    · obtain ⟨y, hy, he⟩ := hKz
      exact hx.2 ((OnePoint.coe_eq_coe.mp he) ▸ hy)
  · intro hz
    by_cases h : z ∈ includeComplex '' ball (0 : ℂ) 1
    · obtain ⟨x, hx, rfl⟩ := h
      exact Or.inr ⟨x, ⟨ball_subset_closedBall hx, fun hk => hz ⟨x, hk, rfl⟩⟩, rfl⟩
    · exact Or.inl h

end Bolza.CutMeshPlanarNormalCappedPatchRange
