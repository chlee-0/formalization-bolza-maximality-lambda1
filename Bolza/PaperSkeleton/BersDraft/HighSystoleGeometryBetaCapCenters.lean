/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.HighSystoleGeometryBetaCapAvoidance
import Mathlib.Data.Fintype.EquivFin

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.HighSystoleGeometryBetaCapCenters

open Set Topology Filter
open HighSystoleGeometryBetaCapAvoidance

variable {ι : Type*} [Finite ι]

private theorem single_center_step {U : Set ℂ} (ho : IsOpen U) (hc : IsPreconnected U)
    {p : ι → ℂ} (hp : Function.Injective p) (hin : ∀ i, p i ∈ U) (i : ι)
    {z : ℂ} (hz : z ∈ U) (hne : ∀ j, j ≠ i → p j ≠ z) :
    ∃ (G : ℂ ≃ₜ ℂ) (K : Set ℂ), IsCompact K ∧ K ⊆ U ∧
      (∀ q ∉ K, G q = q) ∧ G (p i) = z ∧
      (∀ᶠ q in 𝓝 (p i), dist (G q) z = dist q (p i)) ∧
      ∀ j, j ≠ i → G (p j) = p j ∧ (∀ᶠ q in 𝓝 (p j), G q = q) := by
  let D := p '' {j | j ≠ i}
  have hD : D.Finite := (toFinite _).image _
  have hxi : p i ∈ U \ D := ⟨hin i, by
    rintro ⟨j, hj, he⟩
    exact hj (hp he)⟩
  have hzi : z ∈ U \ D := ⟨hz, by
    rintro ⟨j, hj, he⟩
    exact hne j hj he⟩
  obtain ⟨G, K, hK, hKU, hG, hdist, hfix⟩ := capMotion_avoids_finite ho hc hD hxi hzi
  refine ⟨G, K, hK, hKU.trans sdiff_subset, hfix, hG, hdist, fun j hj => ?_⟩
  have hn : p j ∉ K := fun h => (hKU h).2 ⟨j, hj, rfl⟩
  have hnear : ∀ᶠ q in 𝓝 (p j), q ∉ K := hK.isClosed.isOpen_compl.mem_nhds hn
  exact ⟨hfix _ hn, Filter.Eventually.mono hnear (fun q hq => hfix q hq)⟩

/-- Move a finite marked configuration to a disjoint target configuration.
The homeomorphism is compactly supported and is a radial isometry
near every marked center. -/
theorem exists_move_disjoint_centers {U : Set ℂ} (ho : IsOpen U) (hc : IsPreconnected U)
    (c d : ι → ℂ) (hc' : Function.Injective c) (hd' : Function.Injective d)
    (hdis : Disjoint (range c) (range d)) (hcu : ∀ i, c i ∈ U) (hdu : ∀ i, d i ∈ U) :
    ∃ (H : ℂ ≃ₜ ℂ) (K : Set ℂ), IsCompact K ∧ K ⊆ U ∧ (∀ p ∉ K, H p = p) ∧
      ∀ i, H (c i) = d i ∧ (∀ᶠ p in 𝓝 (c i), dist (H p) (d i) = dist p (c i)) := by
  classical
  letI centersFintype : Fintype ι := Fintype.ofFinite ι
  let p (I : Finset ι) (j : ι) := if j ∈ I then d j else c j
  have hne (i j : ι) : c i ≠ d j := fun h =>
    disjoint_left.mp hdis (mem_range_self i) ⟨j, h.symm⟩
  have hp (I : Finset ι) : Function.Injective (p I) := by
    intro j k he
    by_cases hj : j ∈ I <;> by_cases hk : k ∈ I
    · exact hd' (by simpa [p, hj, hk] using he)
    · exact (hne k j (by simpa [p, hj, hk] using he.symm)).elim
    · exact (hne j k (by simpa [p, hj, hk] using he)).elim
    · exact hc' (by simpa [p, hj, hk] using he)
  have hpin (I : Finset ι) (j : ι) : p I j ∈ U := by
    by_cases hj : j ∈ I
    · simpa [p, hj] using hdu j
    · simpa [p, hj] using hcu j
  have hI (I : Finset ι) : ∃ (H : ℂ ≃ₜ ℂ) (K : Set ℂ), IsCompact K ∧ K ⊆ U ∧
      (∀ x ∉ K, H x = x) ∧ ∀ j, H (c j) = p I j ∧
        (∀ᶠ x in 𝓝 (c j), dist (H x) (p I j) = dist x (c j)) := by
    induction I using Finset.induction_on with
    | empty =>
      exact ⟨Homeomorph.refl _, ∅, isCompact_empty, empty_subset _, fun _ _ => rfl,
        fun j => by simp [p]⟩
    | @insert i I hi ih =>
      obtain ⟨H, A, hA, hAU, hfix, hH⟩ := ih
      have htarget (j : ι) (hj : j ≠ i) : p I j ≠ d i := by
        by_cases h : j ∈ I
        · simpa [p, h] using fun he : d j = d i => hj (hd' he)
        · simpa [p, h] using hne j i
      obtain ⟨G, B, hB, hBU, gfix, hGi, hgerm, hother⟩ :=
        single_center_step ho hc (hp I) (hpin I) i (hdu i) htarget
      refine ⟨H.trans G, A ∪ B, hA.union hB, union_subset hAU hBU, ?_, ?_⟩
      · intro z hz
        change G (H z) = z
        rw [hfix z (fun h => hz (Or.inl h)), gfix z (fun h => hz (Or.inr h))]
      · intro j
        have ht : Tendsto H (𝓝 (c j)) (𝓝 (p I j)) := by
          rw [← (hH j).1]
          exact H.continuous.continuousAt.tendsto
        by_cases hj : j = i
        · subst j
          have hdI : p (insert i I) i = d i := by simp [p]
          rw [hdI]
          refine ⟨?_, ?_⟩
          · change G (H (c i)) = d i
            rw [(hH i).1, hGi]
          · filter_upwards [ht.eventually hgerm, (hH i).2] with x h1 h2
            exact h1.trans h2
        · have he : p (insert i I) j = p I j := by simp [p, hj]
          rw [he]
          obtain ⟨hjG, hjgerm⟩ := hother j hj
          refine ⟨?_, ?_⟩
          · change G (H (c j)) = p I j
            rw [(hH j).1, hjG]
          · filter_upwards [ht.eventually hjgerm, (hH j).2] with x h1 h2
            change dist (G (H x)) (p I j) = _
            rw [h1, h2]
  obtain ⟨H, K, hK, hKU, hfix, hH⟩ := hI Finset.univ
  exact ⟨H, K, hK, hKU, hfix, fun j => by simpa [p] using hH j⟩

end Bolza.PaperSkeleton.BersDraft.HighSystoleGeometryBetaCapCenters
