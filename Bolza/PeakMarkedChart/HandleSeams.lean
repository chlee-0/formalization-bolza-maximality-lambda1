/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PeakMarkedChart.OverlapHandles

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PeakMarkedChart.HandleSeams

open Set Topology Function PaperSkeleton.Model
open HyperellipticQuotientG9SeparatorCrossingPair HyperellipticQuotientG9SeparatorCollarBands
open HyperellipticQuotientG9SeparatorMarkedOverlap
open PeakMarkedChart.OverlapBands PeakMarkedChart.OverlapHandles
open scoped unitInterval

variable {Y : Type*} [TopologicalSpace Y] {A : Set Y}
variable {q : C(unitInterval × unitInterval, Y)}

private def reverse : (unitInterval × unitInterval) ≃ₜ (unitInterval × unitInterval) where
  toFun w := (w.1, unitInterval.symm w.2)
  invFun w := (w.1, unitInterval.symm w.2)
  left_inv w := Prod.ext rfl (unitInterval.symm_symm w.2)
  right_inv w := Prod.ext rfl (unitInterval.symm_symm w.2)
  continuous_toFun := continuous_fst.prodMk (unitInterval.continuous_symm.comp continuous_snd)
  continuous_invFun := continuous_fst.prodMk (unitInterval.continuous_symm.comp continuous_snd)

/-- Orient each handle so that both seam identifications preserve
the transverse parameter and the chosen end label. -/
theorem exists_labelled_handle (H : Handle A q) :
    ∃ K : Handle A q, ∀ s : unitInterval, K.map (s, 0) = q (s, 0) ∧ K.map (s, 1) = q (s, 1) := by
  rcases H.ends with he | he
  · let f := H.map.comp reverse.toContinuousMap
    have hf : ∀ s : unitInterval, f (s, 0) = q (s, 0) ∧ f (s, 1) = q (s, 1) := by
      intro s
      change H.map (s, unitInterval.symm 0) = q (s, 0) ∧ H.map (s, unitInterval.symm 1) = q (s, 1)
      rw [unitInterval.symm_zero, unitInterval.symm_one]
      exact ⟨(he s).2, (he s).1⟩
    refine ⟨⟨f, H.embedded.comp reverse.isEmbedding,
      (congrArg (fun B => range q ∪ B) (reverse.surjective.range_comp H.map)).trans H.cover,
      ?_, Or.inr hf⟩, hf⟩
    intro w
    change H.map (reverse w) ∈ range q ↔ w.2 = 0 ∨ w.2 = 1
    rw [H.contact]
    change unitInterval.symm w.2 = 0 ∨ unitInterval.symm w.2 = 1 ↔ w.2 = 0 ∨ w.2 = 1
    have h₀ : unitInterval.symm w.2 = 0 ↔ w.2 = 1 := by
      constructor
      · intro h
        exact unitInterval.symm_bijective.injective (h.trans unitInterval.symm_one.symm)
      · intro h
        exact (congrArg unitInterval.symm h).trans unitInterval.symm_one
    have h₁ : unitInterval.symm w.2 = 1 ↔ w.2 = 0 := by
      constructor
      · intro h
        exact unitInterval.symm_bijective.injective (h.trans unitInterval.symm_zero.symm)
      · intro h
        exact (congrArg unitInterval.symm h).trans unitInterval.symm_zero
    rw [h₀, h₁, or_comm]
  · exact ⟨H, he⟩

/-- In one band, the rectangle and the handle identify exactly the two
ordered attachment intervals. -/
theorem seam_eq_iff (hq : Injective q) (H : Handle A q)
    (hH : ∀ s : unitInterval, H.map (s, 0) = q (s, 0) ∧ H.map (s, 1) = q (s, 1))
    (p w : unitInterval × unitInterval) :
    H.map p = q w ↔ p = w ∧ (p.2 = 0 ∨ p.2 = 1) := by
  have hmatch (he : p.2 = 0 ∨ p.2 = 1) : H.map p = q p := by
    obtain ⟨s, t⟩ := p
    change t = 0 ∨ t = 1 at he
    rcases he with rfl | rfl
    · exact (hH s).1
    · exact (hH s).2
  constructor
  · intro he
    have ht := (H.contact p).mp ⟨w, he.symm⟩
    exact ⟨hq ((hmatch ht).symm.trans he), ht⟩
  · rintro ⟨rfl, ht⟩
    exact hmatch ht

variable {X : GenusTwo} {P : CrossingPair X} {U : Set X.val.carrier}

/-- The handles in the actual two bands meet just at the four
corners, and the collar coordinates identify each corner exactly. -/
theorem handles_eq_iff (O : MarkedOverlap P U)
    (H : Handle (band O.first O.r) (patch O))
    (K : Handle (band O.second O.s) (swappedPatch O))
    (hH : ∀ s : unitInterval, H.map (s, 0) = patch O (s, 0) ∧ H.map (s, 1) = patch O (s, 1))
    (hK : ∀ s : unitInterval, K.map (s, 0) = swappedPatch O (s, 0) ∧ K.map (s, 1) = swappedPatch O (s, 1))
    (p w : unitInterval × unitInterval) :
    H.map p = K.map w ↔
      p = (w.2, w.1) ∧ (p.2 = 0 ∨ p.2 = 1) ∧ (w.2 = 0 ∨ w.2 = 1) := by
  constructor
  · intro h
    have h₁ : H.map p ∈ band O.first O.r :=
      H.cover.subset (Or.inr (mem_range_self p))
    have h₂ : K.map w ∈ band O.second O.s :=
      K.cover.subset (Or.inr (mem_range_self w))
    have hmeet : H.map p ∈ band O.first O.r ∩ band O.second O.s :=
      ⟨h₁, show H.map p ∈ band O.second O.s by rw [h]; exact h₂⟩
    obtain ⟨u, hu⟩ := (patch_range O).symm.subset hmeet
    have hp := (seam_eq_iff (patch_injective O) H hH p u).mp hu.symm
    have hw := (seam_eq_iff (swappedPatch_injective O) K hK w (u.2, u.1)).mp (by
      change K.map w = patch O (u.1, u.2)
      exact h.symm.trans hu.symm)
    exact ⟨hp.1.trans (Prod.ext (congrArg Prod.snd hw.1).symm (congrArg Prod.fst hw.1).symm),
      hp.2, hw.2⟩
  · rintro ⟨hp, h₁, h₂⟩
    exact ((seam_eq_iff (patch_injective O) H hH p (w.2, w.1)).mpr ⟨hp, h₁⟩).trans
      (((seam_eq_iff (swappedPatch_injective O) K hK w w).mpr ⟨rfl, h₂⟩).symm)

end Bolza.PeakMarkedChart.HandleSeams
