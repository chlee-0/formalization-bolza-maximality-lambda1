/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.G4AmbientBridgeCylinderAnnulus
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.G4TorusSidesTranslatedCylinderBand

open Set Topology Bolza.G4TorusSidesAnnulusBank

private theorem map_nonnull {Y : Type*} [TopologicalSpace Y] (T : Y ≃ₜ Y)
    {z : Y} (Q : Path z z) (he : ¬ Q.Homotopic (Path.refl z)) :
    ¬ (Q.map T.continuous).Homotopic (Path.refl (T z)) := by
  rintro ⟨H⟩
  apply he
  refine ⟨{
    toFun := fun p => T.symm (H p)
    continuous_toFun := T.symm.continuous.comp H.continuous
    map_zero_left := ?_
    map_one_left := ?_
    prop' := ?_ }⟩
  · intro t
    change T.symm (H (0, t)) = Q t
    rw [H.apply_zero]
    exact T.symm_apply_apply (Q t)
  · intro t
    change T.symm (H (1, t)) = z
    rw [H.apply_one]
    exact T.symm_apply_apply z
  · intro s t ht
    change T.symm (H (s, t)) = Q t
    rw [H.eq_fst s ht]
    exact T.symm_apply_apply (Q t)

/-- Translate the reference bank of the marked cylinder annulus to
any radial level disjoint from the lifted trace. -/
theorem exists_band_at_level {z : ℝ × UnitAddCircle} (Q : Path z z)
    (hq : InjOn Q {t : unitInterval | (t : ℝ) < 1})
    (he : ¬ Q.Homotopic (Path.refl z)) (r : ℝ)
    (hr : ∀ t : unitInterval, (Q t).1 ≠ r) :
    ∃ (K : Set (ℝ × UnitAddCircle)) (C : unitInterval × UnitAddCircle ≃ₜ K),
      IsCompact K ∧ level C 0 = range Q ∧ level C 1 = {r} ×ˢ (univ : Set UnitAddCircle) ∧
      frontier K = range Q ∪ ({r} ×ˢ (univ : Set UnitAddCircle)) := by
  let T := (Homeomorph.addRight (-r)).prodCongr (Homeomorph.refl UnitAddCircle)
  let P := Q.map T.continuous
  have hp : InjOn P {t : unitInterval | (t : ℝ) < 1} :=
    fun s hs t ht h => hq hs ht (T.injective (show T (Q s) = T (Q t) from h))
  have hd : Disjoint (range P) ({0} ×ˢ (univ : Set UnitAddCircle)) := by
    apply disjoint_left.mpr
    rintro _ ⟨t, rfl⟩ h
    have hzero : (Q t).1 + -r = 0 := h.1
    exact hr t (by linarith)
  obtain ⟨A, D, _, hD₀, hD₁, hfront⟩ :=
    G4AmbientBridgeCylinderAnnulus.exists_marked_cylinder_annulus P hp (map_nonnull T Q he) hd
  let K := T ⁻¹' A
  have hsub : A ⊆ range T := by
    rw [T.surjective.range_eq]
    exact subset_univ A
  let E : K ≃ₜ A := T.isEmbedding.homeomorphOfSubsetRange hsub
  let C : unitInterval × UnitAddCircle ≃ₜ K := D.trans E.symm
  have hC (v : unitInterval × UnitAddCircle) : T (C v).val = (D v).val := by
    change T (E.symm (D v)).val = (D v).val
    exact congrArg Subtype.val (E.apply_symm_apply (D v))
  have hl (t : unitInterval) : level C t = T ⁻¹' level D t := by
    ext p
    constructor
    · rintro ⟨θ, rfl⟩
      exact ⟨θ, (hC (t, θ)).symm⟩
    · rintro ⟨θ, hθ⟩
      exact ⟨θ, T.injective ((hC (t, θ)).trans hθ)⟩
  have hpreQ : T ⁻¹' range P = range Q := by
    change T ⁻¹' range (T ∘ Q) = range Q
    rw [range_comp, Set.preimage_image_eq _ T.injective]
  have hpreR : T ⁻¹' ({0} ×ˢ (univ : Set UnitAddCircle)) = {r} ×ˢ univ := by
    ext p
    change (p.1 + -r = 0 ∧ p.2 ∈ (univ : Set UnitAddCircle)) ↔
      (p.1 = r ∧ p.2 ∈ (univ : Set UnitAddCircle))
    exact ⟨fun h => ⟨by linarith only [h.1], h.2⟩, fun h => ⟨by linarith only [h.1], h.2⟩⟩
  letI periodPositive : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  have hK : IsCompact K := by
    have hR : range ((Subtype.val : K → ℝ × UnitAddCircle) ∘ C) = K := by
      rw [C.surjective.range_comp, Subtype.range_val]
    rw [← hR]
    exact isCompact_range (continuous_subtypeVal.comp C.continuous)
  refine ⟨K, C, hK, ?_, ?_, ?_⟩
  · rw [hl, hD₀, hpreQ]
  · rw [hl, hD₁, hpreR]
  · change frontier (T ⁻¹' A) = _
    rw [← T.preimage_frontier, hfront, preimage_union, hpreQ, hpreR]

end Bolza.G4TorusSidesTranslatedCylinderBand
