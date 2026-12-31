/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.G4AmbientBridgePlanarAnnulus
public import Bolza.G4TorusSidesAnnulusBank
import all Bolza.G4AnnulusRadial
import all Bolza.G4AnnulusBanks
import TauCeti.AlgebraicTopology.Singular.InvarianceOfDomain

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.G4AmbientBridgeCylinderAnnulus

open Set Topology
open Bolza.G4AmbientBridgePolar
open Bolza.G4TorusSidesAnnulusBank
open Bolza.G4AnnulusRadial (planeChart planeChart_mem_interior)
open Bolza.ThinPartFermi (Plane)
open Bolza.G4AnnulusBanks (reverseInterval)

private theorem planar_frontier {A : Set ℂ} (hA : IsClosed A)
    (F : unitInterval × UnitAddCircle ≃ₜ A) :
    frontier A = level F 0 ∪ level F 1 := by
  have hdim : Module.finrank ℝ ℂ = Module.finrank ℝ Plane := by
    rw [Module.finrank_prod, Module.finrank_self, Complex.finrank_real_complex]
  have he (p : A) : p.val ∈ frontier A ↔ (F.symm p).1 = 0 ∨ (F.symm p).1 = 1 := by
    have hp := (F.symm.trans planeChart).coe_apply_mem_interior_iff (E := ℂ) (F := Plane) hdim p
    have hi : p.val ∈ interior A ↔ (F.symm p).1 ≠ 0 ∧ (F.symm p).1 ≠ 1 :=
      hp.symm.trans (planeChart_mem_interior (F.symm p))
    simp only [hA.frontier_eq, mem_sdiff, p.property, true_and, hi, not_and_or, not_not]
  apply Subset.antisymm
  · intro w hw
    let p : A := ⟨w, frontier_subset_closure.trans hA.closure_eq.subset hw⟩
    rcases (he p).mp hw with h | h
    · exact Or.inl ((mem_level_iff F 0 p).mpr h)
    · exact Or.inr ((mem_level_iff F 1 p).mpr h)
  · rintro w (⟨θ, rfl⟩ | ⟨θ, rfl⟩)
    · exact (he (F (0, θ))).mpr (Or.inl (congrArg Prod.fst (F.symm_apply_apply (0, θ))))
    · exact (he (F (1, θ))).mpr (Or.inr (congrArg Prod.fst (F.symm_apply_apply (1, θ))))

private theorem level_mark {Y : Type*} [TopologicalSpace Y] {A S T : Set Y}
    (F : unitInterval × UnitAddCircle ≃ₜ A)
    (hS : IsClosed S) (hT : IsClosed T) (hd : Disjoint S T)
    (hs : S.Nonempty) (ht : T.Nonempty)
    (hu : level F 0 ∪ level F 1 = S ∪ T) :
    ∃ E : unitInterval × UnitAddCircle ≃ₜ A, level E 0 = S ∧ level E 1 = T := by
  letI periodPositive : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  have hb (t : unitInterval) (hsub : level F t ⊆ S ∪ T) :
      level F t ⊆ S ∨ level F t ⊆ T := by
    have hc : IsPreconnected (level F t) := isPreconnected_range
      (continuous_subtypeVal.comp (F.continuous.comp (continuous_const.prodMk continuous_id)))
    exact isPreconnected_iff_subset_of_disjoint_closed.mp hc S T hS hT hsub (by
      rw [hd.inter_eq, inter_empty])
  have eq (U V : Set Y) {S T : Set Y}
      (hU : U ⊆ S) (hV : V ⊆ T) (hd : Disjoint S T) (hu : U ∪ V = S ∪ T) : U = S := by
    refine Subset.antisymm hU (fun w hw => ?_)
    have hw' : w ∈ U ∪ V := hu.symm ▸ Or.inl hw
    exact hw'.resolve_right (fun h => disjoint_left.mp hd hw (hV h))
  rcases hb 0 (subset_union_left.trans hu.subset) with h₀ | h₀ <;>
    rcases hb 1 (subset_union_right.trans hu.subset) with h₁ | h₁
  · obtain ⟨w, hw⟩ := ht
    have hm : w ∈ level F 0 ∪ level F 1 := hu.symm ▸ Or.inr hw
    exact (disjoint_left.mp hd (hm.elim (fun h => h₀ h) (fun h => h₁ h)) hw).elim
  · exact ⟨F, eq _ _ h₀ h₁ hd hu,
      eq _ _ h₁ h₀ hd.symm ((union_comm _ _).trans (hu.trans (union_comm _ _)))⟩
  · let E := (reverseInterval.prodCongr (Homeomorph.refl UnitAddCircle)).trans F
    have he₀ : level E 0 = level F 1 := by
      unfold level
      apply congrArg range
      funext θ
      change (F (unitInterval.symm 0, θ)).val = _
      rw [unitInterval.symm_zero]
    have he₁ : level E 1 = level F 0 := by
      unfold level
      apply congrArg range
      funext θ
      change (F (unitInterval.symm 1, θ)).val = _
      rw [unitInterval.symm_one]
    exact ⟨E, he₀.trans (eq _ _ h₁ h₀ hd ((union_comm _ _).trans hu)),
      he₁.trans (eq _ _ h₀ h₁ hd.symm (hu.trans (union_comm _ _)))⟩
  · obtain ⟨w, hw⟩ := hs
    have hm : w ∈ level F 0 ∪ level F 1 := hu.symm ▸ Or.inl hw
    exact (disjoint_left.mp hd hw (hm.elim (fun h => h₀ h) (fun h => h₁ h))).elim

/-- Develop and sew the annulus in the cyclic cylinder, keeping both
original trace labels and its ambient frontier. -/
theorem exists_marked_cylinder_annulus {z : ℝ × UnitAddCircle} (Q : Path z z)
    (hq : InjOn Q {t : unitInterval | (t : ℝ) < 1})
    (he : ¬ Q.Homotopic (Path.refl z))
    (hd : Disjoint (range Q) ({0} ×ˢ (univ : Set UnitAddCircle))) :
    ∃ (K : Set (ℝ × UnitAddCircle)) (C : unitInterval × UnitAddCircle ≃ₜ K),
      IsCompact K ∧ level C 0 = range Q ∧
      level C 1 = {0} ×ˢ (univ : Set UnitAddCircle) ∧
      frontier K = range Q ∪ ({0} ×ˢ (univ : Set UnitAddCircle)) := by
  letI periodPositive : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  obtain ⟨E, A, hA, hAz, hfr, ⟨F⟩⟩ := G4AmbientBridgePlanarAnnulus.exists_planar_annulus Q hq he hd
  let f : (ℝ × UnitAddCircle) → ℂ := Subtype.val ∘ E
  have ho : IsOpen (({0} : Set ℂ)ᶜ) := isClosed_singleton.isOpen_compl
  have hfo : IsOpenEmbedding f := ho.isOpenEmbedding_subtypeVal.comp E.isOpenEmbedding
  let K := f ⁻¹' A
  have hAS : A ⊆ range f := fun w hw =>
    ⟨E.symm ⟨w, hAz hw⟩, congrArg Subtype.val (E.apply_symm_apply ⟨w, hAz hw⟩)⟩
  let D : K ≃ₜ A := hfo.isEmbedding.homeomorphOfSubsetRange hAS
  have hD (p : K) : (D p).val = f p.val := IsEmbedding.homeomorphOfSubsetRange_apply_coe hfo.isEmbedding hAS p
  let S := range Q
  let T : Set (ℝ × UnitAddCircle) := {0} ×ˢ univ
  have hSF : IsClosed (f '' S) := ((isCompact_range Q.continuous).image hfo.continuous).isClosed
  have hTF : IsClosed (f '' T) := ((isCompact_singleton.prod
    (isCompact_univ : IsCompact (univ : Set UnitAddCircle))).image hfo.continuous).isClosed
  obtain ⟨M, hM₀, hM₁⟩ := level_mark F hSF hTF
    ((Set.disjoint_image_iff hfo.injective).mpr hd)
    ((show S.Nonempty from ⟨Q 0, mem_range_self 0⟩).image f)
    ((show T.Nonempty from ⟨(0, 0), rfl, mem_univ _⟩).image f)
    ((planar_frontier hA.isClosed F).symm.trans hfr)
  let C := M.trans D.symm
  have hlevel (t : unitInterval) (U : Set (ℝ × UnitAddCircle)) (h : level M t = f '' U) :
      level C t = U := by
    ext p
    have hmem : f p ∈ level M t ↔ p ∈ level C t := by
      constructor
      · rintro ⟨θ, hθ⟩
        refine ⟨θ, hfo.injective ?_⟩
        change f (D.symm (M (t, θ))).val = f p
        exact (hD (D.symm (M (t, θ)))).symm.trans
          ((congrArg Subtype.val (D.apply_symm_apply (M (t, θ)))).trans hθ)
      · rintro ⟨θ, rfl⟩
        refine ⟨θ, ?_⟩
        change (M (t, θ)).val = f (D.symm (M (t, θ))).val
        exact (congrArg Subtype.val (D.apply_symm_apply (M (t, θ)))).symm.trans
          (hD (D.symm (M (t, θ))))
    rw [← hmem, h]
    exact ⟨fun ⟨w, hw, he⟩ => hfo.injective he ▸ hw, fun h => mem_image_of_mem f h⟩
  have hK : IsCompact K := by
    have hr : range (Subtype.val ∘ C) = K := by rw [C.surjective.range_comp, Subtype.range_val]
    rw [← hr]
    exact isCompact_range (continuous_subtypeVal.comp C.continuous)
  refine ⟨K, C, hK, hlevel 0 S hM₀, hlevel 1 T hM₁, ?_⟩
  change frontier (f ⁻¹' A) = S ∪ T
  rw [← hfo.isOpenMap.preimage_frontier_eq_frontier_preimage hfo.continuous A, hfr]
  change f ⁻¹' (f '' S ∪ f '' T) = S ∪ T
  rw [preimage_union, Set.preimage_image_eq S hfo.injective, Set.preimage_image_eq T hfo.injective]

end Bolza.G4AmbientBridgeCylinderAnnulus
