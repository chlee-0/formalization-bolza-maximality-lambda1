/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsCircleArcLift
public import Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsMarkedTransport
import Mathlib.Analysis.Normed.Module.Normalize
import Mathlib.Data.Set.Image
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsRoundRim

open Set Metric Function
open ThinPartFermi (Plane)
open CutMeshEqualityPantsBoundaryArcs CutMeshEqualityPantsCircleArcLift
open CutMeshEqualityPantsMarkedTransport

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [NormedAddCommGroup F] [NormedSpace ℝ F]

private theorem ne_zero_image (L : E ≃L[ℝ] F) (x : sphere (0 : E) 1) :
    L x.val ≠ 0 := by
  intro h
  exact ne_of_mem_sphere x.property one_ne_zero (L.injective (h.trans L.map_zero.symm))

private def unitImage (L : E ≃L[ℝ] F) (x : sphere (0 : E) 1) :
    sphere (0 : F) 1 :=
  ⟨NormedSpace.normalize (L x.val),
    mem_sphere_zero_iff_norm.mpr (NormedSpace.norm_normalize (ne_zero_image L x))⟩

private theorem unitImage_continuous (L : E ≃L[ℝ] F) : Continuous (unitImage L) := by
  have h : Continuous (fun x : sphere (0 : E) 1 => L x.val) :=
    L.continuous.comp continuous_subtypeVal
  exact ((h.norm.inv₀ (fun x => norm_ne_zero_iff.mpr (ne_zero_image L x))).smul h).subtype_mk _

private theorem unitImage_inverse (L : E ≃L[ℝ] F) (x : sphere (0 : E) 1) :
    unitImage L.symm (unitImage L x) = x := by
  apply Subtype.ext
  change NormedSpace.normalize (L.symm (‖L x.val‖⁻¹ • L x.val)) = x.val
  rw [map_smul, L.symm_apply_apply,
    NormedSpace.normalize_smul_of_pos (inv_pos.mpr (norm_pos_iff.mpr (ne_zero_image L x))),
    NormedSpace.normalize_eq_self_of_norm_eq_one (mem_sphere_zero_iff_norm.mp x.property)]

private def unitSphereHomeomorph (L : E ≃L[ℝ] F) : sphere (0 : E) 1 ≃ₜ sphere (0 : F) 1 where
  toFun := unitImage L
  invFun := unitImage L.symm
  left_inv := unitImage_inverse L
  right_inv := fun x => by simpa only [ContinuousLinearEquiv.symm_symm] using unitImage_inverse L.symm x
  continuous_toFun := unitImage_continuous L
  continuous_invFun := unitImage_continuous L.symm

/-- The boundary of the fixed planar disk has the ordinary angular circle
coordinate. The radial normalization accounts for the product norm. -/
@[no_expose] def rimCircle : Rim ≃ₜ UnitAddCircle :=
  (unitSphereHomeomorph Complex.equivRealProdCLM).symm.trans (AddCircle.homeomorphCircle one_ne_zero).symm

variable {x y : Rim}

theorem exists_complementary_rim_arc (a : Path x y) (ha : Injective a) :
    ∃ r : Path x y, Injective r ∧ range a ∪ range r = univ ∧ range a ∩ range r = {x, y} := by
  let b := a.map rimCircle.continuous
  obtain ⟨s, hi, hcover, hmeet⟩ := exists_other_arc b (rimCircle.injective.comp ha)
  let r : Path x y := {
    toFun := fun t => rimCircle.symm (s t)
    continuous_toFun := rimCircle.symm.continuous.comp s.continuous
    source' := by rw [s.source, rimCircle.symm_apply_apply]
    target' := by rw [s.target, rimCircle.symm_apply_apply] }
  have hA : rimCircle '' range a = range b := by
    rw [← range_comp]
    rfl
  have hR : rimCircle '' range r = range s := by
    rw [← range_comp]
    have he : (rimCircle ∘ r) = (s : unitInterval → UnitAddCircle) :=
      funext (fun t => rimCircle.apply_symm_apply (s t))
    rw [he]
  refine ⟨r, rimCircle.symm.injective.comp hi, ?_, ?_⟩
  · apply rimCircle.injective.image_injective
    rw [image_union, hA, hR, hcover, image_univ, rimCircle.surjective.range_eq]
  · apply rimCircle.injective.image_injective
    rw [image_inter rimCircle.injective, hA, hR, hmeet, Set.image_pair]

end Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsRoundRim
