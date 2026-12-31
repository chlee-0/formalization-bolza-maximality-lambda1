/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Mathlib.Analysis.Normed.Module.Normalize
import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.Topology.Homeomorph.Lemmas

@[expose] public section
noncomputable section

namespace Bolza.HyperbolicPants.DiskExtension
open Set Metric NormedSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private abbrev UnitSphere (E : Type*) [NormedAddCommGroup E] := sphere (0 : E) 1

private def direction (x : E) (hx : x ≠ 0) : UnitSphere E :=
  ⟨normalize x, mem_sphere_zero_iff_norm.mpr (norm_normalize hx)⟩

open scoped Classical in
private def radial (e : UnitSphere E ≃ₜ UnitSphere E) (x : E) : E :=
  if hx : x = 0 then 0 else ‖x‖ • (e (direction x hx)).val

private theorem radial_zero (e : UnitSphere E ≃ₜ UnitSphere E) : radial e (0 : E) = 0 := by
  simp [radial]

private theorem radial_of_ne (e : UnitSphere E ≃ₜ UnitSphere E) {x : E} (hx : x ≠ 0) :
    radial e x = ‖x‖ • (e (direction x hx)).val := by
  rw [radial, dif_neg hx]

private theorem radial_norm (e : UnitSphere E ≃ₜ UnitSphere E) (x : E) :
    ‖radial e x‖ = ‖x‖ := by
  by_cases hx : x = 0
  · subst x
    rw [radial_zero]
  · rw [radial_of_ne e hx, norm_smul_of_nonneg (norm_nonneg x),
      mem_sphere_zero_iff_norm.mp (e (direction x hx)).property, mul_one]

private theorem radial_continuous (e : UnitSphere E ≃ₜ UnitSphere E) :
    Continuous (radial e) := by
  let s : Set E := {0}ᶜ
  have hs : IsOpen s := isOpen_compl_singleton
  have hon : ContinuousOn (radial e) s := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hv : Continuous (fun x : s => x.val) := continuous_subtypeVal
    have hd : Continuous (fun x : s => direction x.val x.property) :=
      ((hv.norm.inv₀ (fun x => norm_ne_zero_iff.mpr x.property)).smul hv).subtype_mk _
    have hc : Continuous (fun x : s => ‖x.val‖ • (e (direction x.val x.property)).val) :=
      hv.norm.smul (continuous_subtypeVal.comp (e.continuous.comp hd))
    convert hc using 1
    funext x
    exact radial_of_ne e (show x.val ≠ 0 from x.property)
  apply continuous_iff_continuousAt.mpr
  intro x
  by_cases hx : x = 0
  · subst x
    apply Metric.continuousAt_iff.mpr
    intro ε hε
    refine ⟨ε, hε, fun {x} h => ?_⟩
    simpa only [radial_zero, dist_zero_right, radial_norm] using h
  · exact hon.continuousAt (hs.mem_nhds hx)

private theorem radial_inverse (e : UnitSphere E ≃ₜ UnitSphere E) (x : E) :
    radial e.symm (radial e x) = x := by
  by_cases hx : x = 0
  · subst x
    rw [radial_zero, radial_zero]
  have hz : radial e x ≠ 0 := by
    apply norm_ne_zero_iff.mp
    rw [radial_norm]
    exact norm_ne_zero_iff.mpr hx
  have hd : direction (radial e x) hz = e (direction x hx) := by
    apply Subtype.ext
    change normalize (radial e x) = _
    rw [radial_of_ne e hx, normalize_smul_of_pos (norm_pos_iff.mpr hx)]
    exact normalize_eq_self_of_norm_eq_one
      (mem_sphere_zero_iff_norm.mp (e (direction x hx)).property)
  rw [radial_of_ne e.symm hz, radial_norm, hd, e.symm_apply_apply]
  exact norm_smul_normalize x

private def radialHomeomorph (e : sphere (0 : E) 1 ≃ₜ sphere (0 : E) 1) : E ≃ₜ E where
  toFun := radial e
  invFun := radial e.symm
  left_inv := radial_inverse e
  right_inv := fun x => by simpa only [Homeomorph.symm_symm] using radial_inverse e.symm x
  continuous_toFun := radial_continuous e
  continuous_invFun := radial_continuous e.symm

/-- Extend a boundary homeomorphism radially across the closed unit ball. -/
@[no_expose] def extend (e : sphere (0 : E) 1 ≃ₜ sphere (0 : E) 1) :
    closedBall (0 : E) 1 ≃ₜ closedBall (0 : E) 1 :=
  (radialHomeomorph e).subtype (fun x => by
    change x ∈ closedBall (0 : E) 1 ↔ radial e x ∈ closedBall (0 : E) 1
    simp only [mem_closedBall_zero_iff, radial_norm])

theorem extend_boundary (e : sphere (0 : E) 1 ≃ₜ sphere (0 : E) 1)
    (p : sphere (0 : E) 1) :
    (extend e ⟨p.val, mem_closedBall_zero_iff.mpr
      (mem_sphere_zero_iff_norm.mp p.property).le⟩).val = (e p).val := by
  have hp := mem_sphere_zero_iff_norm.mp p.property
  have hp' : p.val ≠ 0 := ne_of_mem_sphere p.property one_ne_zero
  have hd : direction p.val hp' = p :=
    Subtype.ext (normalize_eq_self_of_norm_eq_one hp)
  change radial e p.val = _
  rw [radial_of_ne e hp', hp, one_smul, hd]

end Bolza.HyperbolicPants.DiskExtension
