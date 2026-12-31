/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.MetricPants.LorentzCuffLine
import Bolza.ThetaFamily.ReflectionNormal
import Bolza.PaperSkeleton.MetricPants.FermiNormalLine
import Bolza.PaperSkeleton.MetricPants.ActualSideGluingMotion
import Bolza.CoarseCompactReduction.Deform.FermiPhaseFlip
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

noncomputable section
set_option autoImplicit false

namespace Bolza.CoarseCompactReduction.Deform.AxisReflection

open Set PaperSkeleton.Model PaperSkeleton.ClosedGeodesics PaperSkeleton.ClosedGeodesicsAxis
open PaperSkeleton.Straightening.Carriers
open PaperSkeleton.MetricPants.FermiStrips (chart)
open PaperSkeleton.MetricPants.FermiNormalLine (fermi_mem_perpendicular_iff)
open PaperSkeleton.MetricPants.ActualSideGluingMotion (fixing_two_on_line)
open CoarseCompactReduction.Deform.FermiPhaseFlip (flipPhase flipPhase_apply)
open ThinPartUniformizingAction (nativeSL2)
open HyperbolicPolygons.Coordinates HyperbolicPolygons.Lines
open ThetaFamily.Reflection ThetaFamily.ReflectionNormal
open scoped UpperHalfPlane

variable {X : Surface} {g : X.group}

theorem axis_image_vertical (a : AxisData X g) :
    carrier g = nativeSL2 a.matrix '' {w : ℍ | w.re = 0} := by
  rw [← axisCarrier_eq_carrier a]
  ext z
  rw [mem_axisCarrier_iff a]
  constructor
  · intro hz
    exact ⟨(nativeSL2 a.matrix).symm z, hz, (nativeSL2 a.matrix).apply_symm_apply z⟩
  · rintro ⟨w, hw, rfl⟩
    rwa [IsometryEquiv.symm_apply_apply]

/-- In Fermi coordinates, reflection in a perpendicular line reverses phase
about the line's foot on the axis. -/
theorem flipPhase_eq_reflect (a : AxisData X g) (K L : GeodesicLine)
    (hK : K.carrier = PaperSkeleton.Straightening.Carriers.carrier g) (t : ℝ)
    (hKL : K.Perpendicular L) (hfoot : chart a (0, t) ∈ L.carrier) :
    flipPhase a (2 * t) = reflect L := by
  have hmem (d : ℝ) : chart a (d, t) ∈ L.carrier :=
    (fermi_mem_perpendicular_iff _ a.positive K L (hK.trans (axis_image_vertical a))
      ((form_comm _ _).trans hKL) t hfoot d t).mpr rfl
  have hfix (d : ℝ) : flipPhase a (2 * t) (chart a (d, t)) = chart a (d, t) := by
    rw [flipPhase_apply, show 2 * t - t = t by ring]
  have hne : chart a (0, t) ≠ chart a (1, t) := fun he =>
    zero_ne_one (congrArg Prod.fst ((chart a).injective he))
  rcases fixing_two_on_line L (flipPhase a (2 * t)) (hmem 0) (hmem 1) hne (hfix 0) (hfix 1)
    with hid | href
  · have he := flipPhase_apply a (2 * t) 0 (t + 1)
    rw [hid] at he
    change chart a (0, t + 1) = chart a (0, 2 * t - (t + 1)) at he
    have hphase := congrArg Prod.snd ((chart a).injective he)
    exfalso
    linarith
  · exact href

theorem reflection_square (L : GeodesicLine) : reflect L * reflect L = 1 :=
  IsometryEquiv.ext (reflect_involutive L)

private theorem reflect_reverse (L M : GeodesicLine)
    (h : (g : ℍ ≃ᵢ ℍ) = reflect M * reflect L) (z : ℍ) :
    reflect L ((g : ℍ ≃ᵢ ℍ) z) = (g : ℍ ≃ᵢ ℍ).symm (reflect L z) := by
  have hrev : reflect L * (g : ℍ ≃ᵢ ℍ) = (g : ℍ ≃ᵢ ℍ)⁻¹ * reflect L := by
    have hinv (K : GeodesicLine) : (reflect K)⁻¹ = reflect K :=
      inv_eq_of_mul_eq_one_right (reflection_square K)
    simp only [h, mul_inv_rev, hinv, mul_assoc]
  exact congrArg (fun e : ℍ ≃ᵢ ℍ => e z) hrev

private theorem reflect_preserves_axis (L M : GeodesicLine)
    (h : (g : ℍ ≃ᵢ ℍ) = reflect M * reflect L) {z : ℍ} (hz : z ∈ carrier g) :
    reflect L z ∈ carrier g := by
  let e : ℍ ≃ᵢ ℍ := g
  have he := reflect_reverse L M h (e.symm z)
  change reflect L (e (e.symm z)) = e.symm (reflect L (e.symm z)) at he
  rw [e.apply_symm_apply] at he
  have he' : e (reflect L z) = reflect L (e.symm z) := by
    rw [he, e.apply_symm_apply]
  change dist (reflect L z) (e (reflect L z)) = translationLength X g
  rw [he', (reflect L).dist_eq, ← e.dist_eq z (e.symm z), e.apply_symm_apply, dist_comm]
  exact hz

/-- The first reflection reverses the marked clock of the actual deck axis. -/
theorem reflect_axis_phase (a : AxisData X g) (L M : GeodesicLine)
    (h : (g : ℍ ≃ᵢ ℍ) = reflect M * reflect L) :
    ∃ s : ℝ, ∀ t : ℝ, reflect L (axisLift a t) = axisLift a (s - t) := by
  have hmem : reflect L (axisLift a 0) ∈ axisCarrier a := by
    rw [axisCarrier_eq_carrier a]
    apply reflect_preserves_axis L M h
    rw [← axisCarrier_eq_carrier a]
    exact mem_range_self 0
  obtain ⟨s, hs⟩ := hmem
  have hstart : axisLift a 1 = (g : ℍ ≃ᵢ ℍ) (axisLift a 0) := by
    simpa only [zero_add] using axisLift_add_one a 0
  have hstep : (g : ℍ ≃ᵢ ℍ) (axisLift a (s - 1)) = axisLift a s := by
    rw [← axisLift_add_one, sub_add_cancel]
  have h₁ : reflect L (axisLift a 1) = axisLift a (s - 1) := by
    rw [hstart, reflect_reverse L M h, ← hs, ← hstep, IsometryEquiv.symm_apply_apply]
  refine ⟨s, fun t => eq_of_two_axis_distances a (by linarith : s ≠ s - 1) _ ?_ ?_⟩
  · calc
      _ = dist (axisLift a t) (axisLift a 0) := by rw [hs, (reflect L).dist_eq]
      _ = _ := by
        rw [axisLift_dist, axisLift_dist, show s - t - s = -(t - 0) by ring, abs_neg]
  · calc
      _ = dist (axisLift a t) (axisLift a 1) := by rw [← h₁, (reflect L).dist_eq]
      _ = _ := by
        rw [axisLift_dist, axisLift_dist, show s - t - (s - 1) = -(t - 1) by ring, abs_neg]

theorem perpendicular_of_reflection (P L : GeodesicLine) {z : ℍ}
    (hz : z ∈ P.carrier) (hw : reflect L z ∈ P.carrier) (hne : reflect L z ≠ z) :
    P.Perpendicular L := by
  change form (coord z) P.outward = 0 at hz
  change form (coord (reflect L z)) P.outward = 0 at hw
  rw [coord_reflect, form_sub_left, form_smul_left, hz, zero_sub, neg_eq_zero] at hw
  have hscore : form (coord z) L.outward ≠ 0 := fun he => hne (reflect_fixed L he)
  exact (form_comm _ _).trans
    ((mul_eq_zero.mp hw).resolve_left (mul_ne_zero two_ne_zero hscore))

theorem mem_of_reflect_fixed (L : GeodesicLine) {z : ℍ} (h : reflect L z = z) :
    z ∈ L.carrier := by
  change form (coord z) L.outward = 0
  have he := reflect_form L z
  rw [h] at he
  linarith

end Bolza.CoarseCompactReduction.Deform.AxisReflection
