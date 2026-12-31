/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.Antipodal

@[expose] public section
noncomputable section
namespace Bolza.VectorTrial
open Complex Topology
open scoped ContDiff Topology Manifold
open GluedCurve CurveAtlas SphereMarking

/-- Literal coordinate-weighted trials in source order [Z,X,Y]. The envelope
is specified; no eigenfunction equation or physical eigenbasis is assumed. -/
def trial {J : Type*} (s : Finset J) (coef : J → ℝ)
    (a b : J → ℕ) (c : J → Fin 2) (p : Space) : Octahedral.Triple :=
  fun n => SphereGeneratorAction.coordinates p n * GlobalTrial.trial s coef a b c p

theorem coordinate_continuous (n : Fin 3) : Continuous (fun p => SphereGeneratorAction.coordinates p n) := by
  fin_cases n <;> exact (PiLp.continuous_apply (p := 2) (β := fun _ : Fin 3 => ℝ) _).comp
    (continuous_subtypeVal.comp surface_continuous)

theorem continuous_trial {J : Type*} (s : Finset J) (coef : J → ℝ)
    (a b : J → ℕ) (c : J → Fin 2) (n : Fin 3) : Continuous (fun p => trial s coef a b c p n) :=
  (coordinate_continuous n).mul (GlobalTrial.continuous_trial s coef a b c)

/-- Actual generator action, with the checked source matrix order. -/
theorem generator_action {J : Type*} (s : Finset J) (coef : J → ℝ)
    (a b : J → ℕ) (c : J → Fin 2) (g : GeneratorTransport.Generator) (p : Space) :
    trial s coef a b c (g.homeomorph p) =
      Matrix.mulVec (SphereGeneratorAction.matrix g) (trial s coef a b c p) := by
  unfold trial
  rw [SphereGeneratorAction.coordinate_matrix, SphereGeneratorAction.actual_trial_invariant]
  ext n
  simp only [Matrix.mulVec, dotProduct, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j hj
  ring

/-- Reflection fixes Z,X and negates Y in this order. -/
theorem reflection_action {J : Type*} (s : Finset J) (coef : J → ℝ)
    (a b : J → ℕ) (c : J → Fin 2) (p : Space) :
    trial s coef a b c (GlobalReflection.reflection p) =
      ![trial s coef a b c p 0, trial s coef a b c p 1, -trial s coef a b c p 2] := by
  unfold trial SphereGeneratorAction.coordinates
  rw [GlobalReflection.actual_trial_invariant, GlobalReflection.sphere_surface]
  ext n
  fin_cases n <;> simp [GlobalReflection.sphereAmbient]

/-- Every member of the actual coordinate-weighted family is antipodally odd. -/
theorem antipodal_action {J : Type*} (s : Finset J) (coef : J → ℝ)
    (a b : J → ℕ) (c : J → Fin 2) (p : Space) :
    trial s coef a b c (Antipodal.antipodal p) = -trial s coef a b c p := by
  unfold trial SphereGeneratorAction.coordinates
  rw [Antipodal.trial_invariant, Antipodal.sphere_action]
  ext n
  fin_cases n <;> simp

/-- Both copies use regular sphere expressions; no division by y occurs. -/
def localCoordinates (i : Bool) (x : ℂ) : Octahedral.Triple :=
  if i then ![-BranchTrial.sphereZ x, BranchTrial.sphereX x, -BranchTrial.sphereY x]
  else ![BranchTrial.sphereZ x, BranchTrial.sphereX x, BranchTrial.sphereY x]

theorem coordinates_restriction (i : Bool) (p : Affine) :
    SphereGeneratorAction.coordinates (inclusion i p) = localCoordinates i p.val.1 := by
  cases i
  · rw [SphereGeneratorAction.coordinates, surface_first]; rfl
  · have h := SphereGeneratorAction.reciprocal_surface (inclusion true p)
    rw [GlobalReciprocal.restriction_second, surface_first] at h
    ext n
    fin_cases n
    · have he := congrArg (fun v : Ambient => v 2) h
      change _ = -(surface (inclusion true p)).val 2 at he
      change (surface (inclusion true p)).val 2 = -BranchTrial.sphereZ p.val.1
      change BranchTrial.sphereZ p.val.1 = _ at he
      linarith
    · have he := congrArg (fun v : Ambient => v 0) h
      exact he.symm
    · have he := congrArg (fun v : Ambient => v 1) h
      change _ = -(surface (inclusion true p)).val 1 at he
      change (surface (inclusion true p)).val 1 = -BranchTrial.sphereY p.val.1
      change BranchTrial.sphereY p.val.1 = _ at he
      linarith

theorem local_analytic (i : Bool) (n : Fin 3) : ContDiff ℝ ω (fun x => localCoordinates i x n) := by
  cases i <;> fin_cases n <;> dsimp [localCoordinates]
  · exact BranchTrial.smooth_coordinates.2.2
  · exact BranchTrial.smooth_coordinates.1
  · exact BranchTrial.smooth_coordinates.2.1
  · exact BranchTrial.smooth_coordinates.2.2.neg
  · exact BranchTrial.smooth_coordinates.1
  · exact BranchTrial.smooth_coordinates.2.1.neg

theorem coordinates_in_charts (i : Bool) (k : Kind) (n : Fin 3) (z : ℂ) (hz : z ∈ parameters k) :
    ContDiffAt ℝ ω (fun w => SphereGeneratorAction.coordinates ((chart i k).symm w) n) z := by
  have hp := (analytic_parameter k z hz).restrict_scalars ℝ
  have h := (local_analytic i n).contDiffAt.comp z (contDiffAt_fst.comp z hp)
  apply h.congr_of_eventuallyEq
  filter_upwards [(parameters k).isOpen.mem_nhds hz] with w hw
  rw [chart_inverse i k w hw, coordinates_restriction]
  rfl

/-- Global real analytic marked coordinates on the actual compact curve. -/
theorem coordinates_analytic (n : Fin 3) :
    ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ω (fun p => SphereGeneratorAction.coordinates p n) := by
  apply contMDiff_iff.mpr
  refine ⟨coordinate_continuous n, ?_⟩
  intro x y
  have he : chartAt ℂ x ∈ atlasSet := chart_mem_atlas ℂ x
  obtain ⟨i, k, he⟩ := he
  have hg : ContDiffOn ℝ ω (fun w => SphereGeneratorAction.coordinates ((chart i k).symm w) n)
      (chart i k).target := by
    intro z hz
    rw [chart_target] at hz
    exact (coordinates_in_charts i k n z hz).contDiffWithinAt
  have hrefl : (OpenPartialHomeomorph.refl ℝ : ℝ → ℝ) = id := rfl
  simpa only [extChartAt_coe, extChartAt_coe_symm, extChartAt_source, extChartAt_target,
    chartAt_self_eq, OpenPartialHomeomorph.refl_source, hrefl,
    modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, Function.comp_id,
    Function.id_comp, Set.preimage_id_eq, Set.range_id, Set.inter_univ,
    Set.preimage_univ, he, id_eq, Function.comp_def] using hg

/-- The intended coordinate weighting preserves actual global manifold regularity. -/
theorem analytic_trial {J : Type*} (s : Finset J) (coef : J → ℝ)
    (a b : J → ℕ) (c : J → Fin 2) (n : Fin 3) :
    ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ω (fun p => trial s coef a b c p n) := by
  apply contMDiff_iff.mpr
  refine ⟨continuous_trial s coef a b c n, ?_⟩
  intro x y
  have he : chartAt ℂ x ∈ atlasSet := chart_mem_atlas ℂ x
  obtain ⟨i, k, he⟩ := he
  have hg : ContDiffOn ℝ ω (fun w => trial s coef a b c ((chart i k).symm w) n)
      (chart i k).target := by
    intro z hz
    rw [chart_target] at hz
    exact ((coordinates_in_charts i k n z hz).mul
      (AtlasTrial.global_in_charts s coef a b c i k z hz)).contDiffWithinAt
  have hrefl : (OpenPartialHomeomorph.refl ℝ : ℝ → ℝ) = id := rfl
  simpa only [extChartAt_coe, extChartAt_coe_symm, extChartAt_source, extChartAt_target,
    chartAt_self_eq, OpenPartialHomeomorph.refl_source, hrefl,
    modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, Function.comp_id,
    Function.id_comp, Set.preimage_id_eq, Set.range_id, Set.inter_univ,
    Set.preimage_univ, he, id_eq, Function.comp_def] using hg

/-- Constant envelope one gives a genuine nonzero vector at actual infinity. -/
theorem infinity_model :
    trial (Finset.univ : Finset (Fin 1)) (fun _ => 1) (fun _ => 0)
      (fun _ => 0) (fun _ => (0 : Fin 2)) infinity = ![-1,0,0] := by
  ext n
  fin_cases n <;> norm_num [trial, SphereGeneratorAction.coordinates, surface_infinity, axis,
    GlobalTrial.at_infinity, BranchChart.affineTrial]

end Bolza.VectorTrial
