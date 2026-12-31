/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.BranchProjection
public import Bolza.R2CCyclicCoverIdentification.AffineModel
import Mathlib.Topology.Algebra.Polynomial

/-! The cyclic cover over the ordinary fibers of the curve map.
-/

@[expose] public section
noncomputable section

namespace Bolza.R2CCyclicCoverIdentification

open Set (range)
open Filter Topology GluedCurve
open Bolza.R2CCyclicCoverIdentification.Base

/-- The fourth power of the actual sphere-valued branch coordinate. -/
def betaC : Space → OnePoint ℂ :=
  OnePoint.map (fun x : ℂ => x ^ 4) ∘ BranchProjection.branch

theorem betaC_continuous : Continuous betaC := by
  have hp : IsProperMap ((Polynomial.X : Polynomial ℂ) ^ 4).eval := by
    apply Polynomial.isProperMap_eval
    rw [Polynomial.degree_X_pow]
    exact WithBot.coe_lt_coe.mpr (Nat.zero_lt_succ 3)
  refine (OnePoint.continuous_map (continuous_pow 4) ?_).comp
    BranchProjection.branch_continuous
  rw [coclosedCompact_eq_cocompact]
  have heval : ((Polynomial.X : Polynomial ℂ) ^ 4).eval = (fun x : ℂ => x ^ 4) :=
    funext (fun x => Polynomial.eval_X_pow (x := x) 4)
  simpa only [heval] using (isProperMap_iff_tendsto_cocompact.mp hp).2

theorem betaC_first (a : Affine) :
    betaC (inclusion false a) = (↑(a.val.1 ^ 4) : OnePoint ℂ) := by
  simp only [betaC, Function.comp_apply, BranchProjection.branch_first, OnePoint.map_some,
    BranchProjection.affineX]

theorem betaC_infinity : betaC infinity = OnePoint.infty := by
  simp only [betaC, Function.comp_apply, BranchProjection.branch_infinity, OnePoint.map_infty]

def baseInclusion (t : U) : OnePoint ℂ := ((t : ℂ) : OnePoint ℂ)

abbrev RestrictedCurve := ↥(betaC ⁻¹' range baseInclusion)
abbrev AffineRestriction := AffineModel.AffineRestriction

theorem first_mem_restricted (a : Affine) :
    a.val.1 ^ 4 ∈ puncturedPlane ↔ betaC (inclusion false a) ∈ range baseInclusion := by
  rw [betaC_first]
  constructor
  · intro ha
    exact ⟨⟨a.val.1 ^ 4, ha⟩, rfl⟩
  · rintro ⟨t, ht⟩
    have he : (t : ℂ) = a.val.1 ^ 4 := OnePoint.coe_eq_coe.mp ht
    exact he ▸ t.property

theorem restricted_subset_first :
    betaC ⁻¹' range baseInclusion ⊆ range (inclusion false) := by
  intro p hp
  rcases point_cases p with ha | rfl
  · exact ha
  · obtain ⟨t, ht⟩ := hp
    exact (OnePoint.coe_ne_infty (t : ℂ) (ht.trans betaC_infinity)).elim

/-- The restriction lies in the first affine chart of the existing gluing. -/
def restrictedChart : AffineRestriction ≃ₜ RestrictedCurve := by
  have h : {a : Affine | a.val.1 ^ 4 ∈ puncturedPlane} =
      inclusion false ⁻¹' (betaC ⁻¹' range baseInclusion) := Set.ext first_mem_restricted
  exact (Homeomorph.setCongr h).trans
    ((inclusion_openEmbedding false).isEmbedding.homeomorphOfSubsetRange restricted_subset_first)

theorem restrictedChart_val (a : AffineRestriction) :
    (restrictedChart a).val = inclusion false a.val := by
  unfold restrictedChart
  rw [Homeomorph.trans_apply, IsEmbedding.homeomorphOfSubsetRange_apply_coe] <;> rfl

theorem affine_square (a : Affine) : a.val.2 ^ 2 = a.val.1 * (a.val.1 ^ 4 - 1) :=
  AffineModel.affine_square a

theorem affine_eighth (a : Affine) :
    a.val.2 ^ 8 = a.val.1 ^ 4 * (a.val.1 ^ 4 - 1) ^ 4 :=
  AffineModel.affine_eighth a

abbrev inverseX (z : Z) : ℂ := AffineModel.inverseX z

theorem inverseX_pow (z : Z) : inverseX z ^ 4 = (z.val.1 : ℂ) :=
  AffineModel.inverseX_pow z

theorem inverse_curve (z : Z) : InfinityChart.curve (inverseX z, z.val.2) :=
  AffineModel.inverse_curve z

abbrev affineToCyclic : AffineRestriction ≃ₜ Z := AffineModel.affineToCyclic

/-- The actual punctured curve is the cyclic model via `(x, y) ↦ (x⁴, y)`. -/
def curveToCyclic : RestrictedCurve ≃ₜ Z := restrictedChart.symm.trans affineToCyclic

theorem curveToCyclic_affine (a : AffineRestriction) :
    (curveToCyclic (restrictedChart a)).val = (⟨a.val.val.1 ^ 4, a.property⟩, a.val.val.2) := by
  simp only [curveToCyclic, Homeomorph.trans_apply, Homeomorph.symm_apply_apply,
    affineToCyclic, AffineModel.affineToCyclic_val]

theorem curveToCyclic_symm_val (z : Z) :
    (curveToCyclic.symm z).val =
      inclusion false ⟨(z.val.2 ^ 2 / ((z.val.1 : ℂ) - 1), z.val.2), inverse_curve z⟩ := by
  rw [curveToCyclic, Homeomorph.symm_trans_apply, Homeomorph.symm_symm, restrictedChart_val] <;>
    exact congrArg (fun a : Affine => inclusion false a) (AffineModel.affineToCyclic_symm_val z)

def curveProjection (p : RestrictedCurve) : U := Exists.choose p.property

theorem curveProjection_spec (p : RestrictedCurve) :
    baseInclusion (curveProjection p) = betaC p.val := Exists.choose_spec p.property

theorem projection_comp_curveToCyclic : projection ∘ curveToCyclic = curveProjection := by
  funext p
  obtain ⟨a, rfl⟩ := restrictedChart.surjective p
  apply Subtype.ext
  apply OnePoint.coe_eq_coe.mp
  change baseInclusion (projection (curveToCyclic (restrictedChart a))) =
    baseInclusion (curveProjection (restrictedChart a))
  rw [curveProjection_spec, restrictedChart_val]
  change (↑(curveToCyclic (restrictedChart a)).val.1.val : OnePoint ℂ) =
    betaC (inclusion false a.val)
  rw [curveToCyclic_affine, betaC_first] <;> rfl

end Bolza.R2CCyclicCoverIdentification
