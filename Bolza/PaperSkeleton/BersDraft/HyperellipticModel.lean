/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.Hyperelliptic
public import Bolza.PaperSkeleton.BersDraft.HyperellipticAtlas
public import Bolza.PaperSkeleton.BersDraft.HyperellipticFixedCount
public import Bolza.PaperSkeleton.BersDraft.HyperellipticHalfTurn
public import Bolza.ThetaFamily.Dumbbell.NativeArea
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.HyperellipticModel

open scoped ENNReal NNReal
open Set
open PaperSkeleton.Theta (Lengths Triple)
open ThetaFamily.AtlasMetric.ChainDistance ThetaFamily.AtlasMetric.ChainMetric
open ThetaFamily.Dumbbell.Cuffs ThetaFamily.Dumbbell.FullAtlas
open ThetaFamily.Dumbbell.Surface ThetaFamily.Dumbbell.PantsIntrinsic
open ThetaFamily.Dumbbell.NativeArea (dumbbellFamily)
open ThetaFamily.Symmetry.ChainTransfer (chainDist_eq)
open Hyperelliptic HyperellipticHexagon HyperellipticSewing HyperellipticAtlas
open HyperellipticFixedCount HyperellipticHalfTurn

variable {l : Lengths} {t : Triple} (S : ∀ b, HexagonReflection (hexagon l b))

private theorem conjugate_apply (x : (dumbbellSurface l t).carrier) :
    dumbbellHomeomorph l t (surfaceReflection S t x) =
      sewnReflection S t (dumbbellHomeomorph l t x) :=
  (dumbbellHomeomorph l t).apply_symm_apply _

private theorem surfaceReflection_involutive : Function.Involutive (surfaceReflection S t) := by
  intro x
  apply (dumbbellHomeomorph l t).injective
  rw [conjugate_apply, conjugate_apply, sewnReflection_involutive S t]

private theorem surfaceReflection_card : {x | surfaceReflection S t x = x}.ncard = 6 := by
  let H := dumbbellHomeomorph l t
  have hset : H '' {x | surfaceReflection S t x = x} = {q | sewnReflection S t q = q} := by
    ext q
    constructor
    · rintro ⟨p, hp, rfl⟩
      change surfaceReflection S t p = p at hp
      change sewnReflection S t (H p) = H p
      exact (conjugate_apply S p).symm.trans (congrArg H hp)
    · intro hq
      change sewnReflection S t q = q at hq
      obtain ⟨p, rfl⟩ := H.surjective q
      exact ⟨p, H.injective ((conjugate_apply S p).trans hq), rfl⟩
  calc
    {x | surfaceReflection S t x = x}.ncard = (H '' {x | surfaceReflection S t x = x}).ncard :=
      (ncard_image_of_injective _ H.injective).symm
    _ = 6 := by rw [hset, sewnReflection_fixed_card S]

private theorem surfaceReflection_halfTurn (p : (dumbbellSurface l t).carrier)
    (hp : surfaceReflection S t p = p) : ∃ r : ℝ≥0, 0 < r ∧ ∀ x,
      intrinsicEDist (dumbbellSurface l t) p x < (r : ℝ≥0∞) →
      intrinsicEDist (dumbbellSurface l t) x (surfaceReflection S t x) =
        2 * intrinsicEDist (dumbbellSurface l t) p x := by
  let A := dumbbellAtlas l t
  let H := dumbbellHomeomorph l t
  let F := sewnReflection S t
  have hpF : F (H p) = H p := (conjugate_apply S p).symm.trans (congrArg H hp)
  have hf : {x | F x = x}.Finite := finite_of_ncard_ne_zero (by
    change {x | sewnReflection S t x = x}.ncard ≠ 0
    rw [sewnReflection_fixed_card S]
    decide +kernel)
  obtain ⟨r, hr, hlocal⟩ := chain_halfTurn A
    (chainDist_eq F (locallyChartIsometric_sewnReflection S t)) (sewnReflection_involutive S t) hf hpF
  let δ : ℝ≥0 := ⟨r, hr.le⟩
  refine ⟨δ, hr, fun x hx => ?_⟩
  have hd (z w : (dumbbellSurface l t).carrier) :
      intrinsicEDist (dumbbellSurface l t) z w = ENNReal.ofReal (chainDist A (H z) (H w)) :=
    dumbbell_intrinsic_eq l t z w
  have hrco : (δ : ℝ≥0∞) = ENNReal.ofReal r := by
    change (δ : ℝ≥0∞) = ENNReal.ofReal (δ : ℝ)
    rw [ENNReal.ofReal_coe_nnreal]
  rw [hd p x, hrco] at hx
  have hlt := (ENNReal.ofReal_lt_ofReal_iff hr).mp hx
  rw [hd x (surfaceReflection S t x), hd p x, conjugate_apply]
  change ENNReal.ofReal (chainDist A (H x) (F (H x))) =
    2 * ENNReal.ofReal (chainDist A (H p) (H x))
  rw [hlocal (H x) hlt, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat]

/-- The explicit dumbbell model carries the isometric involution with
exactly six fixed points and the local intrinsic half-turn. -/
theorem dumbbell_hyperelliptic (l : Lengths) (t : Triple) :
    Nonempty (Hyperelliptic (dumbbellFamily l t)) := by
  let S (b : Bool) := Classical.choice (exists_hexagon_reflection l b)
  exact ⟨⟨(surfaceReflection S t).toEquiv, surfaceReflection_isometry S t,
    surfaceReflection_involutive S, surfaceReflection_card S, surfaceReflection_halfTurn S⟩⟩

end Bolza.PaperSkeleton.BersDraft.HyperellipticModel
