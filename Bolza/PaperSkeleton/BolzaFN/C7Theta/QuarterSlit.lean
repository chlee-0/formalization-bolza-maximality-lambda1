/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BolzaFN.C7Theta.AxisRealValues
public import Bolza.PaperSkeleton.BolzaFN.C7Theta.FourthRootArc
public import Bolza.PaperSkeleton.BolzaFN.C7Theta.CycleSlits
import Bolza.SpectralTrace.NativeDeckLift
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BolzaFN.C7Theta.QuarterSlit

open Set Topology Complex
open scoped UpperHalfPlane
open BranchProjection (branch branch_continuous)
open SpectralTrace.BolzaTriangleGeometryNormalizer (orientedGroup)
open SpectralTrace.BolzaTriangleGeometryQuotient (deckProjection octagonDeck)
open SpectralTrace.BolzaTriangleGeometryDeckAction (curveDeckAction)
open SpectralTrace.NativeDeckLiftCoordinates (quarter_branch)
open R2CCyclicCoverIdentification (betaC)
open R2EOctagonBelyiSide.SphereComplex (finiteChart finiteChart_coe)
open Octagon (project comparison project_move)
open AxisGeometry (axisLine)
open WPNativeBolzaEvaluation (systole systole_pos)

private theorem exists_quarter_move :
    ∃ k : orientedGroup, ∀ z : ℍ, project ((k : ℍ ≃ᵢ ℍ) z) = GlobalQuarter.homeomorph (project z) := by
  obtain ⟨_, q, _, hq, _⟩ := SpectralTrace.NativeDeckLift.exists_native_lifts comparison
  obtain ⟨k, hk⟩ := QuotientGroup.mk'_surjective octagonDeck q
  refine ⟨k, fun z => (project_move k z).trans ?_⟩
  have he : deckProjection k = q := hk
  exact congrArg (fun F : GluedCurve.Space ≃ₜ GluedCurve.Space => F (project z))
    ((congrArg (curveDeckAction comparison) he).trans hq)

private theorem quarter_pow_branch (k : orientedGroup)
    (hk : ∀ z : ℍ, project ((k : ℍ ≃ᵢ ℍ) z) = GlobalQuarter.homeomorph (project z))
    (z : ℍ) (w : ℂ) (hw : branch (project z) = (w : OnePoint ℂ)) (n : ℕ) :
    branch (project ((↑(k ^ n) : ℍ ≃ᵢ ℍ) z)) = ((I ^ n * w : ℂ) : OnePoint ℂ) := by
  induction n with
  | zero =>
    have h : ((↑(k ^ (0 : ℕ)) : ℍ ≃ᵢ ℍ) z) = z := by simp
    rw [h, pow_zero, one_mul, hw]
  | succ n ih =>
    have h : ((↑(k ^ (n + 1)) : ℍ ≃ᵢ ℍ) z) =
        (k : ℍ ≃ᵢ ℍ) ((↑(k ^ n) : ℍ ≃ᵢ ℍ) z) := by rw [pow_succ'] <;> rfl
    have hmove := (congrArg branch ((congrArg project h).trans (hk _))).trans
      (quarter_branch (project ((↑(k ^ n) : ℍ ≃ᵢ ℍ) z)))
    have hmap := congrArg (OnePoint.map (fun a : ℂ => I * a)) ih
    exact hmove.trans (hmap.trans (by rw [OnePoint.map_some, pow_succ', mul_assoc]))

private theorem rotate_fourth_root {w : ℂ} (hw : w ^ 4 = 1) :
    ∃ n : ℕ, I ^ n * w = -I := by
  have h : (w ^ 2) ^ 2 = (1 : ℂ) ^ 2 := by rw [← pow_mul, hw, one_pow]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with h | h
  · rcases sq_eq_sq_iff_eq_or_eq_neg.mp (h.trans (one_pow 2).symm) with hw | hw
    · refine ⟨3, ?_⟩
      rw [hw, mul_one, show (3 : ℕ) = 2 + 1 from rfl, pow_succ, I_sq, neg_one_mul]
    · exact ⟨1, by rw [hw, pow_one, mul_neg, mul_one]⟩
  · rcases sq_eq_sq_iff_eq_or_eq_neg.mp (h.trans I_sq.symm) with hw | hw
    · exact ⟨2, by rw [hw, I_sq, neg_one_mul]⟩
    · exact ⟨0, by rw [hw, pow_zero, one_mul]⟩

/-- Read the whole translated slit in the actual affine branch coordinate.
The native quarter-turn chooses the member of the orbit ending at `-I`. -/
theorem exists_slit_eq_imaginary_segment :
    ∃ g : orientedGroup, CycleSlits.slit g =
      (fun r : ℝ => SphereMarking.lineHomeomorph ((-(r : ℂ) * I : ℂ) : OnePoint ℂ)) '' Icc 0 1 := by
  obtain ⟨f, _, hf0, hf1, hf, hfi, hβ⟩ := AxisRealValues.beta_axis_interval
  have hp : 0 < systole / 2 := div_pos systole_pos (by norm_num)
  have h0 := left_mem_Icc.mpr hp.le
  have h1 := right_mem_Icc.mpr hp.le
  let w (t : ℝ) := finiteChart (branch (project (axisLine t)))
  have hbranch (t : ℝ) (ht : t ∈ Icc 0 (systole / 2)) :
      branch (project (axisLine t)) = (w t : OnePoint ℂ) := by
    have hfin : branch (project (axisLine t)) ≠ OnePoint.infty := by
      intro hi
      have he := hβ t ht
      change OnePoint.map (fun z : ℂ => z ^ 4) (branch (project (axisLine t))) = _ at he
      rw [hi, OnePoint.map_infty] at he
      exact OnePoint.infty_ne_coe _ he
    obtain ⟨z, hz⟩ := OnePoint.ne_infty_iff_exists.mp hfin
    exact hz.symm.trans (congrArg ((↑) : ℂ → OnePoint ℂ)
      (show z = w t by unfold w; rw [← hz, finiteChart_coe]))
  have hw4 (t : ℝ) (ht : t ∈ Icc 0 (systole / 2)) : w t ^ 4 = (f t : ℂ) := by
    have he := hβ t ht
    change OnePoint.map (fun z : ℂ => z ^ 4) (branch (project (axisLine t))) = _ at he
    rw [hbranch t ht, OnePoint.map_some] at he
    exact OnePoint.coe_injective he
  obtain ⟨n, hn⟩ := rotate_fourth_root (show (w (systole / 2)) ^ 4 = 1 by
    simpa only [hf1, Complex.ofReal_one] using hw4 (systole / 2) h1)
  obtain ⟨k, hk⟩ := exists_quarter_move
  let W (t : ℝ) := I ^ n * w t
  have hW (t : ℝ) (ht : t ∈ Icc 0 (systole / 2)) :
      branch (AxisSymmetry.axisPath (k ^ n) t) = (W t : OnePoint ℂ) :=
    quarter_pow_branch k hk (axisLine t) (w t) (hbranch t ht) n
  have hcont : ContinuousOn W (Icc 0 (systole / 2)) :=
    OnePoint.isOpenEmbedding_coe.isEmbedding.continuousOn_iff.mpr
      ((branch_continuous.comp (AxisSymmetry.axisPath_continuous (k ^ n))).continuousOn.congr
        (fun t ht => (hW t ht).symm))
  have hpow (t : ℝ) (ht : t ∈ Icc 0 (systole / 2)) : W t ^ 4 = (f t : ℂ) := by
    have hI : I ^ 4 = 1 := by rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, I_sq]; norm_num
    rw [show W t = I ^ n * w t from rfl, mul_pow, ← pow_mul, Nat.mul_comm n 4, pow_mul, hI,
      one_pow, one_mul, hw4 t ht]
  have hW0 : W 0 = 0 := by
    apply eq_zero_of_pow_eq_zero (n := 4)
    simpa only [hf0, Complex.ofReal_zero] using hpow 0 h0
  have hfpos (t : ℝ) (ht : t ∈ Ioc 0 (systole / 2)) : 0 < f t := by
    have ht' : t ∈ Icc 0 (systole / 2) := ⟨ht.1.le, ht.2⟩
    exact lt_of_le_of_ne (hf ht').1 (fun he => ht.1.ne' (hfi ht' h0 (he.symm.trans hf0.symm)))
  have hset := FourthRootArc.image_eq_segment hp hcont hW0 hn hf hfpos hpow
  let S : ℂ → SphereMarking.Sphere := fun z => SphereMarking.lineHomeomorph (z : OnePoint ℂ)
  refine ⟨k ^ n, ?_⟩
  calc
    CycleSlits.slit (k ^ n) = S '' (W '' Icc 0 (systole / 2)) := by
      rw [image_image]
      exact image_congr fun t ht => congrArg SphereMarking.lineHomeomorph (hW t ht)
    _ = _ := by rw [hset, image_image] <;> rfl

end Bolza.PaperSkeleton.BolzaFN.C7Theta.QuarterSlit
