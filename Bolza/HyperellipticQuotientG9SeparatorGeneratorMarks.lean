/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.HyperellipticQuotientG9SeparatorProjectedBoundary
import Bolza.ThinPartFermiQuotient
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.HyperellipticQuotientG9SeparatorGeneratorMarks

open Set Topology Bolza.PaperSkeleton.Model
open Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsCircleInterval (circlePoint)
open HyperellipticQuotientG9SeparatorCrossingPair HyperellipticQuotientG9SeparatorMarkedOverlap
open HyperellipticQuotientG9SeparatorTorusArcs HyperellipticQuotientG9SeparatorTorusPieces
open HyperellipticQuotientG9SeparatorSewnTorus HyperellipticQuotientG9SeparatorSquareWord
open HyperellipticQuotientG9SeparatorProjectedBoundary
open Bolza.PeakMarkedChart.OverlapBands Bolza.PeakMarkedChart.OverlapHandles
open Bolza.PeakMarkedChart.HandleQuotient Bolza.PeakMarkedChart.HandleSeams

private theorem turn_injective :
    InjOn (fun t : unitInterval => circlePoint (5 / 4 - t.val)) {t | (t : ℝ) < 1} := by
  intro s hs t ht h
  change s.val < 1 at hs
  change t.val < 1 at ht
  change circlePoint (5 / 4 - s.val) = circlePoint (5 / 4 - t.val) at h
  obtain ⟨k, hk⟩ := (ThinPartFermiQuotient.circle_eq_iff _ _).mp h
  have hlow : (-1 : ℝ) < (k : ℝ) := by linarith [s.property.1]
  have hhigh : (k : ℝ) < 1 := by linarith [t.property.1]
  have hl : (-1 : ℤ) < k := by exact_mod_cast hlow
  have hh : k < (1 : ℤ) := by exact_mod_cast hhigh
  have hz : k = 0 := by omega
  apply Subtype.ext
  rw [hz, Int.cast_zero, add_zero] at hk
  linarith

/-- The two coordinate periods remain embedded after transport to the
surface through the sewn chart. -/
theorem projected_generators_embedded {X : Surface} {A : Set X.carrier}
    (E : A ≃ₜ squareTorus) :
    InjOn (projectPath E horizontal) {t | (t : ℝ) < 1} ∧
      InjOn (projectPath E vertical) {t | (t : ℝ) < 1} := by
  have hi : Function.Injective (projectModel E) :=
    fun _ _ h => E.symm.injective (Subtype.ext h)
  constructor
  · intro s hs t ht h
    have he : horizontal s = horizontal t := hi h
    have hc : (horizontal s).val.1 = (horizontal t).val.1 :=
      congrArg (fun p : squareTorus => p.val.1) he
    rw [(generator_coordinates s).1, (generator_coordinates t).1] at hc
    exact turn_injective hs ht hc
  · intro s hs t ht h
    have he : vertical s = vertical t := hi h
    have hc : (vertical s).val.2 = (vertical t).val.2 :=
      congrArg (fun p : squareTorus => p.val.2) he
    rw [(generator_coordinates s).2, (generator_coordinates t).2] at hc
    exact turn_injective hs ht hc

private def mid : unitInterval := ⟨1 / 2, by constructor <;> norm_num⟩

private theorem mid_radial (r : ℝ) (hr : 0 < r) : (radial r hr mid).val = 0 := by
  change -r + (2 * r) * (1 / 2) = 0
  ring

private theorem model_mid :
    modelPoint (Sum.inl (mid, mid)) = squareBase 1 := by
  apply Subtype.ext
  have hh := (generator_coordinates 0).1
  have hv := (generator_coordinates 0).2
  rw [horizontal.source] at hh
  rw [vertical.source] at hv
  have hfst : (squareBase 1).val.1 = circlePoint (1 / 4) := congrArg Prod.fst hv
  have hsnd : (squareBase 1).val.2 = circlePoint (1 / 4) := congrArg Prod.snd hh
  have hn : near mid = circlePoint (1 / 4) := by
    apply congrArg circlePoint
    change (1 / 2 : ℝ) / 2 = 1 / 4
    norm_num
  change (near mid, near mid) = (squareBase 1).val
  exact Prod.ext (hn.trans hfst.symm) (hn.trans hsnd.symm)

/-- The marked sewing can place the basepoint of the model generators
exactly at the intersection of the actual curves. -/
theorem exists_based_sewn_chart {X : GenusTwo} {P : CrossingPair X} {U : Set X.val.carrier}
    (M : MarkedOverlap P U) :
    ∃ E : region M ≃ₜ squareTorus, projectModel E (squareBase 1) = P.center ∧
      ∀ p : Square, projectModel E (modelPoint (Sum.inl p)) = patch M p := by
  obtain ⟨⟨H⟩, ⟨K⟩⟩ := exists_marked_handles M
  obtain ⟨H', hH⟩ := exists_labelled_handle H
  obtain ⟨K', hK⟩ := exists_labelled_handle K
  obtain ⟨E, hE⟩ := exists_marked_torus_homeomorph M H' K' hH hK
  have hdisk (p : Square) : projectModel E (modelPoint (Sum.inl p)) = patch M p := by
    change (E.symm (modelPoint (Sum.inl p))).val = patch M p
    rw [← hE (Sum.inl p), E.symm_apply_apply]
    rfl
  refine ⟨E, ?_, hdisk⟩
  rw [← model_mid, hdisk]
  exact M.center _ (Prod.ext (mid_radial M.r M.positive_r) (mid_radial M.s M.positive_s))

end Bolza.HyperellipticQuotientG9SeparatorGeneratorMarks
