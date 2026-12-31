/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.Gap.Trial
import Bolza.KYBall.HOddPullback
import Bolza.KYBall.HLineMinMax
import Bolza.KYBall.HLineTrial
import Bolza.SpectralTrace.NativeFourthSlot

/-! Orthogonal parity components and detection of the odd first eigenspace
by a low Temple trial. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Bolza.KYBall.HOddDetect

open GluedCurve MeasureTheory
open scoped ENNReal InnerProductSpace
open BolzaSpectralInput (nativeVolume eigenspace)
open HOddPullback (L2 pullback pullback_inner)
open HLineTrial (trial)

variable (G : WPNativeBolzaEvaluation.Geometry)
  (A : ThinPartAmbientL2.Cover G.group G.disjoint)

theorem even_orthogonal_odd {v u : L2 G}
    (hv : pullback G A v = v) (hu : pullback G A u = -u) : inner ℝ v u = 0 := by
  have h := pullback_inner G A v u
  rw [hv, hu, inner_neg_right] at h
  linarith

/-- The two projections on the first space use the involutive action on that
space, supplied by hyperelliptic evenness. -/
theorem first_parity_decomposition {x : L2 G}
    (hx : x ∈ eigenspace G A) (hp : pullback G A x ∈ eigenspace G A)
    (h₂ : pullback G A (pullback G A x) = x) :
    ∃ v ∈ eigenspace G A, ∃ w ∈ eigenspace G A,
      pullback G A v = v ∧ pullback G A w = -w ∧ x = v + w := by
  let P := pullback G A
  let E := eigenspace G A
  change P (P x) = x at h₂
  refine ⟨(1 / 2 : ℝ) • (x + P x), E.smul_mem _ (E.add_mem hx hp),
    (1 / 2 : ℝ) • (x - P x), E.smul_mem _ (E.sub_mem hx hp), ?_, ?_, ?_⟩
  · rw [map_smul, map_add, h₂, add_comm (P x) x]
  · rw [map_smul, map_sub, h₂, ← smul_neg, neg_sub]
  · module

theorem trial_odd (i : Fin 3) :
    pullback G A (Reference.value G A (trial G A i)) = -Reference.value G A (trial G A i) := by
  apply (HOddPullback.odd_iff_ae G A _).mpr
  have hv : ∀ᵐ p ∂nativeVolume G,
      Reference.value G A (trial G A i) p =
        T3NativeTrialLaws.component Finset.univ ThinPartVertexNamedTrial.realCoef
          ThinPartVertexNamedTrial.a ThinPartVertexNamedTrial.b ThinPartVertexNamedTrial.c
          ThinPartVertexNamedTrial.d i p :=
    NativeMemberUnionTemple.raw5_value G A i
  have he := (HOddPullback.preserving G A).quasiMeasurePreserving.ae_eq_comp hv
  filter_upwards [hv, he] with p hp ha
  simp only [Function.comp_apply] at ha
  rw [ha, hp, AntipodalFrame.component_antipodal]

/-- An odd vector with nonzero projection detects the odd first space. -/
theorem exists_odd_first_of_not_orthogonal {u : L2 G}
    (hn : u ∉ (eigenspace G A)ᗮ) (hOddTrial : pullback G A u = -u)
    (hstable : ∀ x ∈ eigenspace G A, pullback G A x ∈ eigenspace G A)
    (hsquare : ∀ x ∈ eigenspace G A, pullback G A (pullback G A x) = x) :
    ∃ x ∈ eigenspace G A, x ≠ 0 ∧ pullback G A x = -x := by
  by_contra h
  apply hn
  apply ((eigenspace G A).mem_orthogonal _).mpr
  intro x hx
  obtain ⟨v, hv, w, hw, hEven, hOdd, hsum⟩ :=
    first_parity_decomposition G A hx (hstable x hx) (hsquare x hx)
  have hz : w = 0 := by
    by_contra hne
    exact h ⟨w, hw, hne, hOdd⟩
  rw [hsum, hz, add_zero]
  exact even_orthogonal_odd G A hEven hOddTrial

/-- A low mean-zero Temple trial detects the odd first space. -/
theorem exists_odd_first (hTrial : HLineTrial.TrialRayleighBound G A)
    (hstable : ∀ x ∈ eigenspace G A, pullback G A x ∈ eigenspace G A)
    (hsquare : ∀ x ∈ eigenspace G A, pullback G A (pullback G A x) = x) :
    ∃ x ∈ eigenspace G A, x ≠ 0 ∧ pullback G A x = -x := by
  obtain ⟨i, hi⟩ := Gap.Trial.exists_trial_not_orthogonal G A
    (b := 39 / 10) (by norm_num)
    (fun u _ hmean horth => SpectralTrace.NativeFourthSlot.full_gap G A u hmean horth)
    hTrial
  exact exists_odd_first_of_not_orthogonal G A hi (trial_odd G A i) hstable hsquare


end Bolza.KYBall.HOddDetect

#print axioms Bolza.KYBall.HOddDetect.exists_odd_first
