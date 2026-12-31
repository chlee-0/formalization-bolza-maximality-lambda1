/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.NativeMarkedTrialSector
import Bolza.KYBall.HOddForms
import Bolza.SpectralTrace.FirstMultiplicityJoin
import Batteries.Tactic.OpenPrivate

/-! The marked trial and its native first projection have antipodal oddness. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Bolza.KYBall.NativeMarkedTrialAntipodal

open GluedCurve MeasureTheory
open WPNativeBolzaEvaluation (Geometry)
open scoped UpperHalfPlane
open R2EOctagonBelyiSide.NormalizedMap (Normalization octagonQuotient)
open R2FMetricTransport.Base (BiholomorphicComparison)
open NativeMarkedClosedChamber (CenterMark MidpointMark closedSeed closedSeed_boundaryValues)
open NativeMarkedTrialC1 (trial)
open ThinPartCoordinateChambers (Label motion motion_apply sign)
open HOddPullback (pullback)

open private coordinates_unit from Bolza.KYBall.NativeMarkedClosedChamber

variable (G : Geometry) (A : ThinPartAmbientL2.Cover G.group G.disjoint)

local notation "μ" => BolzaSpectralInput.nativeVolume G
local notation "H₁" => Reference.H1 G A
local notation "val" => Reference.value G A
local notation "M" => Reference.mass G A
local notation "D" => Reference.energy G A
local notation "coord" => SphereGeneratorAction.coordinates

/-- Inverting all three sphere coordinates changes the sign of every
column of the folded degree-52 trial. -/
theorem trial_antipodal {N : Normalization} (F : BiholomorphicComparison (octagonQuotient N))
    (hc : CenterMark F) (hm : MidpointMark F) (i : Fin 3) (p : Space) :
    trial G F hc hm i (Antipodal.antipodal p) = -trial G F hc hm i p := by
  let l : Label := (1, fun _ => true)
  have h : coord (Antipodal.antipodal p) = motion l (coord p) := by
    funext j
    fin_cases j <;> simp [l, SphereGeneratorAction.coordinates, Antipodal.sphere_action,
      motion_apply, sign]
  unfold trial
  rw [h, OctagonTrialFold.extend_motion (closedSeed_boundaryValues G F hc hm) (coordinates_unit p)]
  simp [l, motion_apply, sign]

/-- Oddness holds for the native L² class of each marked column. -/
theorem marked_value_odd {N : Normalization} (F : BiholomorphicComparison (octagonQuotient N))
    (hc : CenterMark F) (hm : MidpointMark F) (i : Fin 3) {u : H₁}
    (hu : (val u : Space → ℝ) =ᵐ[μ] trial G F hc hm i) :
    pullback G A (val u) = -(val u) := by
  apply (HOddPullback.odd_iff_ae G A _).mpr
  have hAnti := (HOddPullback.preserving G A).quasiMeasurePreserving.ae_eq_comp hu
  filter_upwards [hAnti, hu] with p h₁ h₂
  change val u (Antipodal.antipodal p) = trial G F hc hm i (Antipodal.antipodal p) at h₁
  rw [h₁, h₂, trial_antipodal]

/-- The native first projection of an odd trial is odd on the same
measure. This uses the existing form isometry of the antipodal lift. -/
theorem proj_odd (E : Fin 3 → H₁)
    (hE : ∀ i, val (E i) ∈ BolzaSpectralInput.eigenspace G A)
    (hON : ∀ i j, M (E i) (E j) = if i = j then 1 else 0)
    (u : H₁) (hu : pullback G A (val u) = -(val u)) :
    pullback G A (val (FormTrialProjection.proj M E u)) = -(val (FormTrialProjection.proj M E u)) := by
  obtain ⟨R, hR, hVal, hD, hM⟩ := HOddForms.form_action G A
  have heig (i : Fin 3) (v : H₁) : D (E i) v = BolzaSpectralInput.lambdaB G A * M (E i) v := by
    obtain ⟨x, hx, hweak⟩ := T3NativeBaselineActual.first_eigen_identity G A (val (E i)) (hE i)
    have he : x = E i := Subtype.ext hx
    rw [← he]
    exact hweak v
  have hSpan := T3NativeCharacterFrame.native_action_span_of_finrank G A
    (SpectralTrace.FirstMultiplicityJoin.first_multiplicity G A) E hE heig hON R hD hM hR
  have hOdd : R u = -u := by
    apply Subtype.ext
    change val (R u) = -(val u)
    exact (hVal u).trans hu
  have hProj := (FormCharacterFrame.proj_comm M E hON R hM hSpan u).symm
  rw [hOdd] at hProj
  have hNeg : FormTrialProjection.proj M E (-u) = -(FormTrialProjection.proj M E u) := by
    simp only [FormTrialProjection.proj, map_neg, LinearMap.neg_apply, neg_smul, Finset.sum_neg_distrib]
  rw [← hVal, hProj, hNeg]
  rfl

/-- The odd columns transfer the law to their entire first eigenspace. -/
theorem odd_of_span (u : Fin 3 → H₁)
    (hSpan : Submodule.span ℝ (Set.range fun i => val (u i)) = BolzaSpectralInput.eigenspace G A)
    (hOdd : ∀ i, pullback G A (val (u i)) = -(val (u i)))
    {x : HOddPullback.L2 G} (hx : x ∈ BolzaSpectralInput.eigenspace G A) :
    pullback G A x = -x := by
  rw [← hSpan] at hx
  obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hx
  simp only [map_sum, map_smul, hOdd, smul_neg, Finset.sum_neg_distrib]

end Bolza.KYBall.NativeMarkedTrialAntipodal

#print axioms Bolza.KYBall.NativeMarkedTrialAntipodal.trial_antipodal
#print axioms Bolza.KYBall.NativeMarkedTrialAntipodal.marked_value_odd
#print axioms Bolza.KYBall.NativeMarkedTrialAntipodal.proj_odd
#print axioms Bolza.KYBall.NativeMarkedTrialAntipodal.odd_of_span
