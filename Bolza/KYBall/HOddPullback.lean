/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.EigenMaximumNativeParity
import Bolza.BolzaSpectralInputDefs

/-! The antipodal scalar pullback on the actual Bolza L² space. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Bolza.KYBall.HOddPullback

open GluedCurve MeasureTheory
open scoped ENNReal InnerProductSpace
open BolzaSpectralInput (nativeVolume)

variable (G : WPNativeBolzaEvaluation.Geometry)
  (A : ThinPartAmbientL2.Cover G.group G.disjoint)

abbrev L2 := Lp ℝ 2 (nativeVolume G)

abbrev preserving : MeasurePreserving (Antipodal.antipodal : Space → Space)
    (nativeVolume G) (nativeVolume G) :=
  EigenMaximumNativeParity.antipodal_preserving G A

def pullback : L2 G →ₗ[ℝ] L2 G :=
  Lp.compMeasurePreservingₗ ℝ Antipodal.antipodal (preserving G A)

theorem pullback_ae (v : L2 G) :
    (pullback G A v : Space → ℝ) =ᵐ[nativeVolume G] fun p => v (Antipodal.antipodal p) :=
  Lp.coeFn_compMeasurePreserving v (preserving G A)

theorem pullback_inner (u v : L2 G) :
    inner ℝ (pullback G A u) (pullback G A v) = inner ℝ u v := by
  let F : L2 G →ₗᵢ[ℝ] L2 G :=
    Lp.compMeasurePreservingₗᵢ (E := ℝ) (p := 2) ℝ Antipodal.antipodal (preserving G A)
  exact F.inner_map_map u v

theorem odd_iff_ae (v : L2 G) :
    pullback G A v = -v ↔
      (fun p => v (Antipodal.antipodal p)) =ᵐ[nativeVolume G] fun p => -v p := by
  constructor
  · intro hv
    have he := pullback_ae G A v
    rw [hv] at he
    exact he.symm.trans (Lp.coeFn_neg v)
  · intro hv
    exact Lp.ext ((pullback_ae G A v).trans (hv.trans (Lp.coeFn_neg v).symm))

theorem square_eq_self_of_hyperelliptic_even (v : L2 G)
    (hv : (fun p => v (GlobalReciprocal.hyperelliptic p)) =ᵐ[nativeVolume G] v) :
    pullback G A (pullback G A v) = v := by
  apply Lp.ext
  have he := (preserving G A).quasiMeasurePreserving.ae_eq_comp (pullback_ae G A v)
  filter_upwards [pullback_ae G A (pullback G A v), he, hv] with p h₁ h₂ h₃
  change pullback G A v (Antipodal.antipodal p) =
    v (Antipodal.antipodal (Antipodal.antipodal p)) at h₂
  exact h₁.trans (h₂.trans ((congrArg (fun q : Space => v q) (Antipodal.square p)).trans h₃))

end Bolza.KYBall.HOddPullback
