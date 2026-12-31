/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.Geodesics

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.Thin
open Model Constants Geodesics
open scoped Manifold ENNReal
open ThinPartEmbeddedCollar ThinPartIsometryAnalytic

local notation "P" => 𝓘(ℝ, ThinPartFermi.Plane)

/-- The source length is computed with the installed physical distance. -/
theorem systole_eq_native (X : Surface) :
    systole X = ThinPartAmbientLengthMetric.rectifiableSystole X.group X.disjoint
      (groups_analytic X.group) := by
  letI : PseudoEMetricSpace X.carrier := intrinsicPseudoMetric X
  letI : IsRiemannianManifold P X.carrier := ⟨fun _ _ => rfl⟩
  exact ThinPartSourceThin.source_systole X.group X.disjoint X.projection X.quotient
    X.projection_eq X.localDiffeo X.pullback

/-- The intrinsic thin-part endpoint with the supplied oriented quotient presentation. -/
theorem thin_of_systole (X : Surface) (h : systole X ≤ ENNReal.ofReal epsilon) :
    lambda1 X < thinBound := by
  letI := regularMetric X
  letI : CompactSpace (Ambient X.group) := X.quotient.symm.compactSpace
  let A := ThinPartAmbientL2.canonicalCover X.group X.disjoint
  have hvalue : lambda1 X = ThinPartSourceThin.firstValue X.group X.disjoint X.quotient A :=
    ThinPartIntrinsicSpectrum.lambda1_eq_firstValue X.group X.disjoint X.projection
      X.quotient X.projection_eq X.localDiffeo X.pullback A
  rw [systole_eq_native X] at h
  rw [hvalue]
  exact ThinPartNativeAreaThin.firstValue_thin X.group X.disjoint X.orientation A h

/-- The manuscript thin proposition follows from the stronger systole estimate. -/
def ThetaThin : Prop :=
  ∀ (X : GenusTwo) (c : SimpleGeodesic X.val), c.length ≤ epsilon →
    lambda1 X.val ≤ thinBound ∧ thinBound < threshold

theorem theta_thin : ThetaThin := by
  intro X c hc
  exact ⟨(thin_of_systole X.val ((systole_le_length c).trans
    (ENNReal.ofReal_le_ofReal hc))).le, by norm_num [thinBound, threshold]⟩

end Bolza.PaperSkeleton.Thin
