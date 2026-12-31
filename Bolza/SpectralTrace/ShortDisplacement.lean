/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.SpectralTrace.ShortDisplacementBoundary
import Bolza.SpectralTrace.ShortDisplacementMetric
import Bolza.SpectralTrace.ShortDisplacementTrace
import Bolza.SpectralTrace.SigmaCapClasses

/-! Hyperbolic exclusion at the support cutoff of the rotation-sector trace test. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.SpectralTrace.ShortDisplacement

open MeasureTheory
open scoped UpperHalfPlane BigOperators
open BolzaTriangleGeometry (orientedFundamentalPolygon)
open BolzaTriangleGeometryNormalizer (orientedGroup)
open ShortDisplacementBoundary (boundary_fixed)
open ShortDisplacementMetric (trace_lt_of_short)
open ShortDisplacementNativeModel (exists_native_word liftWord)
open ShortDisplacementTrace (trace_le_two)
open SigmaCapClasses (cap_classes ellipticTags classMass classTrace)
open SigmaCapClassesProfile (k₂ halfProfile)
open SigmaCharacter (sigmaChar)
open ThinPartAmbientCharts (action)
open ThinPartHyperbolicNormalForm (trace trace_eq)
open TwistedKernel (kernel)

/-- At the closed support cutoff, every motion of the actual triangle group
with a short displacement fixes an upper-half-plane point. -/
theorem short_displacement_fixed :
    letI := action orientedGroup
    ∀ γ : orientedGroup, ∀ z : ℍ, dist z (γ • z) ≤ 6 / 5 → ∃ w : ℍ, γ • w = w := by
  letI := action orientedGroup
  intro γ z hz
  obtain ⟨w, hw⟩ := exists_native_word γ
  have he : ThinPartUniformizingAction.nativeSL2 (liftWord w) z = γ • z :=
    congrArg (fun e : ℍ ≃ᵢ ℍ => e z) hw
  have hcap := trace_lt_of_short (liftWord w) z (by rwa [he])
  rw [trace_eq] at hcap
  have htrace : |trace (liftWord w)| ≤ 2 := by
    rw [trace_eq]
    exact trace_le_two w hcap
  rcases lt_or_eq_of_le htrace with hlt | heq
  · obtain ⟨u, hu⟩ := ThinPartTraceClassification.elliptic_fixed (liftWord w) hlt
    rw [hw] at hu
    exact ⟨u, hu⟩
  · exact boundary_fixed _ γ hw heq

/-- The DL7 cap split, with the short-displacement premise discharged. -/
theorem cap_classes_unconditional :
    letI := action orientedGroup
    (((∫ z in orientedFundamentalPolygon, ∫ w in orientedFundamentalPolygon,
        ∑ i, ∑ j, ‖kernel sigmaChar halfProfile z w i j‖ ^ 2) : ℝ) : ℂ) =
      (∫ _z in orientedFundamentalPolygon, k₂ 0) * 3 +
        ∑ c ∈ ellipticTags, classMass c * classTrace c :=
  cap_classes short_displacement_fixed

end Bolza.SpectralTrace.ShortDisplacement
