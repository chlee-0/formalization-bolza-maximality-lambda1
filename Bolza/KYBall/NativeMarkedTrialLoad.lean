/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.OctagonTriangleReadout
import Bolza.KYBall.KleinChamberMomentIntegrable

/-! The literal marked column loads exist as functions in the native L² space. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.KYBall.NativeMarkedTrialLoad

open GluedCurve MeasureTheory Set
open scoped UpperHalfPlane
open ThinPartFermi (Plane)
open ThinPartCoordinateChambers (V)
open WPNativeBolzaEvaluation (Geometry)
open OctagonTriangleInteriors (reflectedRegion)
open OctagonTriangleReadout (openSeed openSeed_memLp)
open OctagonTrialColumns (column)
open KleinTrialLaplacian (laplacian)

local notation "C" => ThinPartPromotedSheets.charts NativeChamberFirstSheet.firstInclusion
  NativeChamberFirstSheet.firstInclusion_openEmbedding 0

/-- In any common column order the folded Laplacians of the marked branches
have native L² representatives on the supplied geometry. -/
theorem exists_load (G : Geometry) (H : reflectedRegion ≃ₜ (C).source) (σ : Equiv.Perm (Fin 3)) :
    ∃ L : Fin 3 → Lp ℝ 2 (BolzaSpectralInput.nativeVolume G), ∀ j,
      (L j : Space → ℝ) =ᵐ[BolzaSpectralInput.nativeVolume G]
        fun p => OctagonTrialFold.extend
          (openSeed H (fun q k => laplacian (fun w => column w (σ k)) q))
          (SphereGeneratorAction.coordinates p) j := by
  obtain ⟨B, hB⟩ := KleinChamberMomentIntegrable.column_load_bounded 0
  let f : Plane → V := fun q k => laplacian (fun w => column w (σ k)) q
  let g : Fin 3 → Space → ℝ := fun j p =>
    OctagonTrialFold.extend (openSeed H f) (SphereGeneratorAction.coordinates p) j
  have hg (j : Fin 3) : MemLp (g j) 2 (BolzaSpectralInput.nativeVolume G) := by
    apply openSeed_memLp G H f j (B := max B 0) (le_max_right B 0)
    · intro k
      exact (KleinColumnLoadBound.column_load_continuousOn (σ k)).mono
        (fun _ hq => KleinOctagonMirrorBijection.triangle_d_pos hq)
    · intro k q hq
      exact (by simpa [f] using hB (σ k) q hq :
        ‖f q k‖ ≤ B).trans (le_max_left B 0)
  exact ⟨fun j => (hg j).toLp (g j), fun j => (hg j).coeFn_toLp⟩

end Bolza.KYBall.NativeMarkedTrialLoad

#print axioms Bolza.KYBall.NativeMarkedTrialLoad.exists_load
