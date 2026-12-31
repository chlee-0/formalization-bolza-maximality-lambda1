/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.SpectralTrace.EigenRegularity
import Bolza.SpectralTrace.RhoLiftBase
import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.Tactic.Ring

/-! Complexification and rescaling of the smooth native eigenfunction lifts. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.SpectralTrace.RhoLiftRegularity

open InnerProductSpace Laplacian MeasureTheory
open R2FMetricTransport (geometry)
open RhoLiftBase (Intertwiner lift)
open SigmaLiftBase (markedComparison)
open EigenRegularityCoordinates (coordinateLift)
open EigenRegularityInterior (LocalWeakData)
open EigenfunctionMultiplierDisk (upperCoordinates)
open TauCeti.UpperHalfPlane (hyperbolicLaplacian hyperbolicLaplacian_apply)
open scoped ContDiff UpperHalfPlane

private theorem hyperbolicLaplacian_const_mul {f : ℍ → ℂ}
    (hf : ContDiffOn ℝ 2 (upperCoordinates f) UpperHalfPlane.upperHalfPlaneSet)
    (c : ℂ) (z : ℍ) :
    hyperbolicLaplacian (fun w => c * f w) z = c * hyperbolicLaplacian f z := by
  have hx : ContDiffAt ℝ 2 (f ∘ UpperHalfPlane.ofComplex) (z : ℂ) :=
    hf.contDiffAt (UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds z.im_pos)
  have hcoords : (fun w => c * f w) ∘ UpperHalfPlane.ofComplex =
      c • (f ∘ UpperHalfPlane.ofComplex) := rfl
  rw [hyperbolicLaplacian_apply, hcoords, laplacian_smul c hx, hyperbolicLaplacian_apply]
  simp only [smul_eq_mul]
  ring

private theorem exists_smooth_component (T : Intertwiner markedComparison) (e c : ℝ) (i : Fin 3)
    (hreg : LocalWeakData e (coordinateLift (fun z => (T (Pi.basisFun ℝ (Fin 3) i))
      ((geometry markedComparison).projection z)))) :
    ∃ f : ℍ → ℂ,
      (f =ᵐ[volume] fun z => (c : ℂ) * lift markedComparison T z i) ∧
      ContDiffOn ℝ 2 (upperCoordinates f) UpperHalfPlane.upperHalfPlaneSet ∧
      ∀ z : ℍ, hyperbolicLaplacian f z = (e : ℂ) * f z := by
  let G := geometry markedComparison
  let v : Lp ℝ 2 (EigenRegularityNative.nativeVolume G) := T (Pi.basisFun ℝ (Fin 3) i)
  obtain ⟨f, hf, ha, _, he⟩ := EigenRegularity.exists_smooth_lift_of_local_data G v hreg
  have hcomplex : ContDiffOn ℝ 2 (upperCoordinates (fun z => (f z : ℂ)))
      UpperHalfPlane.upperHalfPlaneSet :=
    Complex.ofRealCLM.contDiff.comp_contDiffOn (hf.of_le (by simp))
  refine ⟨fun z => (c : ℂ) * (f z : ℂ), ?_, contDiffOn_const.mul hcomplex, ?_⟩
  · exact ha.mono (fun _ hz => congrArg (fun x : ℝ => (c : ℂ) * (x : ℂ)) hz)
  · intro z
    rw [hyperbolicLaplacian_const_mul hcomplex, he z]
    ring

/-- The three smooth components represent one rescaled lift almost everywhere. -/
theorem exists_smooth_scaled_lift (T : Intertwiner markedComparison) (e c : ℝ)
    (hreg : ∀ i, LocalWeakData e (coordinateLift (fun z => (T (Pi.basisFun ℝ (Fin 3) i))
      ((geometry markedComparison).projection z)))) :
    ∃ u : ℍ → Fin 3 → ℂ,
      (u =ᵐ[volume] fun z i => (c : ℂ) * lift markedComparison T z i) ∧
      (∀ i, ContDiffOn ℝ 2 (upperCoordinates (fun z => u z i)) UpperHalfPlane.upperHalfPlaneSet) ∧
      ∀ i z, hyperbolicLaplacian (fun w => u w i) z = (e : ℂ) * u z i := by
  choose f hrep hsmooth heigen using fun i => exists_smooth_component T e c i (hreg i)
  refine ⟨fun z i => f i z, ?_, hsmooth, heigen⟩
  filter_upwards [ae_all_iff.mpr hrep] with z hz
  exact funext hz

end Bolza.SpectralTrace.RhoLiftRegularity
