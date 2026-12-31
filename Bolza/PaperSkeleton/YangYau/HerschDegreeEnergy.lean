/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.YangYau.DegreeEnergy
import Bolza.PaperSkeleton.YangYau.HerschRayleigh
import TauCeti.Analysis.InnerProductSpace.Sphere.Hersch.Smooth
import TauCeti.Geometry.Manifold.Riemannian.Sphere.Hersch

noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.YangYau.HerschDegreeEnergy

open Bundle MeasureTheory Set TauCeti.RiemannSurface
open scoped ContDiff InnerProductSpace Manifold
open Model ThinPartFermi
open DegreeEnergyBase (RoundSphere ConformalFactor)
open DegreeEnergyFibres (roundMap)
open DegreeEnergyNative (coordinateTrial coordinateTrial_value)
open HerschBase (AmbientSpace)

local notation "P" => 𝓘(ℝ, Plane)

/-- Hersch centering multiplies the squared dilation by the round length factor squared. -/
theorem conformalFactor_postcompose {X : Surface} {f : X.carrier → RoundSphere}
    (hf : ContMDiff P (𝓡 2) ∞ f) {a : X.carrier → ℝ} (ha : ConformalFactor X f a)
    {b : AmbientSpace} (hb : ‖b‖ < 1) :
    ConformalFactor X (TauCeti.herschHomeomorph hb ∘ f) (fun x =>
      (√(1 - ‖b‖ ^ 2) / (1 + ⟪b, (f x : AmbientSpace)⟫_ℝ)) ^ 2 * a x) := by
  intro x u v
  have hB := (TauCeti.contMDiff_herschHomeomorph (n := 2) (m := ∞) hb).mdifferentiable
    (by simp) (f x)
  have hF := hf.mdifferentiable (by simp) x
  rw [mfderiv_comp_apply x hB hF u, mfderiv_comp_apply x hB hF v,
    TauCeti.inner_mfderiv_herschHomeomorph hb, ha x u v, mul_assoc]

/-- For a finite holomorphic map presented as a smooth conformal map to
the round sphere, the centered trials have the degree bound on the native
Rayleigh quotient. Centering only changes the target identification in
the degree-energy formula. -/
theorem lambda_area_le_of_roundMap {X : Surface} [ChartedSpace ℂ X.carrier]
    [IsManifold 𝓘(ℂ) 1 X.carrier]
    {Y : Type*} [TopologicalSpace Y] [T2Space Y] [PreconnectedSpace Y]
    [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) 1 Y]
    (p : FiniteHolomorphicMap X.carrier Y) (e : Y ≃ₜ RoundSphere)
    (hf : ContMDiff P (𝓡 2) ∞ (roundMap p e)) {a : X.carrier → ℝ}
    (ha : ConformalFactor X (roundMap p e) a) :
    lambda1 X * area X ≤ 8 * Real.pi * (degree p : ℝ) := by
  have hfinite (y : RoundSphere) : (roundMap p e ⁻¹' {y}).Finite := by
    apply (p.finite_fiber (e.symm y)).subset
    intro x hx
    change e (p x) = y at hx
    change p x = e.symm y
    rw [← hx, e.symm_apply_apply]
  apply HerschRayleigh.lambda_area_le_of_centered_energy X (roundMap p e) (degree p)
    hf hfinite
  intro b hb hsmooth
  let centered : Y ≃ₜ RoundSphere := e.trans (TauCeti.herschHomeomorph hb)
  have hCentered : ContMDiff P (𝓡 2) ∞ (roundMap p centered) := hsmooth
  refine ⟨coordinateTrial X (roundMap p centered) hCentered, fun i => ?_, ?_⟩
  · exact coordinateTrial_value hCentered i
  · exact (DegreeEnergy.sum_coordinate_dirichlet_eq p centered hCentered
      (conformalFactor_postcompose hf ha hb)).le

#print axioms conformalFactor_postcompose
#print axioms lambda_area_le_of_roundMap

end Bolza.PaperSkeleton.YangYau.HerschDegreeEnergy
