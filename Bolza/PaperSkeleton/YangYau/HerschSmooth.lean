/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.YangYau.HerschBase
public import Bolza.LipschitzNativeH1.Admission
public import Mathlib.Geometry.Manifold.Instances.Sphere
public import TauCeti.Analysis.InnerProductSpace.Sphere.Hersch.Basic
import TauCeti.Analysis.InnerProductSpace.Sphere.Hersch.Smooth
import Bolza.LocalMaximalitySourceSmoothH1

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.YangYau.HerschSmooth

open MeasureTheory
open scoped ContDiff Manifold
open PaperSkeleton.Model (Surface)
open ThinPartFermi (Plane)
open HerschBase (AmbientSpace UnitSphere coordinate)
open LipschitzNativeH1.Admission (SourceH1 sourceValue sourceVolume)

local notation "P" => 𝓘(ℝ, Plane)

local instance sphereAmbientDimension : Fact (Module.finrank ℝ AmbientSpace = 2 + 1) :=
  ⟨by rw [finrank_euclideanSpace_fin]⟩

/-- Postcomposition with the Hersch sphere homeomorphism preserves smoothness. -/
theorem smooth_postcompose (X : Surface) (Φ : X.carrier → UnitSphere)
    (hΦ : ContMDiff P (𝓡 2) ∞ Φ) {a : AmbientSpace} (ha : ‖a‖ < 1) :
    ContMDiff P (𝓡 2) ∞ (TauCeti.herschHomeomorph ha ∘ Φ) :=
  (TauCeti.contMDiff_herschHomeomorph (n := 2) ha).comp hΦ

/-- A smooth sphere coordinate enters the full scalar H¹ graph with its literal
value almost everywhere. -/
theorem smooth_coordinate_admission (X : Surface) (G : X.carrier → UnitSphere)
    (hG : ContMDiff P (𝓡 2) ∞ G) (i : Fin 3) :
    ∃ u : SourceH1 X, sourceValue X u =ᵐ[sourceVolume X] fun x => coordinate i (G x) := by
  let L : AmbientSpace →L[ℝ] ℝ := EuclideanSpace.proj i
  have hcoe : ContMDiff (𝓡 2) 𝓘(ℝ, AmbientSpace) ∞
      ((↑) : UnitSphere → AmbientSpace) := contMDiff_coe_sphere
  have hs : ContMDiff P 𝓘(ℝ, ℝ) ∞ (fun x => coordinate i (G x)) :=
    L.contMDiff.comp (hcoe.comp hG)
  exact LocalMaximalitySourceSmoothH1.smooth_admission X.group X.disjoint
    X.projection X.quotient X.projection_eq X.localDiffeo X.pullback
    (ThinPartAmbientL2.canonicalCover X.group X.disjoint) _ hs

end Bolza.PaperSkeleton.YangYau.HerschSmooth
