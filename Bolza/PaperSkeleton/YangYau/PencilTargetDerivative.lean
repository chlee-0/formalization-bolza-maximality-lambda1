/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.YangYau.ComplexAtlasRealCompatibility
import TauCeti.Geometry.Manifold.Instances.OnePoint.Basic
import TauCeti.Geometry.Manifold.IsManifold.RestrictScalars

noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.YangYau.PencilTargetDerivative

open ThinPartFermi (Plane)
open scoped ContDiff Manifold Topology
local notation "P" => 𝓘(ℝ, Plane)
local notation "C" => 𝓘(ℝ, ℂ)

/-- At the image point the preferred target chart preserves the tangent
representative, even when the pencil takes the value infinity. -/
theorem image_chart_apply (g : Plane → OnePoint ℂ) (p : Plane)
    (hg : MDifferentiableAt P C g p) (u : Plane) :
    fderiv ℝ (chartAt ℂ (g p) ∘ g) p u =
      (show ℂ from mfderiv P C g p u) := by
  letI : IsManifold C 1 (OnePoint ℂ) :=
    IsManifold.restrictScalars ℝ
      (show IsManifold 𝓘(ℂ) 1 (OnePoint ℂ) from IsManifold.of_le (n := ω) (by simp))
  have hc := mfderiv_extChartAt_self (I := C) (x := g p)
  rw [extChartAt_coe, modelWithCornersSelf_coe, Function.id_comp] at hc
  have hd : MDifferentiableAt C C (chartAt ℂ (g p)) (g p) :=
    (contMDiffAt_of_mem_maximalAtlas
      (IsManifold.subset_maximalAtlas (I := C) (n := 1) (chart_mem_atlas ℂ (g p)))
      (mem_chart_source ℂ (g p))).mdifferentiableAt (by simp)
  have h := mfderiv_comp_apply p hd hg u
  rw [mfderiv_eq_fderiv, hc] at h
  exact h

#print axioms image_chart_apply

end Bolza.PaperSkeleton.YangYau.PencilTargetDerivative
