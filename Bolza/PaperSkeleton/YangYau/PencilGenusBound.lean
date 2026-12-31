/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.YangYau.PencilAtlasBound
import Bolza.PaperSkeleton.YangYau.NativePencil

noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.YangYau.PencilGenusBound

open Model

/-- Apply the degree estimate to the native atlas on the supplied surface. -/
theorem lambda_area_le_genus (X : Surface) (g : ℕ)
    (hg : HasGenus X g) (hTwo : 2 ≤ g) :
    lambda1 X * area X ≤ 8 * Real.pi * (g : ℝ) := by
  letI := ComplexAtlas.chartedSpace X
  letI := ComplexAtlas.complex_manifold X
  obtain ⟨f, hf⟩ := NativePencil.exists_sphere_map_degree_le_genus X g hg hTwo
  have h := PencilAtlasBound.lambda_area_le X f
  exact h.trans (mul_le_mul_of_nonneg_left
    (by exact_mod_cast hf) (by positivity))

#print axioms lambda_area_le_genus

end Bolza.PaperSkeleton.YangYau.PencilGenusBound
