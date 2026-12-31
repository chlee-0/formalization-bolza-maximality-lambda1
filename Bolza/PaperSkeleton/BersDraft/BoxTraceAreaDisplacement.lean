/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.Model
import Bolza.PaperSkeleton.Thin
import Bolza.ThinPartNativeMinimum
import Bolza.WPDiskEmbedding

public section

set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.BoxTraceAreaDisplacement

open Model ThinPartEmbeddedCollar ThinPartIsometryAnalytic
open scoped UpperHalfPlane ENNReal

private theorem systole_realization (X : Surface) :
    ∃ s > 0, systole X = ENNReal.ofReal s ∧
      ∀ g : X.group, g ≠ 1 → ∀ z : ℍ, s ≤ dist z ((g : ℍ ≃ᵢ ℍ) z) := by
  letI : CompactSpace (Ambient X.group) := X.quotient.symm.compactSpace
  obtain ⟨s, hs, g, hg, z, hz, hmin⟩ :=
    ThinPartNativeMinimum.attained_minimum X.group X.disjoint
  have hloop := WPDiskEmbedding.displacement_mem_loopLengths X.group X.disjoint
    (groups_analytic X.group) g hg z
  rw [hz] at hloop
  have hrect := (ThinPartAmbientLengthMetric.rectifiable_attained X.group X.disjoint
    (groups_analytic X.group) s hmin hloop).2
  exact ⟨s, hs, (Thin.systole_eq_native X).trans hrect, hmin⟩

/-- The intrinsic systole is finite and strictly positive on the packed surface. -/
theorem systole_finite_positive (X : Surface) :
    systole X ≠ ⊤ ∧ 0 < (systole X).toReal := by
  obtain ⟨s, hs, hsys, _⟩ := systole_realization X
  rw [hsys, ENNReal.toReal_ofReal hs.le]
  exact ⟨ENNReal.ofReal_ne_top, hs⟩

/-- The intrinsic systole bounds each nonidentity displacement on the given cover. -/
theorem systole_le_displacement (X : Surface) (g : X.group) (hg : g ≠ 1) (z : ℍ) :
    (systole X).toReal ≤ dist z ((g : ℍ ≃ᵢ ℍ) z) := by
  obtain ⟨s, hs, hsys, hmin⟩ := systole_realization X
  rw [hsys, ENNReal.toReal_ofReal hs.le]
  exact hmin g hg z

end Bolza.PaperSkeleton.BersDraft.BoxTraceAreaDisplacement
