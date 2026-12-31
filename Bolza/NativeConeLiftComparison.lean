/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.NativeChamberLabels
import Mathlib.Tactic.FinCases

/-! Fibers of the native coordinate map. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.NativeConeLiftComparison

open GluedCurve Set

local notation "crd" => SphereGeneratorAction.coordinates
local notation "deck" => GlobalReciprocal.hyperelliptic

/-- The native coordinate fiber consists of a point and its hyperelliptic image. -/
theorem coordinate_fiber (p q : Space) (h : crd q = crd p) : q = p ∨ q = deck p := by
  have hs : SphereMarking.surface q = SphereMarking.surface p := by
    apply Subtype.ext
    ext n
    fin_cases n
    · exact congrFun h 1
    · exact congrFun h 2
    · exact congrFun h 0
  have hq : q ∈ SphereMarking.surface ⁻¹' {SphereMarking.surface p} := hs
  rw [SphereMarking.surface_fiber] at hq
  simpa only [mem_insert_iff, mem_singleton_iff] using hq

end Bolza.NativeConeLiftComparison

#print axioms Bolza.NativeConeLiftComparison.coordinate_fiber
