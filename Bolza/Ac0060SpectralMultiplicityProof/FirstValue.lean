/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.Ac0060SpectralMultiplicityProof.Native
import Bolza.BolzaSpectralInputDefs
import Bolza.SpectralInputClosure.NativeLowTriplet
import Mathlib.Tactic.NormNum

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Bolza.Ac0060SpectralMultiplicityProof.FirstValue

open Bundle GluedCurve Native
open scoped ContDiff Manifold UpperHalfPlane

attribute [local instance] T3AxialBaseline.sourcePseudoMetric
  T3AxialBaseline.sourceCharts T3AxialBaseline.sourceManifold

local instance firstValueCompact : CompactSpace Space := CurveAtlas.topology_model.1

variable (G : WPNativeBolzaEvaluation.Geometry) (A : ThinPartAmbientL2.Cover G.group G.disjoint)

set_option maxHeartbeats 600000 in
/-- The counted first slot equals the canonical sharp value on the full native mean-zero H¹ space. -/
theorem firstValue_eq_slot_one (e : ℕ → ℝ) (hm : Monotone e) (hzero : e 0 = 0) (h₁ : 0 < e 1)
    (hcount : ∀ ν : ℝ, Module.finrank ℝ (Native.eigenspace G A ν) = {n | e n = ν}.ncard)
    (hdim : Module.finrank ℝ (Native.eigenspace G A (e 1)) = 3) :
    BolzaSpectralInput.lambdaB G A = e 1 := by
  letI := LocalMaximalityModelMetric.bundle (gC := G.metric)
  let hg := LocalMaximalityCurveDensityRegularity.cover_isometry
    G.metric G.projection G.localDiffeo G.pullback
  have hslots : 0 < {n | e n = e 1}.ncard := by
    rw [← hcount (e 1), hdim]
    norm_num
  exact SpectralInputClosure.NativeLowTriplet.firstValue_eq_of_counted_first
    G.group G.disjoint G.projection G.quotient G.projection_eq G.localDiffeo hg A
    e hm hzero hcount (e 1) h₁ rfl hslots

#print axioms firstValue_eq_slot_one

end Bolza.Ac0060SpectralMultiplicityProof.FirstValue
