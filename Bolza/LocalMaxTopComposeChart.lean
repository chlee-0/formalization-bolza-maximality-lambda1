/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.LocalMaxTop
public import Bolza.LocalMaxChartHarmonic

/-! Harmonic coefficient coverage and its use in the K1 assemblies. -/

@[expose] public section
set_option autoImplicit false

namespace Bolza.LocalMaxTopComposeChart

open WPNativeBolzaEvaluation LocalMaxTopComponents LocalMaxTop

/-- Every native harmonic field has normalized production coordinates. -/
theorem chart_identification (G : Geometry) : ChartIdentification G := by
  intro F
  obtain ⟨z, hz⟩ := LocalMaxChartHarmonic.field_surjective G F
  obtain ⟨⟨x, y⟩, hxy⟩ := LocalMaxChartHarmonic.normalizedDirection_surjective G z
  exact ⟨x, y, (congrArg (T3QuadraticDictionary.field G) hxy).trans hz⟩

/-- Conditional comparison on the entire punctured quantitative chart ball. -/
theorem lquant_of_family_decrease (G : Geometry)
    (A : ThinPartAmbientL2.Cover G.group G.disjoint) (hSB : S_B)
    (family : FamilyRealization G hSB (2483 / 10000))
    (decrease : CoefficientDecrease G A hSB (2483 / 10000)) : LQuant G A hSB :=
  lquant_of_components G A hSB family decrease (chart_identification G)

/-- Conditional comparison on one common qualitative chart neighborhood. -/
theorem lqual_of_family_decrease (G : Geometry)
    (A : ThinPartAmbientL2.Cover G.group G.disjoint) (hSB : S_B)
    (family : ∃ R : ℝ, 0 < R ∧ FamilyRealization G hSB R)
    (decrease : ∃ R : ℝ, 0 < R ∧ CoefficientDecrease G A hSB R) : LQual G A hSB :=
  lqual_of_components G A hSB family decrease (chart_identification G)

end Bolza.LocalMaxTopComposeChart
