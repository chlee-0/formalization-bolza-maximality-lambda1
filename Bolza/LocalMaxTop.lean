/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module
public import Bolza.LocalMaxTopComponents

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192

namespace Bolza.LocalMaxTop

open scoped BigOperators
open WPNativeBolzaEvaluation NativeRegionTwoFamily LocalMaxTopComponents

/-- L-qual in harmonic Beltrami coordinates on the supplied marked underlying
Bolza curve. Every positive WP size below one common cutoff has a genuine
member, and every such realized member strictly decreases the first positive
eigenvalue. The comparison is to the actual lambdaB, not an enclosure.
This statement does not identify the chart image with an open set in moduli. -/
def LQual (G : Geometry) (A : ThinPartAmbientL2.Cover G.group G.disjoint) (hS : S_B) : Prop :=
  letI := normedGroup hS G
  ∃ R : ℝ, 0 < R ∧ ∀ F : WPNativeBeltramiComplex.fields G.rho,
    0 < ‖F‖ → ‖F‖ < R →
    Nonempty (RealizedMember G hS F) ∧
      ∀ M : RealizedMember G hS F, memberLambda M.cover < BolzaSpectralInput.lambdaB G A

/-- L-quant. The entire punctured harmonic-chart WP norm ball, including its
outer boundary. This radius is NOT WP distance. -/
def LQuant (G : Geometry) (A : ThinPartAmbientL2.Cover G.group G.disjoint) (hS : S_B) : Prop :=
  letI := normedGroup hS G
  ∀ F : WPNativeBeltramiComplex.fields G.rho,
    0 < ‖F‖ → ‖F‖ ≤ (2483 / 10000 : ℝ) →
    Nonempty (RealizedMember G hS F) ∧
      ∀ M : RealizedMember G hS F, memberLambda M.cover < BolzaSpectralInput.lambdaB G A

/-- The radial parameter in ANY realization is exactly the actual native WP
norm, by the existing production norm identity. No sphere mass factor. -/
theorem realized_norm (G : Geometry) (hS : S_B)
    (F : WPNativeBeltramiComplex.fields G.rho) (M : RealizedMember G hS F) :
    letI := normedGroup hS G
    M.t = ‖F‖ := by
  letI := normedGroup hS G
  exact (NativeProductionWPParameter.production_native_norm hS G
    M.xh M.yh M.t M.positive.le M.unit).symm.trans
      (congrArg (fun K : WPNativeBeltramiComplex.fields G.rho => ‖K‖) M.field_eq)

/-- M6's remaining surjectivity is enough for the unit production coordinates.
Unlike the unnormalized family parameter, the radial coordinate here is the
WP norm itself. This uses the exact DT involution and the native WP square
formula; it neither assumes a separate WP scaling nor compares Pi sup norms. -/
theorem production_coordinates (G : Geometry) (hS : S_B) (hChart : ChartIdentification G)
    (F : WPNativeBeltramiComplex.fields G.rho) :
    letI := normedGroup hS G
    0 < ‖F‖ →
    ∃ xh yh : Fin 3 → ℝ, TraceQuadSlot.sq xh + TraceQuadSlot.sq yh = 1 ∧
      T3QuadraticDictionary.field G (T3NativeWPUnits.normalizedDirection G
        (‖F‖ • T3Corrector.DT xh) (‖F‖ • T3Corrector.DT yh)) = F := by
  letI := normedGroup hS G
  intro hF
  obtain ⟨x, y, hxy⟩ := hChart F
  let s := ‖F‖
  have hs0 : 0 < s := hF
  have hs : s = Real.sqrt (∑ n : Fin 3, (x n ^ 2 + y n ^ 2)) := by
    change ‖F‖ = _
    rw [← hxy, T3NativeWPUnits.normalized_native_norm hS G]
  have hsum : 0 ≤ ∑ n : Fin 3, (x n ^ 2 + y n ^ 2) :=
    Finset.sum_nonneg fun n _ => by positivity
  have hss : s ^ 2 = ∑ n : Fin 3, (x n ^ 2 + y n ^ 2) := by
    rw [hs, Real.sq_sqrt hsum]
  let xh := s⁻¹ • T3Corrector.DT x
  let yh := s⁻¹ • T3Corrector.DT y
  have hu : TraceQuadSlot.sq xh + TraceQuadSlot.sq yh = 1 := by
    unfold TraceQuadSlot.sq
    rw [← NativeFamilyDirection.split_sum]
    dsimp only [xh, yh]
    rw [NativeFamilyDirection.sum_sq_scaled, ← hss, inv_pow,
      inv_mul_cancel₀ (pow_pos hs0 2).ne']
  have hx : s • T3Corrector.DT xh = x := by
    dsimp only [xh]
    rw [map_smul, T3Corrector.DT_involution, smul_smul, mul_inv_cancel₀ hs0.ne', one_smul]
  have hy : s • T3Corrector.DT yh = y := by
    dsimp only [yh]
    rw [map_smul, T3Corrector.DT_involution, smul_smul, mul_inv_cancel₀ hs0.ne', one_smul]
  refine ⟨xh, yh, hu, ?_⟩
  change T3QuadraticDictionary.field G (T3NativeWPUnits.normalizedDirection G
    (s • T3Corrector.DT xh) (s • T3Corrector.DT yh)) = F
  rw [hx, hy]
  exact hxy

/-- K4 interface: the existing production gate admits the ENTIRE quantitative
ball. Thus a MemberCover construction for every subunit coefficient supplies
the M3 component at the exact endpoint without a new radius estimate. -/
theorem family_realization_of_admitted_upstream (G : Geometry) (hS : S_B)
    (hMembers : ∀ (x y : Fin 3 → ℝ)
      (hs : T3NativeAnalyticInputsBoundEq.bound x y < 1),
      Nonempty (MemberCover G x y hS hs)) :
    FamilyRealization G hS (2483 / 10000) := by
  intro t xh yh ht hR hu
  have hb := NativeRegionTwoFamily.production_bound xh yh t ⟨ht, hR⟩ hu
  have hs := hb.1.trans_lt hb.2.2
  exact ⟨hs, hMembers _ _ hs⟩

/-- Pointwise assembly on the intersection of the realization and decrease
balls. Existence uses M3 and M6; strict comparison for every member uses M5
and the proved norm identity. -/
theorem comparison_at_of_components (G : Geometry)
    (A : ThinPartAmbientL2.Cover G.group G.disjoint) (hS : S_B) (R3 R5 : ℝ)
    (hM3 : FamilyRealization G hS R3) (hM5 : CoefficientDecrease G A hS R5)
    (hM6 : ChartIdentification G) :
    letI := normedGroup hS G
    ∀ F : WPNativeBeltramiComplex.fields G.rho, 0 < ‖F‖ → ‖F‖ ≤ R3 → ‖F‖ ≤ R5 →
    Nonempty (RealizedMember G hS F) ∧
      ∀ M : RealizedMember G hS F, memberLambda M.cover < BolzaSpectralInput.lambdaB G A := by
  letI := normedGroup hS G
  intro F hF h3 h5
  obtain ⟨xh, yh, hu, heq⟩ := production_coordinates G hS hM6 F hF
  obtain ⟨hs, ⟨m⟩⟩ := hM3 ‖F‖ xh yh hF h3 hu
  refine ⟨⟨⟨‖F‖, xh, yh, hF, hu, heq, hs, m⟩⟩, ?_⟩
  intro M
  have ht : M.t ≤ R5 := by
    rw [realized_norm G hS F M]
    exact h5
  exact hM5 M.t M.xh M.yh M.positive ht M.unit M.small M.cover

/-- Qualitative assembly: take ONE positive radius, the minimum of the member
and coefficient radii, independent of the harmonic direction. -/
theorem lqual_of_components (G : Geometry)
    (A : ThinPartAmbientL2.Cover G.group G.disjoint) (hS : S_B)
    (hM3 : ∃ R : ℝ, 0 < R ∧ FamilyRealization G hS R)
    (hM5 : ∃ R : ℝ, 0 < R ∧ CoefficientDecrease G A hS R)
    (hM6 : ChartIdentification G) : LQual G A hS := by
  unfold LQual
  letI := normedGroup hS G
  obtain ⟨R3, hp3, h3⟩ := hM3
  obtain ⟨R5, hp5, h5⟩ := hM5
  refine ⟨min R3 R5, lt_min hp3 hp5, ?_⟩
  intro F hF hr
  exact comparison_at_of_components G A hS R3 R5 h3 h5 hM6 F hF
    (hr.le.trans (min_le_left R3 R5)) (hr.le.trans (min_le_right R3 R5))

/-- Quantitative assembly: both components must hold to the EXACT requested
radius. A qualitative radius witness cannot be substituted here. -/
theorem lquant_of_components (G : Geometry)
    (A : ThinPartAmbientL2.Cover G.group G.disjoint) (hS : S_B)
    (hM3 : FamilyRealization G hS (2483 / 10000))
    (hM5 : CoefficientDecrease G A hS (2483 / 10000))
    (hM6 : ChartIdentification G) : LQuant G A hS := by
  unfold LQuant
  letI := normedGroup hS G
  intro F hF hr
  exact comparison_at_of_components G A hS _ _ hM3 hM5 hM6 F hF hr hr

end Bolza.LocalMaxTop
