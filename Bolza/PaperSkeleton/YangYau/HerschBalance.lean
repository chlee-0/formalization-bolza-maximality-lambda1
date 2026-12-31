/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.YangYau.HerschBase
public import TauCeti.Analysis.InnerProductSpace.Sphere.Hersch.Balancing
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.YangYau.HerschBalance

open Filter MeasureTheory Metric Set
open PaperSkeleton.Model (Surface)
open HerschBase (AmbientSpace UnitSphere coordinate)

/-- Hersch balancing for a supplied continuous sphere map with null point fibres,
using the volume of the installed hyperbolic metric. -/
theorem exists_balance_of_null_fibres (X : Surface) (Φ : X.carrier → UnitSphere)
    (hΦ : Continuous Φ) (hnull : ∀ p : UnitSphere, Model.volume X (Φ ⁻¹' {p}) = 0) :
    ∃ (a : AmbientSpace) (ha : ‖a‖ < 1),
      (∫ x, (TauCeti.herschHomeomorph ha (Φ x) : AmbientSpace) ∂(Model.volume X)) = 0 := by
  letI := HerschBase.finite_volume X
  let F : X.carrier → AmbientSpace := fun x => (Φ x : AmbientSpace)
  have hF : Continuous F := continuous_subtype_val.comp hΦ
  have hFnull (v : AmbientSpace) (hv : v ∈ sphere (0 : AmbientSpace) 1) :
      Model.volume X (F ⁻¹' {v}) = 0 := by
    let p : UnitSphere := ⟨v, hv⟩
    have hpre : F ⁻¹' {v} = Φ ⁻¹' {p} := by
      ext x
      simp only [mem_preimage, mem_singleton_iff]
      exact ⟨fun hx => Subtype.ext hx, fun hx => congrArg Subtype.val hx⟩
    rw [hpre]
    exact hnull p
  obtain ⟨a, ha, hmean⟩ := TauCeti.exists_integral_herschMap_eq_zero
    (μ := Model.volume X) (Φ := F) hF.aestronglyMeasurable
    (Eventually.of_forall fun x => (Φ x).property) hFnull
  exact ⟨a, mem_ball_zero_iff.mp ha, by
    simpa only [TauCeti.coe_herschHomeomorph, F] using hmean⟩

/-- A vanishing vector barycentre gives a vanishing integral for each coordinate. -/
theorem coordinate_integral_zero (X : Surface) (G : X.carrier → UnitSphere)
    (hG : Continuous G) (hmean : (∫ x, (G x : AmbientSpace) ∂(Model.volume X)) = 0)
    (i : Fin 3) : (∫ x, coordinate i (G x) ∂(Model.volume X)) = 0 := by
  letI := HerschBase.finite_volume X
  let L : AmbientSpace →L[ℝ] ℝ := EuclideanSpace.proj i
  have hcont : Continuous (fun x => (G x : AmbientSpace)) := continuous_subtype_val.comp hG
  have hint : Integrable (fun x => (G x : AmbientSpace)) (Model.volume X) :=
    hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  change (∫ x, L (G x : AmbientSpace) ∂(Model.volume X)) = 0
  rw [L.integral_comp_comm hint, hmean, map_zero]

end Bolza.PaperSkeleton.YangYau.HerschBalance
