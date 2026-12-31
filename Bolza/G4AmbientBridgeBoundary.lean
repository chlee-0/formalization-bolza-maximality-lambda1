/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.G4AmbientBridgeLift
import Bolza.ThinPartFermiQuotient

@[expose] public section
set_option autoImplicit false

namespace Bolza.G4AmbientBridgeBoundary

open Set Bolza.PaperSkeleton
open Model Geodesics ClosedGeodesics ClosedGeodesicsAxis
open Straightening.Simplicity (reduce_period)
open Straightening.SimpleGeodesics (simpleGeodesic_axis_injective)
open Bolza.G4AmbientBridgeCylinder
open Bolza.ThinPartFermiQuotient (circle_eq_iff)

private theorem represented_angle (θ : UnitAddCircle) :
    ∃ s ∈ Ico (0 : ℝ) 1, (s : UnitAddCircle) = θ := by
  obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective θ
  obtain ⟨s, n, hs, ht⟩ := reduce_period 0 t
  exact ⟨s, by simpa only [zero_add] using hs, (circle_eq_iff _ _).mpr ⟨n, ht⟩⟩

/-- The original cuff is embedded on the core of its cyclic cylinder. -/
theorem core_injective {X : Surface} {g : X.group} (a : AxisData X g)
    (ξ : SimpleGeodesic X) (hξ : Represents X g ξ.path)
    (hlen : ξ.length = translationLength X g) :
    InjOn (cylinderProjection a) ({0} ×ˢ (univ : Set UnitAddCircle)) := by
  rintro ⟨r, θ⟩ hr ⟨s, φ⟩ hs he
  have hr₀ : r = 0 := hr.1
  have hs₀ : s = 0 := hs.1
  subst r
  subst s
  obtain ⟨u, hu, huθ⟩ := represented_angle θ
  obtain ⟨v, hv, hvφ⟩ := represented_angle φ
  have hθ : cylinderPoint a (axisLift a u) = (0, θ) := by rw [cylinderPoint_axis, huθ]
  have hφ : cylinderPoint a (axisLift a v) = (0, φ) := by rw [cylinderPoint_axis, hvφ]
  rw [← hθ, ← hφ, cylinderProjection_point, cylinderProjection_point] at he
  have h := simpleGeodesic_axis_injective ξ a hξ hlen hu hv he
  exact Prod.ext rfl (huθ.symm.trans ((congrArg (fun t : ℝ => (t : UnitAddCircle)) h).trans hvφ))

private theorem half_open_range {Y : Type*} [TopologicalSpace Y] {x : Y} (p : Path x x) :
    range p = p '' {t : unitInterval | (t : ℝ) < 1} := by
  apply Subset.antisymm
  · rintro _ ⟨t, rfl⟩
    by_cases he : t = 1
    · subst t
      have hzero : (0 : unitInterval) ∈ {u : unitInterval | (u : ℝ) < 1} := by
        change ((0 : unitInterval) : ℝ) < 1
        rw [Set.Icc.coe_zero]
        exact zero_lt_one
      exact ⟨0, hzero, p.source.trans p.target.symm⟩
    · have ht : (t : ℝ) < 1 := lt_of_le_of_ne t.property.2 (fun h => he (Subtype.ext h))
      exact ⟨t, ht, rfl⟩
  · rintro _ ⟨t, _, rfl⟩
    exact mem_range_self t

/-- The covering projection is injective along a lifted loop whose
original full period is embedded except for the identified endpoints. -/
theorem injective_on_lifted_trace {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z]
    {z : Y} {x : Z} (P : Path z z) (q : Path x x) {f : Y → Z}
    (hf : f ∘ P = q) (hq : InjOn q {t : unitInterval | (t : ℝ) < 1}) : InjOn f (range P) := by
  rw [half_open_range P]
  rintro _ ⟨s, hs, rfl⟩ _ ⟨t, ht, rfl⟩ he
  exact congrArg P (hq hs ht ((congrFun hf s).symm.trans (he.trans (congrFun hf t))))

end Bolza.G4AmbientBridgeBoundary
