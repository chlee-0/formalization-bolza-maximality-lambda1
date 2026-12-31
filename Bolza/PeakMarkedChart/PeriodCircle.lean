/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PeakMarkedChart.AnnularSlit
public import Mathlib.Topology.Path

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PeakMarkedChart.PeriodCircle

open Set Topology Function
open scoped unitInterval

local instance periodOnePositive : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

variable {Y : Type*} [TopologicalSpace Y] {y : Y}

theorem path_factors (p : Path y y) :
    FactorsThrough p AnnularSlit.angle := by
  intro s t h
  rcases (AnnularSlit.angle_eq_iff s t).mp h with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · exact p.source.trans p.target.symm
  · exact p.target.trans p.source.symm

def angleMap : C(unitInterval, UnitAddCircle) :=
  ⟨AnnularSlit.angle, (AddCircle.continuous_mk' (1 : ℝ)).comp continuous_subtypeVal⟩

theorem angleMap_quotient : IsQuotientMap angleMap :=
  angleMap.continuous.isClosedMap.isQuotientMap angleMap.continuous AnnularSlit.angle_surjective

/-- Descend the chosen period to the circle, retaining its exact path parameter. -/
def period (p : Path y y) : C(UnitAddCircle, Y) :=
  IsQuotientMap.lift (f := angleMap) angleMap_quotient p.toContinuousMap (path_factors p)

theorem period_angle (p : Path y y) (t : unitInterval) :
    period p (AnnularSlit.angle t) = p t := by
  have h := IsQuotientMap.lift_comp (f := angleMap) angleMap_quotient
    p.toContinuousMap (path_factors p)
  exact congrArg (fun f : C(unitInterval, Y) => f t) h

theorem period_range (p : Path y y) : range (period p) = range p := by
  ext z
  constructor
  · rintro ⟨θ, rfl⟩
    obtain ⟨t, rfl⟩ := AnnularSlit.angle_surjective θ
    exact ⟨t, (period_angle p t).symm⟩
  · rintro ⟨t, rfl⟩
    exact ⟨AnnularSlit.angle t, period_angle p t⟩

/-- A period that is embedded before the last endpoint identifies exactly
the two ends. -/
theorem path_eq_iff (p : Path y y) (hp : InjOn p {t | (t : ℝ) < 1})
    (s t : unitInterval) : p s = p t ↔ AnnularSlit.angle s = AnnularSlit.angle t := by
  have hzero : (0 : unitInterval) ∈ {u : unitInterval | (u : ℝ) < 1} := by
    change (0 : ℝ) < 1
    exact zero_lt_one
  refine ⟨fun he => ?_, fun h => path_factors p h⟩
  apply (AnnularSlit.angle_eq_iff s t).mpr
  by_cases hs : s = 1
  · by_cases ht : t = 1
    · exact Or.inl (hs.trans ht.symm)
    · have ht' : (t : ℝ) < 1 := lt_of_le_of_ne t.property.2 (fun h => ht (Subtype.ext h))
      have h0 : p 0 = p t := p.source.trans (p.target.symm.trans ((congrArg p hs).symm.trans he))
      exact Or.inr (Or.inr ⟨hs, (hp hzero ht' h0).symm⟩)
  · have hs' : (s : ℝ) < 1 := lt_of_le_of_ne s.property.2 (fun h => hs (Subtype.ext h))
    by_cases ht : t = 1
    · have h0 : p s = p 0 := he.trans ((congrArg p ht).trans (p.target.trans p.source.symm))
      exact Or.inr (Or.inl ⟨hp hs' hzero h0, ht⟩)
    · have ht' : (t : ℝ) < 1 := lt_of_le_of_ne t.property.2 (fun h => ht (Subtype.ext h))
      exact Or.inl (hp hs' ht' he)

theorem period_injective (p : Path y y) (hp : InjOn p {t | (t : ℝ) < 1}) :
    Injective (period p) := by
  intro θ φ he
  obtain ⟨s, rfl⟩ := AnnularSlit.angle_surjective θ
  obtain ⟨t, rfl⟩ := AnnularSlit.angle_surjective φ
  rw [period_angle, period_angle] at he
  exact (path_eq_iff p hp s t).mp he

def periodHomeomorph [T2Space Y] (p : Path y y) (hp : InjOn p {t | (t : ℝ) < 1}) :
    UnitAddCircle ≃ₜ range p :=
  ((period p).continuous.isClosedEmbedding (period_injective p hp)).isEmbedding.toHomeomorph.trans
    (Homeomorph.setCongr (period_range p))

theorem periodHomeomorph_angle [T2Space Y] (p : Path y y) (hp : InjOn p {t | (t : ℝ) < 1})
    (t : unitInterval) : (periodHomeomorph p hp (AnnularSlit.angle t)).val = p t :=
  period_angle p t

end Bolza.PeakMarkedChart.PeriodCircle
