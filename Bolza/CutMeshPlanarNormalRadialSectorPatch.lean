/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.CutMeshPlanarNormalCapGauge
public import Mathlib.Topology.UnitInterval
import all Bolza.ThetaFamily.DoubleAtlasClosedSewing

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.CutMeshPlanarNormalRadialSectorPatch

open Set Topology
open CutMeshPlanarNormalCapGauge ThetaFamily.DoubleAtlasClosedSewing

/-- A triangle with one vertex at radius zero and a full interval as its
side at radius one. -/
abbrev RadialTriangle := {p : ℝ × ℝ // 0 ≤ p.2 ∧ p.2 ≤ p.1 ∧ p.1 ≤ 1}

def triangleParameter (t u : unitInterval) : RadialTriangle :=
  ⟨(t.val, t.val * u.val), mul_nonneg t.property.1 u.property.1,
    by
      change t.val * u.val ≤ t.val
      simpa only [mul_one] using mul_le_mul_of_nonneg_left u.property.2 t.property.1, t.property.2⟩

private theorem triangleParameter_surjective :
    Function.Surjective (fun p : unitInterval × unitInterval => triangleParameter p.1 p.2) := by
  intro p
  have h : 0 ≤ p.val.1 := p.property.1.trans p.property.2.1
  let t : unitInterval := ⟨p.val.1, h, p.property.2.2⟩
  by_cases hz : p.val.1 = 0
  · have hz' : p.val.2 = 0 := le_antisymm (p.property.2.1.trans hz.le) p.property.1
    refine ⟨(t, 0), Subtype.ext (Prod.ext rfl ?_)⟩
    change p.val.1 * 0 = p.val.2
    rw [mul_zero, hz']
  · have ht : 0 < p.val.1 := lt_of_le_of_ne h (Ne.symm hz)
    let u : unitInterval := ⟨p.val.2 / p.val.1, div_nonneg p.property.1 h,
      (div_le_one ht).mpr p.property.2.1⟩
    refine ⟨(t, u), Subtype.ext (Prod.ext rfl ?_)⟩
    change p.val.1 * (p.val.2 / p.val.1) = p.val.2
    rw [mul_comm, div_mul_cancel₀ _ hz]

private theorem triangleParameter_fibre (r s t u : unitInterval) :
    triangleParameter r u = triangleParameter s t ↔ r = s ∧ (r.val = 0 ∨ u = t) := by
  constructor
  · intro h
    have hrs : r = s := Subtype.ext (congrArg (fun x : RadialTriangle => x.val.1) h)
    subst s
    refine ⟨rfl, or_iff_not_imp_left.mpr fun hr => ?_⟩
    have hu : r.val * u.val = r.val * t.val := congrArg (fun x : RadialTriangle => x.val.2) h
    exact Subtype.ext (mul_left_cancel₀ hr hu)
  · rintro ⟨rfl, hr | rfl⟩
    · apply Subtype.ext
      refine Prod.ext rfl ?_
      change r.val * u.val = r.val * t.val
      rw [hr, zero_mul, zero_mul]
    · rfl

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

private theorem radial_arc_fibre (S : CenteredBody V) (a : unitInterval → ↥(frontier S.carrier))
    (ha : Function.Injective a) (r s t u : unitInterval) :
    r.val • (a u).val = s.val • (a t).val ↔ r = s ∧ (r.val = 0 ∨ u = t) := by
  have hg (v w : unitInterval) : gauge S.carrier (v.val • (a w).val) = v.val := by
    rw [gauge_smul_of_nonneg v.property.1, smul_eq_mul,
      (gauge_eq_one_iff_mem_frontier S.convex S.zero_nhds).mpr (a w).property, mul_one]
  constructor
  · intro h
    have hrs : r = s := Subtype.ext ((hg r u).symm.trans
      ((congrArg (gauge S.carrier) h).trans (hg s t)))
    subst s
    refine ⟨rfl, or_iff_not_imp_left.mpr fun hr => ?_⟩
    have he := congrArg (fun x : V => r.val⁻¹ • x) h
    change r.val⁻¹ • (r.val • (a u).val) = r.val⁻¹ • (r.val • (a t).val) at he
    simp only [smul_smul, inv_mul_cancel₀ hr, one_smul] at he
    exact ha (Subtype.ext he)
  · rintro ⟨rfl, hr | rfl⟩
    · rw [hr, zero_smul, zero_smul]
    · rfl

/-- The cone on one marked chamber-frontier arc is a triangular patch.
The equation retains the original arc parameter on its outer side and
the radius on both side segments. -/
theorem exists_radial_sector_chart (S : CenteredBody V) (a : unitInterval → ↥(frontier S.carrier))
    (ha : Continuous a) (hi : Function.Injective a) :
    let f := fun p : unitInterval × unitInterval => p.1.val • (a p.2).val
    ∃ H : RadialTriangle ≃ₜ ↥(range f), ∀ t u, (H (triangleParameter t u)).val = f (t, u) := by
  let f (p : unitInterval × unitInterval) := p.1.val • (a p.2).val
  let F (p : unitInterval × unitInterval) : ↥(range f) := ⟨f p, mem_range_self p⟩
  let Q (p : unitInterval × unitInterval) := triangleParameter p.1 p.2
  have hf : Continuous f := (continuous_subtypeVal.comp continuous_fst).smul
    (continuous_subtypeVal.comp (ha.comp continuous_snd))
  have hF : Continuous F := hf.subtype_mk _
  have hq₁ : Continuous (fun p : unitInterval × unitInterval => p.1.val) :=
    continuous_subtypeVal.comp continuous_fst
  have hq₂ : Continuous (fun p : unitInterval × unitInterval => p.2.val) :=
    continuous_subtypeVal.comp continuous_snd
  have hQ : Continuous Q := (hq₁.prodMk (hq₁.mul hq₂)).subtype_mk _
  have hFs : Function.Surjective F := fun y => by
    obtain ⟨p, hp⟩ := y.property
    exact ⟨p, Subtype.ext hp⟩
  have hfib (x y : unitInterval × unitInterval) : Q x = Q y ↔ F x = F y := by
    have he : F x = F y ↔ f x = f y := ⟨congrArg Subtype.val, fun h => Subtype.ext h⟩
    exact (triangleParameter_fibre x.1 y.1 y.2 x.2).trans
      ((radial_arc_fibre S a hi x.1 y.1 y.2 x.2).symm.trans he.symm)
  obtain ⟨H, hH⟩ := compare_maps (hQ.isClosedMap.isQuotientMap hQ triangleParameter_surjective)
    (hF.isClosedMap.isQuotientMap hF hFs) hfib
  exact ⟨H, fun t u => congrArg Subtype.val (hH (t, u))⟩

end Bolza.CutMeshPlanarNormalRadialSectorPatch
