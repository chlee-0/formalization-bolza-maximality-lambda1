/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.CutMeshPlanarNormalChamberRadial

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.CutMeshPlanarNormalChamberShell

open Set Topology
open CutMeshPlanarNormalCapGauge CutMeshPlanarNormalChamberRadial

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

private theorem shell_radius (U : CenteredBody V) {ρ : ℝ}
    (hρ : 0 < ρ) (x : ↥(U.carrier \ interior (radialCap U ρ))) :
    gauge U.carrier x.val ∈ Icc ρ 1 :=
  ⟨le_of_not_gt fun h => x.property.2 ((mem_interior_radialCap_iff_gauge U hρ _).mpr h),
    (mem_body_iff_gauge U _).mp x.property.1⟩

private theorem shell_smul_gauge (U : CenteredBody V) {ρ : ℝ}
    (hρ : 0 < ρ) (t : ↥(Icc ρ 1)) (z : ↥(frontier U.carrier)) :
    gauge U.carrier (t.val • z.val) = t.val := by
  have ht := hρ.trans_le t.property.1
  have hz := (gauge_eq_one_iff_mem_frontier U.convex U.zero_nhds).mpr z.property
  rw [gauge_smul_of_nonneg ht.le, smul_eq_mul, hz, mul_one]

/-- Leave a smaller cap inside a chamber. The region between the two
frontiers is parametrized by the radius and the original frontier, so
every closed rim or band-end subarc keeps its endpoints. -/
theorem exists_chamber_shell_chart (U : CenteredBody V) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ H : (↥(Icc ρ 1) × ↥(frontier U.carrier)) ≃ₜ
        ↥(U.carrier \ interior (radialCap U ρ)),
      ∀ t z, (H (t, z)).val = t.val • z.val ∧
        ((H (t, z)).val ∈ frontier (radialCap U ρ) ↔ t.val = ρ) ∧
        ((H (t, z)).val ∈ frontier U.carrier ↔ t.val = 1) := by
  let A := ↥(Icc ρ 1) × ↥(frontier U.carrier)
  let B := ↥(U.carrier \ interior (radialCap U ρ))
  have hpos (x : B) : 0 < gauge U.carrier x.val := hρ.trans_le (shell_radius U hρ x).1
  have hn (x : B) : x.val ≠ 0 := by
    intro h
    have hp := hpos x
    rw [h, gauge_zero] at hp
    exact lt_irrefl 0 hp
  let f (p : A) : B := ⟨p.1.val • p.2.val, by
    have he := shell_smul_gauge U hρ p.1 p.2
    refine ⟨(mem_body_iff_gauge U _).mpr (he.trans_le p.1.property.2), fun hm => ?_⟩
    have hlt := (mem_interior_radialCap_iff_gauge U hρ _).mp hm
    rw [he] at hlt
    exact (not_lt_of_ge p.1.property.1) hlt⟩
  let g (x : B) : A :=
    (⟨gauge U.carrier x.val, shell_radius U hρ x⟩,
      ⟨direction U x.val, (gauge_eq_one_iff_mem_frontier U.convex U.zero_nhds).mp
        (gauge_direction U (hn x))⟩)
  have hprod : Continuous (fun p : A => p.1.val • p.2.val) :=
    (continuous_subtypeVal.comp continuous_fst).smul (continuous_subtypeVal.comp continuous_snd)
  have hfs : Continuous f := hprod.subtype_mk _
  have hg₁ : Continuous (fun x : B => (g x).1) :=
    ((continuous_gauge U.convex U.zero_nhds).comp continuous_subtypeVal).subtype_mk _
  have hg₂ : Continuous (fun x : B => (g x).2) := by
    have hc : Continuous (fun x : B => direction U x.val) := continuous_iff_continuousAt.mpr fun x =>
      (direction_continuousAt U (hn x)).comp continuous_subtypeVal.continuousAt
    exact hc.subtype_mk _
  let H : A ≃ₜ B :=
    ⟨⟨f, g, fun p => Prod.ext (Subtype.ext (shell_smul_gauge U hρ p.1 p.2)) (Subtype.ext
        (direction_smul_unit U ((gauge_eq_one_iff_mem_frontier U.convex U.zero_nhds).mpr p.2.property)
          (hρ.trans_le p.1.property.1))),
      fun x => Subtype.ext (radius_smul_direction U (hn x))⟩,
      hfs, hg₁.prodMk hg₂⟩
  refine ⟨H, fun t z => ⟨rfl, ?_, ?_⟩⟩
  · change t.val • z.val ∈ frontier (radialCap U ρ) ↔ t.val = ρ
    rw [frontier_radialCap U hρ]
    change gauge U.carrier (t.val • z.val) = ρ ↔ t.val = ρ
    rw [shell_smul_gauge U hρ t z]
  · change t.val • z.val ∈ frontier U.carrier ↔ t.val = 1
    rw [← gauge_eq_one_iff_mem_frontier U.convex U.zero_nhds, shell_smul_gauge U hρ t z]

end Bolza.CutMeshPlanarNormalChamberShell
