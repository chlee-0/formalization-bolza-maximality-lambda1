/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.CutMeshPlanarNormalChamberAngle
public import Bolza.CutMeshPlanarNormalChamberRadiusChart
public import Bolza.CutMeshPlanarNormalCuffAngularLength

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.CutMeshPlanarNormalCuffChamberPatch

open Set
open PeakMarkedChart.AnnularSlit (angle angle_eq_iff angle_surjective)
open CutMeshPlanarNormalCapGauge CutMeshPlanarNormalChamberRadial
open CutMeshPlanarNormalChamberAngle CutMeshPlanarNormalChamberShell
open CutMeshPlanarNormalChamberRadiusChart CutMeshPlanarNormalCuffAngularLength

/-- The rectangular source chart of a cuff chamber. Its outer
angular coordinate is preserved for the existing band attachment.
At the inner radius it has just the fibres of the inner cuff map. -/
theorem exists_cuff_chamber_patch (U : CenteredBody ℂ) {ρ : ℝ}
    (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1) (A : UnitAddCircle ≃ₜ ↥(frontier U.carrier))
    (g : unitInterval → unitInterval) (hg : Continuous g) (hm : Monotone g)
    (g₀ : g 0 = 0) (g₁ : g 1 = 1) :
    ∃ F : unitInterval × unitInterval → ℂ, Continuous F ∧
      range F = U.carrier \ interior (radialCap U ρ) ∧
      (∀ x, F (1, x) = (A (angle x)).val) ∧
      (∀ x, F (0, x) = ρ • (A (angle (g x))).val) ∧
      (∀ t x, F (t, x) ∈ frontier U.carrier ↔ t = 1) ∧
      (∀ t x, F (t, x) ∈ frontier (radialCap U ρ) ↔ t = 0) ∧
      ∀ t s x y, F (t, x) = F (s, y) ↔ t = s ∧
        ((t = 0 ∧ angle (g x) = angle (g y)) ∨ (t ≠ 0 ∧ angle x = angle y)) := by
  obtain ⟨D, hD⟩ := exists_chamber_shell_chart U hρ₀
  let G (z : unitInterval × unitInterval) :=
    (chamberRadius hρ₁.le z.1, A (angle (chamberAngle g z.1 z.2)))
  let F (z : unitInterval × unitInterval) := (D (G z)).val
  have hG : Continuous G := ((chamberRadius_continuous hρ₁.le).comp continuous_fst).prodMk
    (A.continuous.comp (chamber_angle_projection_continuous.comp (chamberAngle_continuous g hg)))
  have hS : Function.Surjective G := by
    rintro ⟨r, w⟩
    obtain ⟨t, ht⟩ := chamberRadius_surjective hρ₁ r
    obtain ⟨z, hz⟩ := A.surjective w
    obtain ⟨u, hu⟩ := angle_surjective z
    obtain ⟨x, hx⟩ := chamberAngle_surjective g hg g₀ g₁ t u
    refine ⟨(t, x), Prod.ext ht ?_⟩
    change A (angle (chamberAngle g t x)) = w
    rw [hx, hu, hz]
  have hFormula (t x : unitInterval) :
      F (t, x) = (chamberRadius hρ₁.le t).val • (A (angle (chamberAngle g t x))).val :=
    (hD _ _).1
  refine ⟨F, continuous_subtypeVal.comp (D.continuous.comp hG), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext z
    constructor
    · rintro ⟨x, rfl⟩
      exact (D (G x)).property
    · intro hz
      obtain ⟨x, hx⟩ := hS (D.symm ⟨z, hz⟩)
      exact ⟨x, (congrArg (fun v => (D v).val) hx).trans
        (congrArg Subtype.val (D.apply_symm_apply ⟨z, hz⟩))⟩
  · intro x
    rw [hFormula, chamberAngle_at_outer,
      (chamberRadius_outer_iff hρ₁ 1).mpr rfl, one_smul]
  · intro x
    rw [hFormula, chamberAngle_at_inner, (chamberRadius_inner_iff hρ₁ 0).mpr rfl]
  · intro t x
    exact (hD _ _).2.2.trans (chamberRadius_outer_iff hρ₁ t)
  · intro t x
    exact (hD _ _).2.1.trans (chamberRadius_inner_iff hρ₁ t)
  · intro t s x y
    have hSame : F (t, x) = F (s, y) ↔ G (t, x) = G (s, y) :=
      (Subtype.val_injective.comp D.injective).eq_iff
    have hAngle (ht : t = s) :
        (angle (chamberAngle g t x) = angle (chamberAngle g s y)) ↔
          ((t = 0 ∧ angle (g x) = angle (g y)) ∨ (t ≠ 0 ∧ angle x = angle y)) := by
      subst s
      by_cases h : t = 0
      · subst t
        simp [chamberAngle_at_inner]
      · have hpos := chamberAngle_positive_fibre g hm g₀ g₁ t h x y
        exact ⟨fun he => Or.inr ⟨h, hpos.mp he⟩,
          fun he => hpos.mpr (he.elim (fun hz => (h hz.1).elim) And.right)⟩
    rw [hSame]
    constructor
    · intro h
      have hr := congrArg (fun z : ↥(Icc ρ 1) × ↥(frontier U.carrier) => z.1) h
      have hv := congrArg (fun z : ↥(Icc ρ 1) × ↥(frontier U.carrier) => z.2) h
      have he : t = s := chamberRadius_injective hρ₁ hr
      have ha : angle (chamberAngle g t x) = angle (chamberAngle g s y) := A.injective hv
      exact ⟨he, (hAngle he).mp ha⟩
    · rintro ⟨rfl, h⟩
      exact Prod.ext rfl (congrArg A ((hAngle rfl).mpr h))

/-- With cumulative cuff lengths, a nontrivial lifted angular interval
collapses at the cap exactly when it crosses no prescribed cuff arc,
apart from the period identification on the cap circle. -/
theorem cuff_chamber_inner_fibre {ι : Type*} [Fintype ι] [Nonempty ι]
    (a b : ι → unitInterval) (hab : ∀ i, a i < b i) {x y : unitInterval} (hxy : x < y) :
    angle (cuffAngle a b hab x) = angle (cuffAngle a b hab y) ↔
      (∀ i, b i ≤ x ∨ y ≤ a i) ∨ (cuffAngle a b hab x = 0 ∧ cuffAngle a b hab y = 1) := by
  rw [angle_eq_iff, cuffAngle_eq_iff a b hab hxy]
  have hn : ¬ (cuffAngle a b hab x = 1 ∧ cuffAngle a b hab y = 0) := by
    rintro ⟨hx, hy⟩
    have h := cuffAngle_monotone a b hab hxy.le
    rw [hx, hy] at h
    have hz : (0 : unitInterval) < 1 := by
      change (0 : ℝ) < 1
      exact zero_lt_one
    exact (not_le_of_gt hz) h
  simp only [hn, or_false]

end Bolza.CutMeshPlanarNormalCuffChamberPatch
