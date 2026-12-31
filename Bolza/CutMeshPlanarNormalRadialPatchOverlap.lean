/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.CutMeshPlanarNormalCapGauge

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.CutMeshPlanarNormalRadialPatchOverlap

open Set
open CutMeshPlanarNormalCapGauge

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- A closed family of radial segments over a marked frontier set. The
lower radius is zero in a filled chamber and positive in a cuff shell. -/
def radialPatch (a b : ℝ) (A : Set V) : Set V :=
  (fun z : ℝ × V => z.1 • z.2) '' (Icc a b ×ˢ A)

/-- Away from the cone vertex, the common part is the radial patch
over the common frontier points. -/
theorem radialPatch_inter_off_center (S : CenteredBody V)
    {a b : ℝ} (ha : 0 ≤ a) {A B : Set V}
    (hA : A ⊆ frontier S.carrier) (hB : B ⊆ frontier S.carrier) :
    (radialPatch a b A ∩ radialPatch a b B) \ {0} = radialPatch a b (A ∩ B) \ {0} := by
  ext z
  constructor
  · rintro ⟨⟨⟨⟨r, x⟩, hx, rfl⟩, ⟨⟨t, y⟩, hy, he⟩⟩, hz⟩
    change t • y = r • x at he
    have hr : r ≠ 0 := by
      intro hr
      apply hz
      change r • x = 0
      rw [hr, zero_smul]
    have hg (s : ℝ) (hs : 0 ≤ s) (w : V) (hw : w ∈ frontier S.carrier) :
        gauge S.carrier (s • w) = s := by
      rw [gauge_smul_of_nonneg hs, smul_eq_mul,
        (gauge_eq_one_iff_mem_frontier S.convex S.zero_nhds).mpr hw, mul_one]
    have ht : t = r := (hg t (ha.trans hy.1.1) y (hB hy.2)).symm.trans
      ((congrArg (gauge S.carrier) he).trans (hg r (ha.trans hx.1.1) x (hA hx.2)))
    subst t
    have hxy := congrArg (fun w : V => r⁻¹ • w) he
    change r⁻¹ • (r • y) = r⁻¹ • (r • x) at hxy
    simp only [smul_smul, inv_mul_cancel₀ hr, one_smul] at hxy
    exact ⟨⟨(r, x), ⟨hx.1, hx.2, hxy ▸ hy.2⟩, rfl⟩, hz⟩
  · rintro ⟨⟨⟨r, x⟩, hx, rfl⟩, hz⟩
    exact ⟨⟨⟨(r, x), ⟨hx.1, hx.2.1⟩, rfl⟩, ⟨(r, x), ⟨hx.1, hx.2.2⟩, rfl⟩⟩, hz⟩

/-- When the shell has positive inner radius, all patch intersections
are exactly the products over the shared frontier points. -/
theorem radialShellPatch_inter (S : CenteredBody V) {a b : ℝ} (ha : 0 < a)
    {A B : Set V} (hA : A ⊆ frontier S.carrier) (hB : B ⊆ frontier S.carrier) :
    radialPatch a b A ∩ radialPatch a b B = radialPatch a b (A ∩ B) := by
  have h (U : Set V) (hU : U ⊆ frontier S.carrier) : (0 : V) ∉ radialPatch a b U := by
    rintro ⟨⟨r, x⟩, h, he⟩
    have hr := ha.trans_le h.1.1
    have hg : gauge S.carrier (r • x) = r := by
      rw [gauge_smul_of_nonneg hr.le, smul_eq_mul,
        (gauge_eq_one_iff_mem_frontier S.convex S.zero_nhds).mpr (hU h.2), mul_one]
    change r • x = 0 at he
    rw [he, gauge_zero] at hg
    exact hr.ne' hg.symm
  have hoff (U : Set V) (hU : (0 : V) ∉ U) : U \ ({0} : Set V) = U := by
    ext z
    exact ⟨fun hz => hz.1, fun hz => ⟨hz, fun he => hU ((mem_singleton_iff.mp he) ▸ hz)⟩⟩
  have h₁ := hoff (radialPatch a b A ∩ radialPatch a b B) (fun hz => h A hA hz.1)
  have h₂ := hoff (radialPatch a b (A ∩ B)) (h _ (inter_subset_left.trans hA))
  simpa only [h₁, h₂] using radialPatch_inter_off_center S (b := b) ha.le hA hB

end Bolza.CutMeshPlanarNormalRadialPatchOverlap
