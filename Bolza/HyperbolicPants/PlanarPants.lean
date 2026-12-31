/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.Theta

@[expose] public section
noncomputable section

namespace Bolza.HyperbolicPants.PlanarPants
open Set
open ThinPartFermi (Plane)
open PaperSkeleton.Theta (pantsRegion)

/-- The upper piece of the fixed planar model, including its seam intervals. -/
def upper : Set Plane := {p ∈ pantsRegion | 0 ≤ p.2}

/-- The three common intervals, ordered from left to right. -/
def axisSeam (i : Fin 3) : Set Plane :=
  (if i = 0 then Icc (-3 : ℝ) (-3 / 2)
    else if i = 1 then Icc (-1 / 2 : ℝ) (1 / 2)
    else Icc (3 / 2 : ℝ) 3) ×ˢ {0}

theorem axis_mem (x : ℝ) :
    (x, 0) ∈ pantsRegion ↔
      x ∈ Icc (-3 : ℝ) (-3 / 2) ∨ x ∈ Icc (-1 / 2 : ℝ) (1 / 2) ∨
        x ∈ Icc (3 / 2 : ℝ) 3 := by
  change ‖(x, (0 : ℝ))‖ ≤ 3 ∧
    (1 / 2 : ℝ) ≤ ‖(x, (0 : ℝ)) - (1, 0)‖ ∧
    (1 / 2 : ℝ) ≤ ‖(x, (0 : ℝ)) - (-1, 0)‖ ↔ _
  have habs (t : ℝ) : max |t| 0 = |t| := max_eq_left (abs_nonneg t)
  simp only [Prod.norm_def, Prod.fst_sub, Prod.snd_sub, sub_zero, Real.norm_eq_abs, abs_zero,
    habs, mem_Icc, abs_le, le_abs']
  constructor
  · rintro ⟨⟨hl, hr⟩, h₁, h₂⟩
    rcases h₁ with h₁ | h₁ <;> rcases h₂ with h₂ | h₂
    · left
      exact ⟨hl, by linarith⟩
    · right; left
      constructor <;> linarith
    · exfalso
      linarith
    · right; right
      exact ⟨by linarith, hr⟩
  · rintro (⟨hl, hr⟩ | ⟨hl, hr⟩ | ⟨hl, hr⟩)
    · exact ⟨⟨hl, by linarith⟩, Or.inl (by linarith), Or.inl (by linarith)⟩
    · exact ⟨⟨by linarith, by linarith⟩, Or.inl (by linarith), Or.inr (by linarith)⟩
    · exact ⟨⟨by linarith, hr⟩, Or.inr (by linarith), Or.inr (by linarith)⟩

/-- The real-axis part of the upper piece is exactly the union of the labelled seams. -/
theorem mem_axis_iff (p : upper) :
    p.val.2 = 0 ↔ ∃ i : Fin 3, p.val ∈ axisSeam i := by
  rcases p with ⟨⟨x, y⟩, hp⟩
  change y = 0 ↔ ∃ i : Fin 3, (x, y) ∈ axisSeam i
  constructor
  · rintro rfl
    rcases (axis_mem x).mp hp.1 with h | h | h
    · exact ⟨0, by simpa [axisSeam] using h⟩
    · exact ⟨1, by simpa [axisSeam] using h⟩
    · exact ⟨2, by simpa [axisSeam] using h⟩
  · rintro ⟨i, hi⟩
    exact mem_singleton_iff.mp hi.2

private def reflect (p : Plane) : Plane := (p.1, -p.2)

private theorem reflect_mem_iff (p : Plane) : reflect p ∈ pantsRegion ↔ p ∈ pantsRegion := by
  rcases p with ⟨x, y⟩
  simp [reflect, pantsRegion, Prod.norm_def, Real.norm_eq_abs]

/-- Inclusion of the upper piece into the planar pants. -/
def upperIn (p : upper) : pantsRegion := ⟨p.val, p.property.1⟩

/-- Reflection sends the upper piece to the lower piece of the planar pants. -/
@[no_expose] def lowerIn (p : upper) : pantsRegion :=
  ⟨reflect p.val, (reflect_mem_iff p.val).mpr p.property.1⟩

theorem upperIn_continuous : Continuous upperIn :=
  continuous_subtypeVal.subtype_mk _

theorem lowerIn_continuous : Continuous lowerIn := by
  have hv : Continuous (fun p : upper => p.val) := continuous_subtypeVal
  exact (hv.fst.prodMk hv.snd.neg).subtype_mk _

theorem upperIn_injective : Function.Injective upperIn := by
  intro p q h
  have he := congrArg (fun z : pantsRegion => z.val) h
  exact Subtype.ext he

theorem lowerIn_injective : Function.Injective lowerIn := by
  intro p q h
  have h' : reflect p.val = reflect q.val := congrArg (fun z : pantsRegion => z.val) h
  have hx := congrArg (fun z : Plane => z.1) h'
  have hy := congrArg (fun z : Plane => z.2) h'
  change -p.val.2 = -q.val.2 at hy
  exact Subtype.ext (Prod.ext hx (neg_injective hy))

theorem upper_eq_lower_iff (p q : upper) :
    upperIn p = lowerIn q ↔ p = q ∧ p.val.2 = 0 := by
  constructor
  · intro h
    have he : p.val = reflect q.val := congrArg (fun z : pantsRegion => z.val) h
    have hx := congrArg (fun z : Plane => z.1) he
    have hy : p.val.2 = -q.val.2 := congrArg (fun z : Plane => z.2) he
    have hp : 0 ≤ p.val.2 := p.property.2
    have hq : 0 ≤ q.val.2 := q.property.2
    exact ⟨Subtype.ext (Prod.ext hx (by linarith)), by linarith⟩
  · rintro ⟨hpq, h⟩
    subst q
    apply Subtype.ext
    refine Prod.ext rfl ?_
    change p.val.2 = -p.val.2
    rw [h, neg_zero]

theorem upper_lower_cover : range upperIn ∪ range lowerIn = univ := by
  apply eq_univ_of_forall
  intro p
  by_cases hp : 0 ≤ p.val.2
  · exact Or.inl ⟨⟨p.val, p.property, hp⟩, rfl⟩
  · let q : upper := ⟨reflect p.val, (reflect_mem_iff p.val).mpr p.property,
      neg_nonneg.mpr (le_of_not_ge hp)⟩
    exact Or.inr ⟨q, Subtype.ext (Prod.ext rfl (neg_neg _))⟩

end Bolza.HyperbolicPants.PlanarPants
