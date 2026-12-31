/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.TorusTwoHoledCutCappedParity
import Mathlib.Data.Fintype.Sum

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.TorusTwoHoledCutOrbitCount

open Function
open TorusTwoHoledCutCappedParity (orbitCount)

variable {D : Type*} [Fintype D] [DecidableEq D]

private abbrev OrbitLabel (p : Equiv.Perm D) :=
  Function.fixedPoints p ⊕ ↥p.cycleFactorsFinset

private def orbitLabel (p : Equiv.Perm D) (x : D) : OrbitLabel p :=
  if h : p x = x then Sum.inl ⟨x, Function.mem_fixedPoints_iff.mpr h⟩
  else Sum.inr ⟨p.cycleOf x, Equiv.Perm.cycleOf_mem_cycleFactorsFinset_iff.mpr
    (Equiv.Perm.mem_support.mpr h)⟩

private theorem cycleOf_eq_iff (p : Equiv.Perm D) {x y : D} (hx : p x ≠ x) :
    p.cycleOf x = p.cycleOf y ↔ p.SameCycle x y := by
  refine ⟨?_, fun h => h.cycleOf_eq⟩
  intro he
  by_contra hn
  have h := congrArg (fun q : Equiv.Perm D => q x) he
  rw [Equiv.Perm.cycleOf_apply_self, Equiv.Perm.cycleOf_apply_of_not_sameCycle
    (fun h => hn h.symm)] at h
  exact hx h

private theorem orbitLabel_eq_iff (p : Equiv.Perm D) (x y : D) :
    orbitLabel p x = orbitLabel p y ↔ p.SameCycle x y := by
  by_cases hx : p x = x
  · by_cases hy : p y = y
    · rw [orbitLabel, orbitLabel, dif_pos hx, dif_pos hy]
      refine ⟨fun h => (congrArg Subtype.val (Sum.inl.inj h)).sameCycle p, ?_⟩
      intro h
      have he := h.eq_of_left hx
      exact congrArg Sum.inl (Subtype.ext he)
    · rw [orbitLabel, orbitLabel, dif_pos hx, dif_neg hy]
      constructor
      · intro h
        cases h
      · exact fun h => (hy (h.apply_eq_self_iff.mp hx)).elim
  · by_cases hy : p y = y
    · rw [orbitLabel, orbitLabel, dif_neg hx, dif_pos hy]
      constructor
      · intro h
        cases h
      · exact fun h => (hx (h.apply_eq_self_iff.mpr hy)).elim
    · rw [orbitLabel, orbitLabel, dif_neg hx, dif_neg hy]
      exact ⟨fun h => (cycleOf_eq_iff p hx).mp (congrArg Subtype.val (Sum.inr.inj h)),
        fun h => congrArg Sum.inr (Subtype.ext h.cycleOf_eq)⟩

private theorem orbitLabel_surjective (p : Equiv.Perm D) : Surjective (orbitLabel p) := by
  intro o
  cases o with
  | inl x =>
    have hx : p x.val = x.val := Function.mem_fixedPoints_iff.mp x.property
    refine ⟨x.val, ?_⟩
    rw [orbitLabel, dif_pos hx]
  | inr c =>
    obtain ⟨x, hx⟩ := (Equiv.Perm.mem_cycleFactorsFinset_iff.mp c.property).1.nonempty_support
    have hc := Equiv.Perm.cycle_is_cycleOf hx c.property
    have hne : p x ≠ x := by
      simpa only [hc, Equiv.Perm.mem_support, Equiv.Perm.cycleOf_apply_self] using hx
    refine ⟨x, ?_⟩
    rw [orbitLabel, dif_neg hne]
    exact congrArg Sum.inr (Subtype.ext hc.symm)

/-- A surjective label map with exactly the permutation cycles as its
fibres counts every orbit, including fixed-point orbits. -/
theorem orbitCount_eq_card {L : Type*} [Fintype L] (p : Equiv.Perm D)
    (label : D → L) (honto : Surjective label)
    (hfibre : ∀ x y, p.SameCycle x y ↔ label x = label y) :
    orbitCount p = Fintype.card L := by
  let select (l : L) := (honto l).choose
  have hselect (l : L) : label (select l) = l := (honto l).choose_spec
  let g (l : L) : OrbitLabel p := orbitLabel p (select l)
  have hinj : Injective g := by
    intro l m h
    have he := (hfibre _ _).mp ((orbitLabel_eq_iff _ _ _).mp h)
    simpa only [hselect] using he
  have hsurj : Surjective g := by
    intro o
    obtain ⟨x, rfl⟩ := orbitLabel_surjective p o
    refine ⟨label x, (orbitLabel_eq_iff _ _ _).mpr ?_⟩
    exact (hfibre _ _).mpr (hselect (label x))
  have hc := Fintype.card_congr (Equiv.ofBijective g ⟨hinj, hsurj⟩)
  simpa [OrbitLabel, orbitCount, Equiv.Perm.cycleType_def, add_comm] using hc.symm

end Bolza.TorusTwoHoledCutOrbitCount
