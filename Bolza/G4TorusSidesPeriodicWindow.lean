/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.G4TorusSidesEmptyReturnSpan
import all Bolza.G4TorusSidesEmptyReturnSpan
import Bolza.PaperSkeleton.Straightening.Simplicity
import Mathlib.Tactic.Linarith

@[expose] public section
set_option autoImplicit false

namespace Bolza.G4TorusSidesPeriodicWindow

open Set
open G4TorusSidesEmptyReturnSpan (period_injOn)
open PaperSkeleton.Straightening.Simplicity (reduce_period)

/-- An arbitrary starting phase covers the range of a normalized
periodic map, including maps into higher universes. -/
theorem range_eq_half_open_period {Y : Type*} (p : ℝ → Y) (hp : Function.Periodic p 1)
    (a : ℝ) : range p = p '' Ico a (a + 1) := by
  refine Subset.antisymm ?_ (image_subset_range _ _)
  rintro _ ⟨t, rfl⟩
  obtain ⟨u, n, hu, rfl⟩ := reduce_period a t
  exact ⟨u, hu, by simpa only [zsmul_eq_mul, mul_one] using (hp.zsmul n u).symm⟩

/-- An open parameter interval around a point of a simple periodic
trace contains the whole trace in a sufficiently small native window. -/
theorem exists_native_period_window {Y : Type*} [TopologicalSpace Y] [T2Space Y]
    (p : ℝ → Y) (hc : Continuous p) (hper : Function.Periodic p 1)
    (hi : InjOn p (Ico (0 : ℝ) 1)) {J : Set ℝ} (hJ : IsOpen J)
    {r : ℝ} (hr : r ∈ J) :
    ∃ W : Set Y, IsOpen W ∧ p r ∈ W ∧ W ∩ range p ⊆ p '' J := by
  let a := r - 1 / 2
  let B := Icc a (a + 1) \ J
  have hB : IsCompact B := isCompact_Icc.inter_right hJ.isClosed_compl
  have hir : r ∈ Ico a (a + 1) := by
    change a ≤ r ∧ r < a + 1
    dsimp [a]
    constructor <;> linarith
  have hra : a ≠ r := by dsimp [a]; intro h; linarith
  have hai : a ∈ Ico a (a + 1) := ⟨le_rfl, by linarith⟩
  have hnot : p r ∉ p '' B := by
    rintro ⟨u, hu, he⟩
    by_cases htop : u = a + 1
    · have he' : p a = p r := (hper a).symm.trans ((congrArg p htop).symm.trans he)
      exact hra (period_injOn p hper hi a hai hir he')
    · have hui : u ∈ Ico a (a + 1) := ⟨hu.1.1, lt_of_le_of_ne hu.1.2 htop⟩
      exact hu.2 ((period_injOn p hper hi a hui hir he).symm ▸ hr)
  refine ⟨(p '' B)ᶜ, (hB.image hc).isClosed.isOpen_compl, hnot, ?_⟩
  intro y hy
  obtain ⟨t, ht, rfl⟩ := (range_eq_half_open_period p hper a).subset hy.2
  refine ⟨t, ?_, rfl⟩
  by_contra htJ
  exact hy.1 ⟨t, ⟨⟨ht.1, ht.2.le⟩, htJ⟩, rfl⟩

end Bolza.G4TorusSidesPeriodicWindow
