/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.TorusTwoHoledGeomCutCapFlux
import Bolza.TorusTwoHoledCutCycleTransport
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.TorusTwoHoledGeomCutCapSigns

open scoped BigOperators
open Set PaperSkeleton.BersDraft.CutMeshBase
open TorusTwoHoledCutCappedParity TorusTwoHoledCutOrientedSlots TorusTwoHoledCutCycleTransport
open TorusTwoHoledGeomCutCapDarts TorusTwoHoledGeomCutCapFlux

variable {v e f b : ℕ} {M : SurfaceMesh v e f b}

/-- The triangle direction is positive when it follows the marked boundary
cycle from slot `i` to slot `i+1`. -/
def bankSign (O : OrientedSlots M) (w : CapSides M) : ℤ :=
  if tail O (bankDart O w) = (M.cycle w.1).vertex w.2 then 1 else -1

theorem directed_bank_ends (O : OrientedSlots M) (w : CapSides M) :
    (tail O (bankDart O w), head O (bankDart O w)) =
      if bankSign O w = 1 then ((M.cycle w.1).vertex w.2, (M.cycle w.1).vertex (w.2 + 1))
      else ((M.cycle w.1).vertex (w.2 + 1), (M.cycle w.1).vertex w.2) := by
  have hp : M.ends (rimDart O w).1 = s(tail O (bankDart O w), head O (bankDart O w)) :=
    dart_ends O (bankDart O w)
  rw [rimDart_edge, cap_edge_ends] at hp
  by_cases ht : tail O (bankDart O w) = (M.cycle w.1).vertex w.2
  · have hs : bankSign O w = 1 := if_pos ht
    rw [if_pos hs]
    obtain h | h := Sym2.eq_iff.mp hp.symm
    · exact Prod.ext ht h.2
    · exact Prod.ext ht (h.2.trans (ht.symm.trans h.1))
  · have hs : bankSign O w = -1 := if_neg ht
    have hne : (-1 : ℤ) ≠ 1 := by omega
    rw [hs, if_neg hne]
    obtain h | h := Sym2.eq_iff.mp hp.symm
    · exact (ht h.1).elim
    · exact Prod.ext h.1 h.2

private theorem flow_as_signed_difference (O : OrientedSlots M) (u : Fin v → ℤ) (w : CapSides M) :
    u (head O (bankDart O w)) - u (tail O (bankDart O w)) =
      bankSign O w * (u ((M.cycle w.1).vertex (w.2 + 1)) - u ((M.cycle w.1).vertex w.2)) := by
  have h := directed_bank_ends O w
  by_cases ht : tail O (bankDart O w) = (M.cycle w.1).vertex w.2
  · have hs : bankSign O w = 1 := if_pos ht
    rw [if_pos hs] at h
    have hhead : head O (bankDart O w) = (M.cycle w.1).vertex (w.2 + 1) := congrArg Prod.snd h
    rw [hhead, ht, hs, one_mul]
  · have hs : bankSign O w = -1 := if_neg ht
    have hne : (-1 : ℤ) ≠ 1 := by omega
    rw [hs, if_neg hne] at h
    have htail : tail O (bankDart O w) = (M.cycle w.1).vertex (w.2 + 1) := congrArg Prod.fst h
    have hhead : head O (bankDart O w) = (M.cycle w.1).vertex w.2 := congrArg Prod.snd h
    rw [hs, htail, hhead]
    ring

private theorem one_rim_balance (O : OrientedSlots M)
    (hrev : ∀ p : Fin e × Bool, p.1 ∉ M.boundaryEdges → tail O (edgeReversal e p) = head O p)
    (q : Fin b) (j : Fin ((M.cycle q).length + 1)) :
    (∑ i : Fin ((M.cycle q).length + 1), bankSign O ⟨q,i⟩ *
      ((if i + 1 = j then 1 else 0) - (if i = j then 1 else 0))) = 0 := by
  let u (x : Fin v) : ℤ := if x = (M.cycle q).vertex j then 1 else 0
  have h := cap_flow_balance O u hrev
  simp only [flow_as_signed_difference, Fintype.sum_sigma] at h
  have hsingle : (∑ k : Fin b, ∑ i : Fin ((M.cycle k).length + 1), bankSign O ⟨k,i⟩ *
      (u ((M.cycle k).vertex (i + 1)) - u ((M.cycle k).vertex i))) =
      ∑ i : Fin ((M.cycle q).length + 1), bankSign O ⟨q,i⟩ *
        (u ((M.cycle q).vertex (i + 1)) - u ((M.cycle q).vertex i)) := by
    apply Finset.sum_eq_single q
    · intro k _ hk
      apply Finset.sum_eq_zero
      intro i _
      have hn (s : Fin ((M.cycle k).length + 1)) : (M.cycle k).vertex s ≠ (M.cycle q).vertex j :=
        fun he => disjoint_left.mp (M.cycleVertices hk) (mem_range_self s) ⟨j, he.symm⟩
      simp only [u, if_neg (hn (i + 1)), if_neg (hn i), sub_self, mul_zero]
    · simp
  rw [hsingle] at h
  have hu (i : Fin ((M.cycle q).length + 1)) : u ((M.cycle q).vertex i) = if i = j then 1 else 0 := by
    simp only [u, (M.cycle q).vertex_injective.eq_iff]
  simpa only [hu] using h

private theorem sum_at_next {n : ℕ} [NeZero n] (s : Fin n → ℤ) (j : Fin n) :
    (∑ i, s i * (if i + 1 = j then 1 else 0)) = s (j - 1) := by
  rw [Finset.sum_eq_single (j - 1)]
  · simp
  · intro i _ hi
    have hn : i + 1 ≠ j := by
      intro h
      exact hi (by simpa only [add_sub_cancel_right] using congrArg (fun k : Fin n => k - 1) h)
    rw [if_neg hn, mul_zero]
  · simp

private theorem sum_at {n : ℕ} (s : Fin n → ℤ) (j : Fin n) :
    (∑ i, s i * (if i = j then 1 else 0)) = s j := by
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hi
    rw [if_neg hi, mul_zero]
  · simp

private theorem bankSign_step (O : OrientedSlots M)
    (hrev : ∀ p : Fin e × Bool, p.1 ∉ M.boundaryEdges → tail O (edgeReversal e p) = head O p)
    (q : Fin b) (i : Fin ((M.cycle q).length + 1)) :
    bankSign O ⟨q,i + 1⟩ = bankSign O ⟨q,i⟩ := by
  let s (j : Fin ((M.cycle q).length + 1)) := bankSign O ⟨q,j⟩
  have h := one_rim_balance O hrev q (i + 1)
  change (∑ j, s j * ((if j + 1 = i + 1 then 1 else 0) - (if j = i + 1 then 1 else 0))) = 0 at h
  simp only [mul_sub, Finset.sum_sub_distrib, sum_at_next, sum_at, add_sub_cancel_right] at h
  exact (sub_eq_zero.mp h).symm

/-- The orientations induced by the triangles agree around the whole
marked boundary cycle. The length-zero rim is a single slot. -/
theorem bankSign_constant (O : OrientedSlots M)
    (hrev : ∀ p : Fin e × Bool, p.1 ∉ M.boundaryEdges → tail O (edgeReversal e p) = head O p)
    (q : Fin b) (i j : Fin ((M.cycle q).length + 1)) :
    bankSign O ⟨q,i⟩ = bankSign O ⟨q,j⟩ := by
  let n := (M.cycle q).length + 1
  by_cases hn : 2 ≤ n
  · have hs : (finRotate n).supportFinset = Finset.univ := supportFinset_finRotate_of_le hn
    have hi : finRotate n i ≠ i :=
      Equiv.Perm.mem_supportFinset_iff.mp (by rw [hs]; exact Finset.mem_univ i)
    have hj : finRotate n j ≠ j :=
      Equiv.Perm.mem_supportFinset_iff.mp (by rw [hs]; exact Finset.mem_univ j)
    have hc := (isCycle_finRotate_of_le hn).sameCycle hi hj
    apply label_eq_of_sameCycle (label := fun k => bankSign O ⟨q,k⟩) ?_ hc
    intro k
    rw [finRotate_apply]
    exact bankSign_step O hrev q k
  · have h₁ := i.isLt
    have h₂ := j.isLt
    have he : i = j := Fin.ext (by dsimp only [n] at hn; omega)
    rw [he]

end Bolza.TorusTwoHoledGeomCutCapSigns
