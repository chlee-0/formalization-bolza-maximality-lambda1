/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientBasic
import Mathlib.Data.Set.Finite.Lemmas

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientCrossing

open PaperSkeleton.Model Hyperelliptic HyperellipticQuotientBasic

variable {X : GenusTwo}

/-- The directed nearest-other-point condition retains every tied choice. -/
def Nearest (h : Hyperelliptic X) (x y : X.val.carrier) : Prop :=
  x ∈ fixedPoints h ∧ y ∈ fixedPoints h ∧ y ≠ x ∧
    ∀ z ∈ fixedPoints h, z ≠ x → intrinsicEDist X.val x y ≤ intrinsicEDist X.val x z

theorem exists_nearest (h : Hyperelliptic X) {x : X.val.carrier} (hx : x ∈ fixedPoints h) :
    ∃ y, Nearest h x y := by
  have hother : (fixedPoints h \ {x}).Nonempty := by
    by_contra hnone
    have hsub : fixedPoints h ⊆ ({x} : Set X.val.carrier) := by
      intro y hy
      by_contra hne
      exact hnone ⟨y, hy, hne⟩
    have hle := Set.ncard_le_ncard hsub (Set.finite_singleton x)
    rw [fixedPoints_ncard, Set.ncard_singleton] at hle
    omega
  obtain ⟨y, hy, hmin⟩ := Set.exists_min_image (fixedPoints h \ {x})
    (intrinsicEDist X.val x) (fixedPoints_finite h).sdiff hother
  exact ⟨y, hx, hy.1, hy.2, fun z hz hzx => hmin z ⟨hz, hzx⟩⟩

theorem not_fixed_of_lt_nearest (h : Hyperelliptic X) {x y z : X.val.carrier}
    (hxy : Nearest h x y) (hz : z ≠ x)
    (hlt : intrinsicEDist X.val x z < intrinsicEDist X.val x y) :
    z ∉ fixedPoints h :=
  fun hfix => hlt.not_ge (hxy.2.2.2 z hfix hz)

/-- Replacing the tail after p by a tail no longer than the original one
forces equality in the triangle inequality if it ends at another fixed point. -/
theorem nearest_splice (h : Hyperelliptic X) {a b p z : X.val.carrier}
    (hab : Nearest h a b) (hz : z ∈ fixedPoints h) (hza : z ≠ a)
    (hp : intrinsicEDist X.val a b = intrinsicEDist X.val a p + intrinsicEDist X.val p b)
    (hle : intrinsicEDist X.val p z ≤ intrinsicEDist X.val p b) :
    intrinsicEDist X.val a z = intrinsicEDist X.val a p + intrinsicEDist X.val p z := by
  have htriangle : intrinsicEDist X.val a z ≤
      intrinsicEDist X.val a p + intrinsicEDist X.val p z :=
    (intrinsicPseudoMetric X.val).edist_triangle a p z
  refine le_antisymm htriangle ?_
  calc
    intrinsicEDist X.val a p + intrinsicEDist X.val p z ≤
        intrinsicEDist X.val a p + intrinsicEDist X.val p b := add_le_add le_rfl hle
    _ = intrinsicEDist X.val a b := hp.symm
    _ ≤ intrinsicEDist X.val a z := hab.2.2.2 z hz hza

/-- The two tail comparisons of Lemma 1.1. At an intersection p of the two
minimizing segments, one of the splices must itself be minimizing. -/
theorem crossing_forces_minimizing_splice (h : Hyperelliptic X)
    {a b c e p : X.val.carrier} (hab : Nearest h a b) (hce : Nearest h c e)
    (hbc : b ≠ c) (hea : e ≠ a)
    (hpab : intrinsicEDist X.val a b = intrinsicEDist X.val a p + intrinsicEDist X.val p b)
    (hpce : intrinsicEDist X.val c e = intrinsicEDist X.val c p + intrinsicEDist X.val p e) :
    intrinsicEDist X.val c b = intrinsicEDist X.val c p + intrinsicEDist X.val p b ∨
      intrinsicEDist X.val a e = intrinsicEDist X.val a p + intrinsicEDist X.val p e := by
  rcases le_total (intrinsicEDist X.val p b) (intrinsicEDist X.val p e) with hle | hle
  · exact Or.inl (nearest_splice h hce hab.2.1 hbc hpce hle)
  · exact Or.inr (nearest_splice h hab hce.2.1 hea hpab hle)

end Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientCrossing
