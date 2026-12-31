/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThinPartFermi
public import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.HighSystoleGeometryBetaRectangularCut

open Set
open ThinPartFermi (Plane)

/-- A rectangle with a row of closed rectangular holes removed.
The holes can have different heights. Their vertical intervals are
centered on the same horizontal line. -/
def rowDomain {ι : Type*} (l r B : ℝ) (a b h : ι → ℝ) : Set Plane :=
  (Ioo l r ×ˢ Ioo (-B) B) \ ⋃ i, Icc (a i) (b i) ×ˢ Icc (-(h i)) (h i)

private theorem vertical_step {ι : Type*} {l r B : ℝ} {a b h : ι → ℝ}
    {x y z : ℝ} (hx : x ∈ Ioo l r) (hy : y ∈ Ioo (-B) B) (hz : z ∈ Ioo (-B) B)
    (havoid : ∀ i, x ∈ Icc (a i) (b i) →
      (h i < y ∧ h i < z) ∨ (y < -(h i) ∧ z < -(h i))) :
    JoinedIn (rowDomain l r B a b h) (x, y) (x, z) := by
  let R := ({x} : Set ℝ) ×ˢ uIcc y z
  have hR : Convex ℝ R :=
    (convex_singleton x).prod (convex_Icc _ _)
  have hyn : (x, y) ∈ R := ⟨rfl, left_mem_uIcc⟩
  have hzn : (x, z) ∈ R := ⟨rfl, right_mem_uIcc⟩
  apply ((hR.isPathConnected ⟨_, hyn⟩).joinedIn _ hyn _ hzn).mono
  rintro ⟨v, t⟩ ⟨hv, ht⟩
  have he : v = x := mem_singleton_iff.mp hv
  subst v
  refine ⟨⟨hx, (lt_min hy.1 hz.1).trans_le ht.1, ht.2.trans_lt (max_lt hy.2 hz.2)⟩, ?_⟩
  intro hbad
  obtain ⟨i, hxi, hti⟩ := mem_iUnion.mp hbad
  rcases havoid i hxi with ha | ha
  · exact (not_le_of_gt ((lt_min ha.1 ha.2).trans_le ht.1)) hti.2
  · exact (not_le_of_gt (ht.2.trans_lt (max_lt ha.1 ha.2))) hti.1

private theorem horizontal_step {ι : Type*} {l r B : ℝ} {a b h : ι → ℝ}
    {x z t : ℝ} (hx : x ∈ Ioo l r) (hz : z ∈ Ioo l r) (ht : t ∈ Ioo (-B) B)
    (hoff : ∀ i, t ∉ Icc (-(h i)) (h i)) :
    JoinedIn (rowDomain l r B a b h) (x, t) (z, t) := by
  let R := Ioo l r ×ˢ ({t} : Set ℝ)
  have hR : Convex ℝ R := (convex_Ioo l r).prod (convex_singleton t)
  have hxn : (x, t) ∈ R := ⟨hx, rfl⟩
  have hzn : (z, t) ∈ R := ⟨hz, rfl⟩
  apply ((hR.isPathConnected ⟨_, hxn⟩).joinedIn _ hxn _ hzn).mono
  rintro ⟨u, v⟩ ⟨hu, hv⟩
  have he : v = t := mem_singleton_iff.mp hv
  subst v
  refine ⟨⟨hu, ht⟩, ?_⟩
  intro hbad
  obtain ⟨i, _, hvi⟩ := mem_iUnion.mp hbad
  exact hoff i hvi

private theorem left_corridor {ι : Type*} {l r B : ℝ} {a b h : ι → ℝ}
    {x y z : ℝ} (hx : x ∈ Ioo l r) (hy : y ∈ Ioo (-B) B) (hz : z ∈ Ioo (-B) B)
    (hoff : ∀ i, x ∉ Icc (a i) (b i)) :
    JoinedIn (rowDomain l r B a b h) (x, y) (x, z) :=
  vertical_step hx hy hz (fun i hi => (hoff i hi).elim)

/-- A top corridor, a bottom corridor, and one free vertical segment
connect the complement of the rectangular obstacles. -/
theorem rowDomain_pathConnected {ι : Type*} (l r B : ℝ) (a b h : ι → ℝ)
    {x₀ top : ℝ} (hx₀ : x₀ ∈ Ioo l r) (hgap : ∀ i, x₀ ∉ Icc (a i) (b i))
    (htop : 0 < top) (htopB : top < B) (hh : ∀ i, 0 ≤ h i ∧ h i < top) :
    IsPathConnected (rowDomain l r B a b h) := by
  have ht : top ∈ Ioo (-B) B := ⟨by linarith, htopB⟩
  have hb : -top ∈ Ioo (-B) B := ⟨by linarith, by linarith⟩
  have hout : ∀ i, top ∉ Icc (-(h i)) (h i) := fun i hi => (hh i).2.not_ge hi.2
  have hout' : ∀ i, -top ∉ Icc (-(h i)) (h i) :=
    fun i hi => (neg_lt_neg (hh i).2).not_ge hi.1
  have hm : (x₀, top) ∈ rowDomain l r B a b h := by
    refine ⟨⟨hx₀, ht⟩, ?_⟩
    intro hbad
    obtain ⟨i, hi, _⟩ := mem_iUnion.mp hbad
    exact hgap i hi
  refine ⟨(x₀, top), hm, ?_⟩
  rintro ⟨x, y⟩ hy
  have hx : x ∈ Ioo l r := hy.1.1
  have hy' : y ∈ Ioo (-B) B := hy.1.2
  have hne (i : ι) (hi : x ∈ Icc (a i) (b i)) : y ∉ Icc (-(h i)) (h i) :=
    fun ht' => hy.2 (mem_iUnion.mpr ⟨i, hi, ht'⟩)
  by_cases hsign : 0 ≤ y
  · have hj := vertical_step hx hy' ht (a := a) (b := b) (h := h)
      (fun i hi => Or.inl ⟨lt_of_not_ge (fun hle => hne i hi ⟨by linarith only [hsign, (hh i).1], hle⟩),
        (hh i).2⟩)
    exact (hj.trans (horizontal_step hx hx₀ ht hout)).symm
  · have hj := vertical_step hx hy' hb (a := a) (b := b) (h := h)
      (fun i hi => Or.inr ⟨lt_of_not_ge (fun hle => hne i hi ⟨hle,
        (lt_of_not_ge hsign).le.trans (hh i).1⟩), neg_lt_neg (hh i).2⟩)
    exact ((hj.trans (horizontal_step hx hx₀ hb hout')).trans
      (left_corridor hx₀ hb ht hgap)).symm

end Bolza.PaperSkeleton.BersDraft.HighSystoleGeometryBetaRectangularCut
