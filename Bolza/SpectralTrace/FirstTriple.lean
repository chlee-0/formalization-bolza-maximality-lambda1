/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.SpectralTrace.SmallRepresentation
import Mathlib.Analysis.InnerProductSpace.l2Space

/-! The first eigenspace from one small stable subspace. The sixth slot is above `L`, stable lines and planes are excluded in `(0, L]`,
and a nonzero stable subspace of dimension at most three occurs at one slot at or below `L`. Then it is the first eigenspace, and its
dimension is three. The dimension of the subspace and the value of the slot are conclusions, not premises. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.SpectralTrace.FirstTriple

open Module SmallRepresentation
open scoped InnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- A vector with coefficients only in a finite set of slots is in the span of these slots. -/
theorem mem_span_of_coefficients (b : HilbertBasis ℕ ℝ V) (s : Finset ℕ) {v : V} (h : ∀ n ∉ s, ⟪b n, v⟫_ℝ = 0) :
    v ∈ Submodule.span ℝ (b '' s) := by
  have h1 := b.hasSum_repr v
  have h2 : HasSum (fun n => b.repr v n • b n) (∑ n ∈ s, b.repr v n • b n) :=
    hasSum_sum_of_ne_finset_zero fun n hn => by rw [b.repr_apply_apply, h n hn, zero_smul]
  rw [h1.unique h2]
  exact Submodule.sum_mem _ fun n hn => Submodule.smul_mem _ _ (Submodule.subset_span ⟨n, hn, rfl⟩)

/-- Two eigenspaces with values in `(0, L]` use only the slots one to five. -/
theorem finrank_le_five (b : HilbertBasis ℕ ℝ V) {e : ℕ → ℝ} (hmono : Monotone e) (h0 : e 0 = 0) {L : ℝ} (h6 : L < e 6)
    {E : ℝ → Submodule ℝ V} (hbe : ∀ n, b n ∈ E (e n)) (horth : ∀ x y, x ≠ y → E x ⟂ E y)
    (S : Submodule ℝ V) (x y : ℝ) (hx : 0 < x) (hxL : x ≤ L) (hy : 0 < y) (hyL : y ≤ L) (hS : S ≤ E x ⊔ E y) : finrank ℝ S ≤ 5 := by
  have zero (n : ℕ) (hn : n ∉ Finset.Ico 1 6) (r : ℝ) (hr : 0 < r) (hrL : r ≤ L) (p : V) (hp : p ∈ E r) : ⟪b n, p⟫_ℝ = 0 := by
    refine Submodule.isOrtho_iff_inner_eq.mp (horth (e n) r ?_) _ (hbe n) _ hp
    rintro rfl
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · exact hr.ne' h0
    · exact absurd (hmono (show 6 ≤ n by simp at hn; omega)) (not_le.mpr (hrL.trans_lt h6))
  have hle : S ≤ Submodule.span ℝ (b '' (Finset.Ico 1 6 : Finset ℕ)) := by
    intro v hv
    obtain ⟨p, hp, r, hr, rfl⟩ := Submodule.mem_sup.mp (hS hv)
    exact mem_span_of_coefficients b _ fun n hn => by
      rw [inner_add_right, zero n hn x hx hxL p hp, zero n hn y hy hyL r hr, add_zero]
  classical
  rw [← Finset.coe_image] at hle
  exact (Submodule.finrank_mono hle).trans ((finrank_span_finset_le_card _).trans Finset.card_image_le)

/-- The first eigenspace is `K`, and its dimension is three. -/
theorem first_eigenspace {q c a : Module.End ℝ V} (R : Relations q c a) (hqi : ∀ x y, ⟪q x, q y⟫_ℝ = ⟪x, y⟫_ℝ)
    (hci : ∀ x y, ⟪c x, c y⟫_ℝ = ⟪x, y⟫_ℝ) (b : HilbertBasis ℕ ℝ V) {e : ℕ → ℝ} (hmono : Monotone e) (h0 : e 0 = 0) (h1 : 0 < e 1)
    {L : ℝ} (h6 : L < e 6) (E : ℝ → Submodule ℝ V) (hfin : ∀ x, FiniteDimensional ℝ (E x)) (hEq : ∀ x, Stable (E x) q)
    (hEc : ∀ x, Stable (E x) c) (hbe : ∀ n, b n ∈ E (e n)) (horth : ∀ x y, x ≠ y → E x ⟂ E y)
    (hline : ∀ x, 0 < x → x ≤ L → ∀ S ≤ E x, Stable S q → Stable S c → finrank ℝ S ≠ 1)
    (hplane : ∀ x, 0 < x → x ≤ L → ∀ S ≤ E x, Stable S q → Stable S c → finrank ℝ S ≠ 2)
    {n : ℕ} (hn : n ≠ 0) (hnL : e n ≤ L) {K : Submodule ℝ V} (hK : K ≤ E (e n)) (hK0 : K ≠ ⊥) (hKd : finrank ℝ K ≤ 3)
    (hKq : Stable K q) (hKc : Stable K c) : e 1 = e n ∧ E (e 1) = K ∧ finrank ℝ (E (e 1)) = 3 := by
  have h1n : e 1 ≤ e n := hmono (Nat.one_le_iff_ne_zero.mpr hn)
  have hpos := h1.trans_le h1n
  have := Submodule.finiteDimensional_of_le hK
  have h3 := three_le R hK0 hKq hKc (fun S hS => hline _ hpos hnL S (hS.trans hK))
    (fun P hP h h' hd _ => hplane _ hpos hnL P (hP.trans hK) h h' hd)
  exact finrank_eq_three R hqi hci E hEq hEc L horth (finrank_le_five b hmono h0 h6 hbe horth) hline
    (fun x hx hxL P hP h h' hd _ => hplane x hx hxL P hP h h' hd) h1
    (fun h => b.orthonormal.ne_zero 1 ((Submodule.mem_bot ℝ).mp (h ▸ hbe 1))) h1n hnL hK hKq hKc (by omega)

end Bolza.SpectralTrace.FirstTriple

#print axioms Bolza.SpectralTrace.FirstTriple.mem_span_of_coefficients
#print axioms Bolza.SpectralTrace.FirstTriple.finrank_le_five
#print axioms Bolza.SpectralTrace.FirstTriple.first_eigenspace
