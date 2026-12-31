/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Trace
import Mathlib.RepresentationTheory.Basic
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FinCases

/-! Real representations of dimension at most two of the relations `q ^ 8 = c ^ 3 = a ^ 2 = a * c * q = 1`.
The square of `q` acts trivially. In dimension two, with no common eigenline, the traces are those of the
two-dimensional representation `W₂` of `S₃`. The count of the first eigenspace then needs no bound for the fourth slot. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.SpectralTrace.SmallRepresentation

open Matrix Module

local notation "M₂" => Matrix (Fin 2) (Fin 2) ℝ

theorem cayley (M : M₂) : M ^ 2 = M.trace • M - M.det • (1 : M₂) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pow_two, Matrix.mul_apply, Fin.sum_univ_two, Matrix.trace_fin_two, Matrix.det_fin_two] <;> ring

theorem scalar_of_smul {M : M₂} {a b : ℝ} (ha : a ≠ 0) (h : a • M = b • (1 : M₂)) : M = (b / a) • (1 : M₂) := by
  rw [div_eq_inv_mul, mul_smul, ← h, smul_smul, inv_mul_cancel₀ ha, one_smul]

theorem det_scalar (s : ℝ) : (s • (1 : M₂)).det = s ^ 2 := by simp

theorem scalar_inj {s t : ℝ} (h : s • (1 : M₂) = t • (1 : M₂)) : s = t := by simpa using congrFun (congrFun h 0) 0

/-- An involution of determinant one in the plane is `1` or `-1`. -/
theorem involution_cases {A : M₂} (hA : A ^ 2 = 1) : A = 1 ∨ A = -1 ∨ (A.det = -1 ∧ A.trace = 0) := by
  have hd : A.det ^ 2 = 1 := by rw [← Matrix.det_pow, hA, Matrix.det_one]
  have h := cayley A
  rw [hA] at h
  rcases sq_eq_one_iff.mp hd with d | d
  · rw [d, one_smul, eq_sub_iff_add_eq] at h
    have h2 : A.trace • A = (2 : ℝ) • (1 : M₂) := by rw [← h, two_smul]
    have ht : A.trace ≠ 0 := by
      intro t; rw [t, zero_smul, ← zero_smul ℝ (1 : M₂)] at h2; norm_num at h2; exact absurd (scalar_inj (s := 0) (t := 2) (by simpa using h2)) (by norm_num)
    have hs := scalar_of_smul ht h2
    have : (2 / A.trace) ^ 2 = 1 := by rw [← det_scalar, ← hs, d]
    rcases sq_eq_one_iff.mp this with e | e <;> rw [e] at hs <;> simp [hs]
  · refine Or.inr (Or.inr ⟨d, ?_⟩)
    rw [d, neg_smul, one_smul, sub_neg_eq_add, right_eq_add] at h
    by_contra t
    have := scalar_of_smul (b := 0) t (by rw [h, zero_smul])
    rw [zero_div, zero_smul] at this
    rw [this] at d; simp at d

theorem det_of_cube {C : M₂} (hC : C ^ 3 = 1) : C.det = 1 := by
  have h : C.det ^ 3 = 1 := by rw [← Matrix.det_pow, hC, Matrix.det_one]
  nlinarith [sq_nonneg (C.det + 1), sq_nonneg (C.det - 1), sq_nonneg C.det, show (C.det - 1) * (C.det ^ 2 + C.det + 1) = 0 by linear_combination h]

/-- Only the relations of the triangle group are used. -/
theorem sq_eq_one {Q C A : M₂} (hQ : Q ^ 8 = 1) (hC : C ^ 3 = 1) (hA : A ^ 2 = 1) (h : A * C * Q = 1) : Q ^ 2 = 1 := by
  have central (e : ℝ) (he : e ^ 2 = 1) (hAe : A = e • (1 : M₂)) : Q ^ 2 = 1 := by
    have h1 : C * Q = e • (1 : M₂) := by
      have : e • (C * Q) = 1 := by rw [← h, hAe]; simp
      rw [← this, smul_smul, ← pow_two, he, one_smul]
    have h2 : C = e • Q ^ 7 := by
      calc C = C * Q ^ 8 := by rw [hQ, mul_one]
        _ = (C * Q) * Q ^ 7 := by rw [pow_succ' Q 7, mul_assoc]
        _ = _ := by rw [h1, smul_mul_assoc, one_mul]
    have h3 : e • Q ^ 5 = 1 := by
      calc e • Q ^ 5 = (e ^ 2 * e) • ((Q ^ 8) ^ 2 * Q ^ 5) := by rw [hQ, he, one_pow, one_mul, one_mul]
        _ = (e • Q ^ 7) ^ 3 := by rw [smul_pow, ← pow_mul, ← pow_mul, ← pow_add, ← pow_succ]
        _ = 1 := by rw [← h2, hC]
    calc Q ^ 2 = Q ^ 8 * Q ^ 2 := by rw [hQ, one_mul]
      _ = (e • Q ^ 5) ^ 2 := by rw [smul_pow, he, one_smul, ← pow_add, ← pow_mul]
      _ = 1 := by rw [h3, one_pow]
  rcases involution_cases hA with e | e | ⟨hd, _⟩
  · exact central 1 (by norm_num) (by simpa using e)
  · exact central (-1) (by norm_num) (by simpa using e)
  have dQ : Q.det = -1 := by
    have := congrArg Matrix.det h
    rw [Matrix.det_mul, Matrix.det_mul, hd, det_of_cube hC, Matrix.det_one] at this
    linarith
  have h2 : Q ^ 2 = Q.trace • Q + (1 : ℝ) • (1 : M₂) := by rw [cayley Q, dQ]; simp
  generalize Q.trace = t at h2
  have mul2 (a b a' b' : ℝ) : (a • Q + b • (1 : M₂)) * (a' • Q + b' • (1 : M₂)) = (a * a' * t + a * b' + b * a') • Q + (a * a' + b * b') • (1 : M₂) := by
    have : (a • Q + b • (1 : M₂)) * (a' • Q + b' • (1 : M₂)) = (a * a') • Q ^ 2 + (a * b' + b * a') • Q + (b * b') • (1 : M₂) := by
      simp only [add_mul, mul_add, smul_mul_smul_comm, mul_one, one_mul, pow_two, add_smul]; abel
    rw [this, h2]; module
  have h4 : Q ^ 4 = (t * (t ^ 2 + 2)) • Q + (t ^ 2 + 1) • (1 : M₂) := by
    rw [show Q ^ 4 = Q ^ 2 * Q ^ 2 by rw [← pow_add], h2, mul2]; congr 2 <;> ring
  have h8 : (t * (t ^ 2 + 2) * (t ^ 2 * (t ^ 2 + 2) + 2 * (t ^ 2 + 1))) • Q = (1 - ((t * (t ^ 2 + 2)) ^ 2 + (t ^ 2 + 1) ^ 2)) • (1 : M₂) := by
    have : Q ^ 8 = Q ^ 4 * Q ^ 4 := by rw [← pow_add]
    rw [hQ, h4, mul2] at this
    rw [← sub_eq_zero] at this ⊢
    rw [← neg_eq_zero, ← this]; module
  have t0 : t = 0 := by
    by_contra ht
    have := scalar_of_smul (by positivity) h8
    rw [this, det_scalar] at dQ
    nlinarith [sq_nonneg ((1 - ((t * (t ^ 2 + 2)) ^ 2 + (t ^ 2 + 1) ^ 2)) / (t * (t ^ 2 + 2) * (t ^ 2 * (t ^ 2 + 2) + 2 * (t ^ 2 + 1))))]
  rw [h2, t0, zero_smul, zero_add, one_smul]

/-- Trace table of the plane when `Q` and `C` have no common eigenvector. -/
theorem traces {Q C A : M₂} (hQ : Q ^ 8 = 1) (hC : C ^ 3 = 1) (hA : A ^ 2 = 1) (h : A * C * Q = 1)
    (hn : ∀ v : Fin 2 → ℝ, v ≠ 0 → ¬ ∃ a b : ℝ, Q *ᵥ v = a • v ∧ C *ᵥ v = b • v) :
    Q.trace = 0 ∧ C.trace = -1 ∧ (C ^ 2).trace = -1 ∧ A.trace = 0 := by
  have hs := sq_eq_one hQ hC hA h
  have eig (B : M₂) (hB : B ^ 2 = 1) : ∃ v : Fin 2 → ℝ, v ≠ 0 ∧ ∃ a : ℝ, B *ᵥ v = a • v := by
    by_cases hz : ∀ v : Fin 2 → ℝ, B *ᵥ v + v = 0
    · exact ⟨![1, 0], by intro z; simpa using congrFun z 0, -1, by rw [neg_one_smul]; exact eq_neg_of_add_eq_zero_left (hz _)⟩
    · push Not at hz
      obtain ⟨v, hv⟩ := hz
      refine ⟨_, hv, 1, ?_⟩
      rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, ← pow_two, hB, Matrix.one_mulVec, one_smul, add_comm]
  have hC1 : C ≠ 1 := by
    rintro rfl
    obtain ⟨v, hv, a, ha⟩ := eig Q hs
    exact hn v hv ⟨a, 1, ha, by simp⟩
  have hQs (s : ℝ) : Q ≠ s • (1 : M₂) := by
    intro e
    have hs2 : s ^ 2 = 1 := by
      have h0 := hs
      rw [e, smul_pow, one_pow] at h0
      exact scalar_inj (by rw [h0, one_smul])
    have h1 : A * C = s • (1 : M₂) := by
      have h0 : s • (A * C) = 1 := by rw [← h, e]; simp
      rw [← h0, smul_smul, ← pow_two, hs2, one_smul]
    have h2 : C = s • A := by
      calc C = A ^ 2 * C := by rw [hA, one_mul]
        _ = A * (A * C) := by rw [pow_two, mul_assoc]
        _ = _ := by rw [h1, mul_smul_comm, mul_one]
    obtain ⟨v, hv, a, ha⟩ := eig A hA
    exact hn v hv ⟨s, s * a, by rw [e, Matrix.smul_mulVec, Matrix.one_mulVec], by rw [h2, Matrix.smul_mulVec, ha, smul_smul]⟩
  have tQ : Q.trace = 0 := by
    rcases involution_cases hs with e | e | ⟨_, e⟩
    · exact absurd (by simpa using e) (hQs 1)
    · exact absurd (by simpa using e) (hQs (-1))
    · exact e
  have dC := det_of_cube hC
  have h2 : C ^ 2 = C.trace • C - (1 : ℝ) • (1 : M₂) := by rw [cayley C, dC]
  have tC : C.trace = -1 := by
    have h3 : (C.trace ^ 2 - 1) • C = (C.trace + 1) • (1 : M₂) := by
      have : C ^ 3 = C.trace • C ^ 2 - C := by
        calc C ^ 3 = C ^ 2 * C := pow_succ C 2
          _ = (C.trace • C - (1 : ℝ) • (1 : M₂)) * C := by rw [← h2]
          _ = _ := by rw [sub_mul, smul_mul_assoc, smul_mul_assoc, one_mul, one_smul, ← pow_two]
      rw [hC, h2] at this
      rw [← sub_eq_zero] at this ⊢
      rw [← neg_eq_zero, ← this]; module
    by_contra t
    by_cases t1 : C.trace ^ 2 - 1 = 0
    · rw [t1, zero_smul, ← zero_smul ℝ (1 : M₂)] at h3
      exact t (by linarith [scalar_inj h3])
    · have hc := scalar_of_smul t1 h3
      generalize (C.trace + 1) / (C.trace ^ 2 - 1) = s at hc
      have : s ^ 3 = 1 := by
        have h0 := hC
        rw [hc, smul_pow, one_pow] at h0
        exact scalar_inj (by rw [h0, one_smul])
      have : s = 1 := by nlinarith [sq_nonneg (s + 1), sq_nonneg s, show (s - 1) * (s ^ 2 + s + 1) = 0 by linear_combination this]
      exact hC1 (by rw [hc, this, one_smul])
  refine ⟨tQ, tC, by rw [h2, Matrix.trace_sub, Matrix.trace_smul, tC]; simp; norm_num, ?_⟩
  rcases involution_cases hA with e | e | ⟨_, e⟩
  all_goals first
    | exact e
    | (exfalso
       have hd := congrArg Matrix.det h
       have hq := congrArg Matrix.det hs
       rw [cayley Q, tQ] at hs
       rw [Matrix.det_mul, Matrix.det_mul, dC, e] at hd
       simp [Matrix.det_neg] at hd
       rw [hd, zero_smul, zero_sub, ← neg_smul, ← one_smul ℝ (1 : M₂), smul_smul] at hs
       have := scalar_inj hs
       norm_num at this)

/-- The relations and the trace table occur: the premises of `traces` are consistent. -/
theorem example_plane : ∃ Q C A : M₂, Q ^ 8 = 1 ∧ C ^ 3 = 1 ∧ A ^ 2 = 1 ∧ A * C * Q = 1 ∧ Q.trace = 0 ∧ C.trace = -1 ∧ A.trace = 0 ∧
    ∀ v : Fin 2 → ℝ, v ≠ 0 → ¬ ∃ a b : ℝ, Q *ᵥ v = a • v ∧ C *ᵥ v = b • v := by
  have hq : (!![0, 1; 1, 0] : M₂) ^ 2 = 1 := by ext i j; fin_cases i <;> fin_cases j <;> simp [pow_two]
  refine ⟨!![0, 1; 1, 0], !![0, -1; 1, -1], !![-1, 0; -1, 1], by rw [show 8 = 2 * 4 from rfl, pow_mul, hq, one_pow], ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [pow_succ]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [pow_two]
  · ext i j; fin_cases i <;> fin_cases j <;> simp
  · simp [Matrix.trace_fin_two]
  · simp [Matrix.trace_fin_two]
  · simp [Matrix.trace_fin_two]
  · rintro v hv ⟨_, b, _, h⟩
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h0 h1
    have e1 : v 1 = -(b * v 0) := by linarith
    have : (b ^ 2 + b + 1) * v 0 = 0 := by rw [e1] at h1; linarith
    have z : v 0 = 0 := (mul_eq_zero.mp this).resolve_left (by nlinarith [sq_nonneg (b + 1), sq_nonneg b])
    apply hv; ext i; fin_cases i
    · exact z
    · simpa [z] using e1

/-! ### Operators on a real space -/

variable {H : Type*} [AddCommGroup H] [Module ℝ H]

def Stable (S : Submodule ℝ H) (f : Module.End ℝ H) : Prop := ∀ w ∈ S, f w ∈ S

/-- The action on a stable subspace. -/
def Stable.act {S : Submodule ℝ H} {f : Module.End ℝ H} (h : Stable S f) : Module.End ℝ S := LinearMap.restrict f h

@[simp] theorem Stable.act_apply {S : Submodule ℝ H} {f : Module.End ℝ H} (h : Stable S f) (w : S) : (h.act w : H) = f w := rfl

theorem Stable.act_pow {S : Submodule ℝ H} {f : Module.End ℝ H} (h : Stable S f) (n : ℕ) (w : S) : ((h.act ^ n) w : H) = (f ^ n) w := by
  induction n generalizing w with
  | zero => rfl
  | succ n ih => rw [pow_succ, pow_succ, Module.End.mul_apply, Module.End.mul_apply, ih, Stable.act_apply]

/-- The relations of the generators of orders 8, 3 and 2. -/
structure Relations (q c a : Module.End ℝ H) : Prop where
  eight : q ^ 8 = 1
  three : c ^ 3 = 1
  two : a ^ 2 = 1
  product : a * c * q = 1

variable {q c a : Module.End ℝ H}

theorem Relations.a_eq (R : Relations q c a) : a = c * q := by
  calc a = a * (a * c * q) := by rw [R.product, mul_one]
    _ = a ^ 2 * (c * q) := by rw [pow_two]; simp only [mul_assoc]
    _ = c * q := by rw [R.two, one_mul]

theorem Relations.stable (R : Relations q c a) {S : Submodule ℝ H} (hq : Stable S q) (hc : Stable S c) : Stable S a := by
  rw [R.a_eq]; exact fun w hw => hc _ (hq w hw)

/-- The relations hold on a stable subspace. -/
theorem Relations.restrict (R : Relations q c a) {S : Submodule ℝ H} (hq : Stable S q) (hc : Stable S c) :
    Relations hq.act hc.act (R.stable hq hc).act where
  eight := by ext w; rw [Stable.act_pow, R.eight]; rfl
  three := by ext w; rw [Stable.act_pow, R.three]; rfl
  two := by ext w; rw [Stable.act_pow, R.two]; rfl
  product := by ext w; exact DFunLike.congr_fun R.product (w : H)

/-- The traces of `W₂` on the generators of orders 8, 3, 2, on all powers that occur in the cone classes. -/
structure PlaneTraces {W : Type*} [AddCommGroup W] [Module ℝ W] (q c a : Module.End ℝ W) : Prop where
  square : q ^ 2 = 1
  even (n : ℕ) : LinearMap.trace ℝ W (q ^ (2 * n)) = 2
  odd (n : ℕ) : LinearMap.trace ℝ W (q ^ (2 * n + 1)) = 0
  third : LinearMap.trace ℝ W c = -1
  third_sq : LinearMap.trace ℝ W (c ^ 2) = -1
  half : LinearMap.trace ℝ W a = 0

/-- The table in the form of the class sum `w2Trace`: orders 8 and 3. -/
theorem PlaneTraces.table {W : Type*} [AddCommGroup W] [Module ℝ W] {q c a : Module.End ℝ W} (P : PlaneTraces q c a) :
    (∀ n, LinearMap.trace ℝ W (q ^ n) = if n % 2 = 0 then 2 else 0) ∧ ∀ n ∈ Finset.Ico 1 3, LinearMap.trace ℝ W (c ^ n) = -1 := by
  refine ⟨fun n => ?_, fun n hn => ?_⟩
  · rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
    · rw [P.even]; simp
    · rw [P.odd]; simp [Nat.add_mod]
  · obtain ⟨h1, h2⟩ := Finset.mem_Ico.mp hn
    obtain rfl | rfl : n = 1 ∨ n = 2 := by omega
    · rw [pow_one, P.third]
    · exact P.third_sq

theorem plane_traces (R : Relations q c a) (hd : finrank ℝ H = 2)
    (hn : ∀ v : H, v ≠ 0 → ¬ ∃ s t : ℝ, q v = s • v ∧ c v = t • v) : PlaneTraces q c a := by
  have : FiniteDimensional ℝ H := FiniteDimensional.of_finrank_pos (by omega)
  let b := finBasisOfFinrankEq ℝ H hd
  let m := LinearMap.toMatrixAlgEquiv b
  have tr (f : Module.End ℝ H) : LinearMap.trace ℝ H f = (m f).trace := LinearMap.trace_eq_matrix_trace ℝ b f
  have hq : m q ^ 8 = 1 := by rw [← map_pow, R.eight, map_one]
  have hc : m c ^ 3 = 1 := by rw [← map_pow, R.three, map_one]
  have ha : m a ^ 2 = 1 := by rw [← map_pow, R.two, map_one]
  have hp : m a * m c * m q = 1 := by rw [← map_mul, ← map_mul, R.product, map_one]
  have hv : ∀ v : Fin 2 → ℝ, v ≠ 0 → ¬ ∃ s t : ℝ, m q *ᵥ v = s • v ∧ m c *ᵥ v = t • v := by
    rintro v h0 ⟨s, t, h1, h2⟩
    have back (f : Module.End ℝ H) (r : ℝ) (h : m f *ᵥ v = r • v) : f (b.equivFun.symm v) = r • b.equivFun.symm v := by
      apply b.equivFun.injective
      rw [map_smul, LinearEquiv.apply_symm_apply, ← h]
      have := LinearMap.toMatrix_mulVec_repr b b f (b.equivFun.symm v)
      have hr : (b.repr (b.equivFun.symm v) : Fin 2 → ℝ) = v := b.equivFun.apply_symm_apply v
      rw [hr] at this
      exact this.symm
    exact hn (b.equivFun.symm v) (fun z => h0 (b.equivFun.symm.map_eq_zero_iff.mp z)) ⟨s, t, back q s h1, back c t h2⟩
  have hs : q ^ 2 = 1 := m.injective (by rw [map_pow, map_one]; exact sq_eq_one hq hc ha hp)
  obtain ⟨h1, h2, h3, h4⟩ := traces hq hc ha hp hv
  refine ⟨hs, fun n => ?_, fun n => ?_, by rw [tr, h2], by rw [tr, map_pow, h3], by rw [tr, h4]⟩
  · rw [pow_mul, hs, one_pow, LinearMap.trace_one, hd]; norm_num
  · rw [pow_succ, pow_mul, hs, one_pow, one_mul, tr, h1]

/-- Every nonzero stable subspace has dimension at least three, if stable lines and stable planes with the
traces of `W₂` are excluded. No assumption about the central element is necessary. -/
theorem three_le (R : Relations q c a) {S : Submodule ℝ H} [FiniteDimensional ℝ S] (h0 : S ≠ ⊥) (hq : Stable S q) (hc : Stable S c)
    (hline : ∀ L ≤ S, Stable L q → Stable L c → finrank ℝ L ≠ 1)
    (hplane : ∀ P ≤ S, ∀ (h : Stable P q) (h' : Stable P c), finrank ℝ P = 2 →
      ¬ PlaneTraces h.act h'.act (R.stable h h').act) : 3 ≤ finrank ℝ S := by
  have hp : finrank ℝ S ≠ 0 := fun h => h0 (Submodule.finrank_eq_zero.mp h)
  have h1 := hline S le_rfl hq hc
  have h2 : finrank ℝ S ≠ 2 := by
    intro h2
    refine hplane S le_rfl hq hc h2 (plane_traces (R.restrict hq hc) h2 ?_)
    rintro ⟨v, hv⟩ hne ⟨s, t, hs, ht⟩
    have hs' : q v = s • v := congrArg Subtype.val hs
    have ht' : c v = t • v := congrArg Subtype.val ht
    have stable (f : Module.End ℝ H) (r : ℝ) (hf : f v = r • v) : Stable (ℝ ∙ v) f := by
      intro w hw
      obtain ⟨x, rfl⟩ := Submodule.mem_span_singleton.mp hw
      rw [map_smul, hf, smul_comm]
      exact Submodule.smul_mem _ _ hw
    exact hline (ℝ ∙ v) ((Submodule.span_singleton_le_iff_mem v S).mpr hv) (stable q s hs') (stable c t ht')
      (finrank_span_singleton (fun h => hne (Subtype.ext h)))
  omega

/-! ### The count -/

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {q c a : Module.End ℝ V}

open scoped InnerProductSpace

theorem stable_orthogonal {S : Submodule ℝ V} {f g : Module.End ℝ V} (hi : ∀ x y, ⟪f x, f y⟫_ℝ = ⟪x, y⟫_ℝ)
    (hr : f * g = 1) (hg : Stable S g) : Stable Sᗮ f := by
  intro w hw
  apply (S.mem_orthogonal _).mpr
  intro v hv
  rw [show v = f (g v) from (DFunLike.congr_fun hr v).symm, hi]
  exact (S.mem_orthogonal w).mp hw (g v) (hg v hv)

/-- `E` gives the eigenspaces of a nonnegative operator. Only positive eigenvalues occur in the premises, because the
constants at `0` are a stable line. At most five modes have an eigenvalue in `(0, L]`; stable lines and planes with the traces
of `W₂` are excluded there; a stable subspace `K` of dimension three occurs at some `ν ≤ L`. Then the eigenspace of
each smaller eigenvalue `e` is `K`. There is no premise about the next eigenvalue. -/
theorem finrank_eq_three (R : Relations q c a) (hqi : ∀ x y, ⟪q x, q y⟫_ℝ = ⟪x, y⟫_ℝ) (hci : ∀ x y, ⟪c x, c y⟫_ℝ = ⟪x, y⟫_ℝ)
    (E : ℝ → Submodule ℝ V) [∀ e, FiniteDimensional ℝ (E e)] (hEq : ∀ e, Stable (E e) q) (hEc : ∀ e, Stable (E e) c)
    (L : ℝ) (horth : ∀ e e', e ≠ e' → E e ⟂ E e')
    (hcount : ∀ S : Submodule ℝ V, ∀ e e', 0 < e → e ≤ L → 0 < e' → e' ≤ L → S ≤ E e ⊔ E e' → finrank ℝ S ≤ 5)
    (hline : ∀ e, 0 < e → e ≤ L → ∀ S ≤ E e, Stable S q → Stable S c → finrank ℝ S ≠ 1)
    (hplane : ∀ e, 0 < e → e ≤ L → ∀ P ≤ E e, ∀ (h : Stable P q) (h' : Stable P c), finrank ℝ P = 2 →
      ¬ PlaneTraces h.act h'.act (R.stable h h').act)
    {e ν : ℝ} (hpos : 0 < e) (he : E e ≠ ⊥) (heν : e ≤ ν) (hν : ν ≤ L)
    {K : Submodule ℝ V} (hK : K ≤ E ν) (hKq : Stable K q) (hKc : Stable K c) (hKd : finrank ℝ K = 3) :
    e = ν ∧ E e = K ∧ finrank ℝ (E e) = 3 := by
  have big (x : ℝ) (h0x : 0 < x) (hx : x ≤ L) (S : Submodule ℝ V) (hS : S ≤ E x) (h0 : S ≠ ⊥) (hq : Stable S q) (hc : Stable S c) :
      3 ≤ finrank ℝ S := by
    have := Submodule.finiteDimensional_of_le hS
    exact three_le R h0 hq hc (fun T hT => hline x h0x hx T (hT.trans hS)) (fun P hP => hplane x h0x hx P (hP.trans hS))
  have heL := heν.trans hν
  have hpν := hpos.trans_le heν
  have h3 := big e hpos heL _ le_rfl he (hEq e) (hEc e)
  have hev : e = ν := by
    by_contra hne
    have hsum := Submodule.finrank_sup_add_finrank_inf_eq (E e) (E ν)
    rw [(horth e ν hne).disjoint.eq_bot, finrank_bot] at hsum
    have hKe := Submodule.finrank_mono hK
    have := hcount _ e ν hpos heL hpν hν le_rfl
    omega
  subst hev
  have := Submodule.finiteDimensional_of_le hK
  have h5 := hcount _ e e hpos heL hpos heL (le_sup_left : E e ≤ E e ⊔ E e)
  have hrest : Kᗮ ⊓ E e = ⊥ := by
    by_contra h0
    have pw (f : Module.End ℝ V) (hf : Stable K f) (n : ℕ) : Stable K (f ^ n) := by
      induction n with
      | zero => intro w hw; simpa using hw
      | succ n ih => rw [pow_succ]; exact fun w hw => ih _ (hf w hw)
    have oq : Stable Kᗮ q := stable_orthogonal hqi (g := q ^ 7) (by rw [← pow_succ', R.eight]) (pw q hKq 7)
    have oc : Stable Kᗮ c := stable_orthogonal hci (g := c ^ 2) (by rw [← pow_succ', R.three]) (pw c hKc 2)
    have := big e hpos heL _ inf_le_right h0 (fun w hw => ⟨oq w hw.1, hEq e w hw.2⟩) (fun w hw => ⟨oc w hw.1, hEc e w hw.2⟩)
    have hs := Submodule.finrank_sup_add_finrank_inf_eq K (Kᗮ ⊓ E e)
    have hd : K ⊓ (Kᗮ ⊓ E e) = ⊥ := by rw [← inf_assoc, Submodule.inf_orthogonal_eq_bot, bot_inf_eq]
    rw [hd, finrank_bot] at hs
    have := Submodule.finrank_mono (sup_le hK (inf_le_right : Kᗮ ⊓ E e ≤ E e))
    omega
  have hEK : E e = K := by
    have := Submodule.sup_orthogonal_inf_of_hasOrthogonalProjection hK
    rw [hrest, sup_bot_eq] at this
    exact this.symm
  exact ⟨rfl, hEK, by rw [hEK, hKd]⟩

end Bolza.SpectralTrace.SmallRepresentation

#print axioms Bolza.SpectralTrace.SmallRepresentation.sq_eq_one
#print axioms Bolza.SpectralTrace.SmallRepresentation.traces
#print axioms Bolza.SpectralTrace.SmallRepresentation.example_plane
#print axioms Bolza.SpectralTrace.SmallRepresentation.plane_traces
#print axioms Bolza.SpectralTrace.SmallRepresentation.PlaneTraces.table
#print axioms Bolza.SpectralTrace.SmallRepresentation.three_le
#print axioms Bolza.SpectralTrace.SmallRepresentation.finrank_eq_three
