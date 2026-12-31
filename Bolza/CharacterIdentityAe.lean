/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module
public import Bolza.T3NativeCharacterIdentity
public import Bolza.FormPullbackAe

/-! Almost-everywhere character identity.

`T3NativeCharacterIdentity.character_identity` needs EXACT Beltrami and covector laws. The
native changes give them only almost everywhere (`AntipodalFrame.antipodal_frame`:
`ch.covector (D (F i)) =ᵐ -D (F i)`). The first variation is an integral, so a.e. laws
suffice: every rewriting step is replaced by `variation_invariant` followed by
`FormPullbackAe.variation_congr_ae`.

* `halfturn_entry_ae`, `cycle_entry_ae`, `basis_entries_ae`, `odd_variation_zero_ae`:
  the entry lemmas with `=ᵐ` laws.
* `character_core`: the combination step of `character_identity` (its proof text,
  unchanged) from the basis entries and the odd vanishing.
* `character_identity_ae`, `l2_character_identity_ae`, `character_premise_ae`: the three
  statements of `T3NativeCharacterIdentity` with every law `=ᵐ[vol]`.

No surface, family, β ≠ 0 or radius is proved here. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
namespace Bolza.CharacterIdentityAe
open MeasureTheory Complex
open Bolza.Octahedral Bolza.FormPullback Bolza.T3NativeCharacterIdentity

variable {X : Type*} [MeasurableSpace X]

theorem halfturn_entry_ae {vol : Measure X} (g : Change vol) (s : Triple) (c : ℝ)
    (hc : c * c = 1) (mu : X → ℂ) (a : Fin 3 → X → ℂ)
    (hmu : g.beltrami mu =ᵐ[vol] c • mu) (ha : ∀ i, g.covector (a i) =ᵐ[vol] s i • a i)
    (i j : Fin 3) :
    s i * s j * entries vol mu a i j = c * entries vol mu a i j := by
  have h := variation_invariant g mu (a i) (a j)
  rw [FormPullbackAe.variation_congr_ae vol _ _ _ _ _ _ hmu (ha i) (ha j),
    variation_smul] at h
  unfold entries
  calc s i * s j * variation vol mu (a i) (a j)
      = (c * c) * s i * s j * variation vol mu (a i) (a j) := by rw [hc]; ring
    _ = c * ((c * s i * s j) * variation vol mu (a i) (a j)) := by ring
    _ = c * variation vol mu (a i) (a j) := by rw [h]

theorem halfturn_matrix_ae {vol : Measure X} (g : Change vol) (d : Triple) (c : ℝ)
    (hc : c * c = 1) (mu : X → ℂ) (a : Fin 3 → X → ℂ)
    (hmu : g.beltrami mu =ᵐ[vol] c • mu) (ha : ∀ i, g.covector (a i) =ᵐ[vol] d i • a i) :
    Matrix.diagonal d * entries vol mu a * Matrix.diagonal d = c • entries vol mu a := by
  ext i j
  have h := halfturn_entry_ae g d c hc mu a hmu ha i j
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.smul_apply, smul_eq_mul, ← h]
  ring

theorem cycle_entry_ae {vol : Measure X} (g : Change vol) (mu nu : X → ℂ) (c : ℝ)
    (a : Fin 3 → X → ℂ) (hmu : g.beltrami mu =ᵐ[vol] c • nu)
    (ha : ∀ i, g.covector (a i) =ᵐ[vol] a (cyc i)) (i j : Fin 3) :
    entries vol mu a i j = c * entries vol nu a (cyc i) (cyc j) := by
  have h := variation_invariant g mu (a i) (a j)
  rw [FormPullbackAe.variation_congr_ae vol _ _ _ _ _ _ hmu (ha i) (ha j)] at h
  have hs := variation_smul vol c 1 1 nu (a (cyc i)) (a (cyc j))
  simp only [one_smul, mul_one] at hs
  unfold entries
  rw [← h, hs]

theorem basis_entries_ae {vol : Measure X} (gX gZ gC : Change vol)
    (nu : Fin 3 → X → ℂ) (a : Fin 3 → X → ℂ)
    (hx : ∀ k, gX.beltrami (nu k) =ᵐ[vol] charX k • nu k)
    (hz : ∀ k, gZ.beltrami (nu k) =ᵐ[vol] charZ k • nu k)
    (h0 : gC.beltrami (nu 0) =ᵐ[vol] -nu 2) (h1 : gC.beltrami (nu 1) =ᵐ[vol] nu 0)
    (hax : ∀ i, gX.covector (a i) =ᵐ[vol] turnX i i • a i)
    (haz : ∀ i, gZ.covector (a i) =ᵐ[vol] turnZ i i • a i)
    (hac : ∀ i, gC.covector (a i) =ᵐ[vol] a (cyc i)) :
    ∀ k, entries vol (nu k) a = splitting (entries vol (nu 0) a 0 2) (axis k) := by
  have hs : ∀ k, (entries vol (nu k) a).IsHermitian := by
    intro k
    rw [Matrix.isHermitian_iff_isSymm]
    ext i j
    exact variation_symm vol (nu k) (a j) (a i)
  have hxm : ∀ k, turnX * entries vol (nu k) a * turnX = charX k • entries vol (nu k) a :=
    fun k => by
      rw [turnX_diag]
      exact halfturn_matrix_ae gX _ (charX k) (charX_sq k) (nu k) a (hx k) hax
  have hzm : ∀ k, turnZ * entries vol (nu k) a * turnZ = charZ k • entries vol (nu k) a :=
    fun k => by
      rw [turnZ_diag]
      exact halfturn_matrix_ae gZ _ (charZ k) (charZ_sq k) (nu k) a (hz k) haz
  have hc0 : cycle.transpose * entries vol (nu 0) a * cycle = -entries vol (nu 2) a := by
    have h := cycle_entry_ae gC (nu 0) (nu 2) (-1) a
      (by filter_upwards [h0] with p hp; simp [hp]) hac
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [cycle, cyc, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_succ, h]
  have hc1 : cycle.transpose * entries vol (nu 1) a * cycle = entries vol (nu 0) a := by
    have h := cycle_entry_ae gC (nu 1) (nu 0) 1 a
      (by filter_upwards [h1] with p hp; simp [hp]) hac
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [cycle, cyc, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_succ, h]
  exact basis_classification (fun k => entries vol (nu k) a) hs hxm hzm hc0 hc1

theorem odd_variation_zero_ae {vol : Measure X} (g : Change vol) (mu a b : X → ℂ)
    (hmu : g.beltrami mu =ᵐ[vol] -mu) (ha : g.covector a =ᵐ[vol] -a)
    (hb : g.covector b =ᵐ[vol] -b) :
    variation vol mu a b = 0 := by
  have hi := variation_invariant g mu a b
  rw [FormPullbackAe.variation_congr_ae vol _ _ _ _ _ _ hmu ha hb] at hi
  have hn := variation_smul vol (-1) (-1) (-1) mu a b
  simp only [neg_one_smul] at hn
  linarith

/-- The combination step of `character_identity`, from the entry and odd identities. -/
theorem character_core {vol : Measure X}
    (nu1 nu2 : Fin 3 → X → ℂ) (a : Fin 3 → X → ℂ)
    (hsplit : ∀ k, entries vol (nu2 k) a = splitting (entries vol (nu2 0) a 0 2) (axis k))
    (hodd : ∀ k, ∀ i j, variation vol (nu1 k) (a i) (a j) = 0)
    (hi1 : ∀ k i j, Integrable (fun x => (nu1 k x * a i x * a j x).re) vol)
    (hi2 : ∀ k i j, Integrable (fun x => (nu2 k x * a i x * a j x).re) vol)
    (x ys : Triple) (mu : X → ℂ)
    (hmu : mu = ∑ k, x k • nu1 k + ∑ k, ys k • nu2 k) (i j : Fin 3) :
    variation vol mu (a i) (a j) =
      splitting (variation vol (nu2 0) (a 0) (a 2)) ys i j := by
  have hodd : ∀ k, variation vol (nu1 k) (a i) (a j) = 0 := fun k => hodd k i j
  have hint1 : Integrable (fun x' => ((∑ k, x k • nu1 k) x' * a i x' * a j x').re) vol := by
    have he : (fun x' => ((∑ k, x k • nu1 k) x' * a i x' * a j x').re) =
        fun x' => ∑ k, x k * (nu1 k x' * a i x' * a j x').re := by
      funext x'
      rw [Finset.sum_apply, Finset.sum_mul, Finset.sum_mul, Complex.re_sum]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      rw [Pi.smul_apply, smul_mul_assoc, smul_mul_assoc, Complex.smul_re, smul_eq_mul]
    rw [he]
    exact integrable_finsetSum _ (fun k _ => (hi1 k i j).const_mul (x k))
  have hint2 : Integrable (fun x' => ((∑ k, ys k • nu2 k) x' * a i x' * a j x').re) vol := by
    have he : (fun x' => ((∑ k, ys k • nu2 k) x' * a i x' * a j x').re) =
        fun x' => ∑ k, ys k * (nu2 k x' * a i x' * a j x').re := by
      funext x'
      rw [Finset.sum_apply, Finset.sum_mul, Finset.sum_mul, Complex.re_sum]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      rw [Pi.smul_apply, smul_mul_assoc, smul_mul_assoc, Complex.smul_re, smul_eq_mul]
    rw [he]
    exact integrable_finsetSum _ (fun k _ => (hi2 k i j).const_mul (ys k))
  have hadd : variation vol mu (a i) (a j) =
      variation vol (∑ k, x k • nu1 k) (a i) (a j) +
        variation vol (∑ k, ys k • nu2 k) (a i) (a j) := by
    rw [hmu]
    unfold variation
    have he : (fun x' => ((∑ k, x k • nu1 k + ∑ k, ys k • nu2 k) x' * a i x' * a j x').re) =
        fun x' => ((∑ k, x k • nu1 k) x' * a i x' * a j x').re +
          ((∑ k, ys k • nu2 k) x' * a i x' * a j x').re := by
      funext x'
      rw [Pi.add_apply, add_mul, add_mul, Complex.add_re]
    rw [he, integral_add hint1 hint2]
    ring
  rw [hadd, variation_sum vol Finset.univ x nu1 (a i) (a j) (fun k _ => hi1 k i j),
    variation_sum vol Finset.univ ys nu2 (a i) (a j) (fun k _ => hi2 k i j)]
  simp only [hodd, mul_zero, Finset.sum_const_zero, zero_add]
  rw [← splitting_sum]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  have hk := congrFun (congrFun (hsplit k) i) j
  unfold entries at hk
  rw [hk]

theorem character_identity_ae {vol : Measure X} (gX gZ gC gA : Change vol)
    (nu1 nu2 : Fin 3 → X → ℂ) (a : Fin 3 → X → ℂ)
    (hx : ∀ k, gX.beltrami (nu2 k) =ᵐ[vol] charX k • nu2 k)
    (hz : ∀ k, gZ.beltrami (nu2 k) =ᵐ[vol] charZ k • nu2 k)
    (h0 : gC.beltrami (nu2 0) =ᵐ[vol] -nu2 2) (h1 : gC.beltrami (nu2 1) =ᵐ[vol] nu2 0)
    (hA : ∀ k, gA.beltrami (nu1 k) =ᵐ[vol] -nu1 k)
    (hax : ∀ i, gX.covector (a i) =ᵐ[vol] turnX i i • a i)
    (haz : ∀ i, gZ.covector (a i) =ᵐ[vol] turnZ i i • a i)
    (hac : ∀ i, gC.covector (a i) =ᵐ[vol] a (cyc i))
    (haa : ∀ i, gA.covector (a i) =ᵐ[vol] -a i)
    (hi1 : ∀ k i j, Integrable (fun x => (nu1 k x * a i x * a j x).re) vol)
    (hi2 : ∀ k i j, Integrable (fun x => (nu2 k x * a i x * a j x).re) vol)
    (x ys : Triple) (mu : X → ℂ)
    (hmu : mu = ∑ k, x k • nu1 k + ∑ k, ys k • nu2 k) (i j : Fin 3) :
    variation vol mu (a i) (a j) =
      splitting (variation vol (nu2 0) (a 0) (a 2)) ys i j :=
  character_core nu1 nu2 a (basis_entries_ae gX gZ gC nu2 a hx hz h0 h1 hax haz hac)
    (fun k i' j' => odd_variation_zero_ae gA (nu1 k) (a i') (a j') (hA k) (haa i') (haa j'))
    hi1 hi2 x ys mu hmu i j

theorem l2_character_identity_ae {V : Type*} [AddCommGroup V] [Module ℝ V] {vol : Measure X}
    (d : V →ₗ[ℝ] (X → ℂ)) (hd : ∀ u, MemLp (d u) 2 vol) (F : Fin 3 → V)
    (gX gZ gC gA : Change vol) (nu1 nu2 : Fin 3 → X → ℂ) (c1 c2 : ℝ)
    (hm1 : ∀ k, AEStronglyMeasurable (nu1 k) vol) (hb1 : ∀ k, ∀ᵐ p ∂vol, ‖nu1 k p‖ ≤ c1)
    (hm2 : ∀ k, AEStronglyMeasurable (nu2 k) vol) (hb2 : ∀ k, ∀ᵐ p ∂vol, ‖nu2 k p‖ ≤ c2)
    (hx : ∀ k, gX.beltrami (nu2 k) =ᵐ[vol] charX k • nu2 k)
    (hz : ∀ k, gZ.beltrami (nu2 k) =ᵐ[vol] charZ k • nu2 k)
    (h0 : gC.beltrami (nu2 0) =ᵐ[vol] -nu2 2) (h1 : gC.beltrami (nu2 1) =ᵐ[vol] nu2 0)
    (hA : ∀ k, gA.beltrami (nu1 k) =ᵐ[vol] -nu1 k)
    (hax : ∀ i, gX.covector (d (F i)) =ᵐ[vol] turnX i i • d (F i))
    (haz : ∀ i, gZ.covector (d (F i)) =ᵐ[vol] turnZ i i • d (F i))
    (hac : ∀ i, gC.covector (d (F i)) =ᵐ[vol] d (F (cyc i)))
    (haa : ∀ i, gA.covector (d (F i)) =ᵐ[vol] -d (F i))
    (x ys : Triple) (mu : X → ℂ) (k : ℝ) (hmu : AEStronglyMeasurable mu vol)
    (hb : ∀ᵐ p ∂vol, ‖mu p‖ ≤ k)
    (hdec : mu = ∑ m, x m • nu1 m + ∑ m, ys m • nu2 m) (j l : Fin 3) :
    GradientForm.l2Form vol d hd mu k hmu hb (F j) (F l) =
      splitting (variation vol (nu2 0) (d (F 0)) (d (F 2))) ys j l := by
  show variation vol mu (d (F j)) (d (F l)) = _
  exact character_identity_ae gX gZ gC gA nu1 nu2 (fun i => d (F i)) hx hz h0 h1 hA hax haz
    hac haa (fun m i i' => GradientForm.variation_integrable (hm1 m) (hb1 m) (hd _) (hd _))
    (fun m i i' => GradientForm.variation_integrable (hm2 m) (hb2 m) (hd _) (hd _))
    x ys mu hdec j l

theorem character_premise_ae {V : Type*} [AddCommGroup V] [Module ℝ V] {vol : Measure X}
    (d : V →ₗ[ℝ] (X → ℂ)) (hd : ∀ u, MemLp (d u) 2 vol) (F : Fin 3 → V)
    (gX gZ gC gA : Change vol) (nu1 nu2 : Fin 3 → X → ℂ) (c1 c2 : ℝ)
    (hm1 : ∀ k, AEStronglyMeasurable (nu1 k) vol) (hb1 : ∀ k, ∀ᵐ p ∂vol, ‖nu1 k p‖ ≤ c1)
    (hm2 : ∀ k, AEStronglyMeasurable (nu2 k) vol) (hb2 : ∀ k, ∀ᵐ p ∂vol, ‖nu2 k p‖ ≤ c2)
    (hx : ∀ k, gX.beltrami (nu2 k) =ᵐ[vol] charX k • nu2 k)
    (hz : ∀ k, gZ.beltrami (nu2 k) =ᵐ[vol] charZ k • nu2 k)
    (h0 : gC.beltrami (nu2 0) =ᵐ[vol] -nu2 2) (h1 : gC.beltrami (nu2 1) =ᵐ[vol] nu2 0)
    (hA : ∀ k, gA.beltrami (nu1 k) =ᵐ[vol] -nu1 k)
    (hax : ∀ i, gX.covector (d (F i)) =ᵐ[vol] turnX i i • d (F i))
    (haz : ∀ i, gZ.covector (d (F i)) =ᵐ[vol] turnZ i i • d (F i))
    (hac : ∀ i, gC.covector (d (F i)) =ᵐ[vol] d (F (cyc i)))
    (haa : ∀ i, gA.covector (d (F i)) =ᵐ[vol] -d (F i))
    (mu : X → ℂ) (k : ℝ) (hmu : AEStronglyMeasurable mu vol) (hb : ∀ᵐ p ∂vol, ‖mu p‖ ≤ k)
    (η X0 Y : ℝ)
    (hdec : η * X0 ≤ Y → ∃ x ys : Triple,
      mu = ∑ m, x m • nu1 m + ∑ m, ys m • nu2 m ∧ ∑ m, ys m ^ 2 = Y ^ 2) :
    η * X0 ≤ Y → ∃ ys : Fin 3 → ℝ,
      (∀ j l, GradientForm.l2Form vol d hd mu k hmu hb (F j) (F l) =
        splitting (variation vol (nu2 0) (d (F 0)) (d (F 2))) ys j l) ∧
      ∑ m, ys m ^ 2 = Y ^ 2 := by
  intro hc
  obtain ⟨x, ys, hmu', hY⟩ := hdec hc
  exact ⟨ys, fun j l => l2_character_identity_ae d hd F gX gZ gC gA nu1 nu2 c1 c2 hm1 hb1
    hm2 hb2 hx hz h0 h1 hA hax haz hac haa x ys mu k hmu hb hmu' j l, hY⟩

end Bolza.CharacterIdentityAe

run_cmd do
  for n in [``Bolza.CharacterIdentityAe.halfturn_entry_ae,
      ``Bolza.CharacterIdentityAe.cycle_entry_ae,
      ``Bolza.CharacterIdentityAe.basis_entries_ae,
      ``Bolza.CharacterIdentityAe.odd_variation_zero_ae,
      ``Bolza.CharacterIdentityAe.character_core,
      ``Bolza.CharacterIdentityAe.character_identity_ae,
      ``Bolza.CharacterIdentityAe.l2_character_identity_ae,
      ``Bolza.CharacterIdentityAe.character_premise_ae] do
    let info ← Lean.getConstInfo n
    if info.type.hasSorry then Lean.throwError m!"{n}: recovery in TYPE"
    if let some value := info.value? then
      if value.hasSorry then Lean.throwError m!"{n}: recovery in VALUE"

#print axioms Bolza.CharacterIdentityAe.halfturn_entry_ae
#print axioms Bolza.CharacterIdentityAe.cycle_entry_ae
#print axioms Bolza.CharacterIdentityAe.basis_entries_ae
#print axioms Bolza.CharacterIdentityAe.odd_variation_zero_ae
#print axioms Bolza.CharacterIdentityAe.character_core
#print axioms Bolza.CharacterIdentityAe.character_identity_ae
#print axioms Bolza.CharacterIdentityAe.l2_character_identity_ae
#print axioms Bolza.CharacterIdentityAe.character_premise_ae
