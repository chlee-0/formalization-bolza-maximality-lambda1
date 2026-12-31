/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module
public import Bolza.GradientForm
public import Bolza.Octahedral

/-! Character identity on ONE frame from explicit isometry equivariance.

The argument for the first-order splitting and its kernel:
the first-order map `B(ν)_{ij} = Q₁(ν)(φ_i, φ_j)` is equivariant; `V₁` lies in its kernel by
the antipodal parity; on `V₂` the two half-turn characters and the signed cycle force
the octahedral splitting matrix with ONE coefficient β.

Here the isometries are explicit `FormPullback.Change` data (measure-preserving map,
unit phase, orientation flag). On frame covectors `a i` (in the native caller
`a i = D (F i)`):

* `halfturn_entry`, `halfturn_matrix`, `cycle_entry`: the entry relations from
  `FormPullback.variation_invariant`.
* `basis_entries`: the half-turn characters `charX`, `charZ` on `nu2 k`, the frame signs
  `turnX`, `turnZ`, the signed cycle `nu2 0 ↦ -nu2 2`, `nu2 1 ↦ nu2 0` and the frame
  permutation `cyc = (2,0,1)` give `entries (nu2 k) = splitting β (axis k)` with
  `β = variation (nu2 0) (a 0) (a 2)` (via `Octahedral.basis_classification`).
* `variation_sum`: linearity in a finite real combination of coefficients.
* `character_identity`: with `nu1 k` odd under a fourth change `gA` and an odd frame,
  EVERY `mu = ∑ x_k nu1_k + ∑ ys_k nu2_k` has frame matrix `splitting β ys`.
* `l2_character_identity`, `character_premise`: the same for `GradientForm.l2Form`;
  `character_premise` has exactly the cone premise of
  `T3NativeFrameChange.slots_character`, given a decomposition with `∑ ys² = Y²`.

Conditional and generic. NOT proved here: the four actual changes on the native surface,
the covector laws `D (R u) = g.covector (D u)` for an H1 action R with the stated frame
signs (this needs a character frame F of the actual eigenspace, i.e. the rotation
representation and antipodal parity of E, which are NOT among the inputs), the
Beltrami actions on the actual V₁/V₂ bases, the WP normalization of ys, and β ≠ 0
(the certified `B|V₂ ≠ 0` input). `example_character` only checks satisfiability (β = 0). -/
@[expose] public section
noncomputable section
set_option autoImplicit false
namespace Bolza.T3NativeCharacterIdentity
open MeasureTheory Complex
open Bolza.Octahedral Bolza.FormPullback

variable {X : Type*} [MeasurableSpace X]

/-- First-variation entries of `mu` on three frame covectors. -/
def entries (vol : Measure X) (mu : X → ℂ) (a : Fin 3 → X → ℂ) : Mat :=
  fun i j => variation vol mu (a i) (a j)

/-- Half-turn relation: a change with sign `c` on `mu` and signs `s` on the frame. -/
theorem halfturn_entry {vol : Measure X} (g : Change vol) (s : Triple) (c : ℝ)
    (hc : c * c = 1) (mu : X → ℂ) (a : Fin 3 → X → ℂ)
    (hmu : g.beltrami mu = c • mu) (ha : ∀ i, g.covector (a i) = s i • a i) (i j : Fin 3) :
    s i * s j * entries vol mu a i j = c * entries vol mu a i j := by
  have h := variation_invariant g mu (a i) (a j)
  rw [hmu, ha i, ha j, variation_smul] at h
  unfold entries
  calc s i * s j * variation vol mu (a i) (a j)
      = (c * c) * s i * s j * variation vol mu (a i) (a j) := by rw [hc]; ring
    _ = c * ((c * s i * s j) * variation vol mu (a i) (a j)) := by ring
    _ = c * variation vol mu (a i) (a j) := by rw [h]

theorem halfturn_matrix {vol : Measure X} (g : Change vol) (d : Triple) (c : ℝ)
    (hc : c * c = 1) (mu : X → ℂ) (a : Fin 3 → X → ℂ)
    (hmu : g.beltrami mu = c • mu) (ha : ∀ i, g.covector (a i) = d i • a i) :
    Matrix.diagonal d * entries vol mu a * Matrix.diagonal d = c • entries vol mu a := by
  ext i j
  have h := halfturn_entry g d c hc mu a hmu ha i j
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.smul_apply, smul_eq_mul, ← h]
  ring

theorem turnX_diag : turnX = Matrix.diagonal (fun i => turnX i i) := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

theorem turnZ_diag : turnZ = Matrix.diagonal (fun i => turnZ i i) := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

theorem charX_sq (k : Fin 3) : charX k * charX k = 1 := by
  fin_cases k <;> norm_num [charX]

theorem charZ_sq (k : Fin 3) : charZ k * charZ k = 1 := by
  fin_cases k <;> norm_num [charZ]

/-- The frame permutation of the cyclic change: `a i ↦ a (σ i)` with `σ = (2,0,1)`. -/
def cyc : Fin 3 → Fin 3 := ![2, 0, 1]

theorem cycle_entry {vol : Measure X} (g : Change vol) (mu nu : X → ℂ) (c : ℝ)
    (a : Fin 3 → X → ℂ) (hmu : g.beltrami mu = c • nu)
    (ha : ∀ i, g.covector (a i) = a (cyc i)) (i j : Fin 3) :
    entries vol mu a i j = c * entries vol nu a (cyc i) (cyc j) := by
  have h := variation_invariant g mu (a i) (a j)
  rw [hmu, ha i, ha j] at h
  have hs := variation_smul vol c 1 1 nu (a (cyc i)) (a (cyc j))
  simp only [one_smul, mul_one] at hs
  unfold entries
  rw [← h, hs]

/-- Equivariance gives the octahedral splitting matrix on every basis coefficient. -/
theorem basis_entries {vol : Measure X} (gX gZ gC : Change vol)
    (nu : Fin 3 → X → ℂ) (a : Fin 3 → X → ℂ)
    (hx : ∀ k, gX.beltrami (nu k) = charX k • nu k)
    (hz : ∀ k, gZ.beltrami (nu k) = charZ k • nu k)
    (h0 : gC.beltrami (nu 0) = -nu 2) (h1 : gC.beltrami (nu 1) = nu 0)
    (hax : ∀ i, gX.covector (a i) = turnX i i • a i)
    (haz : ∀ i, gZ.covector (a i) = turnZ i i • a i)
    (hac : ∀ i, gC.covector (a i) = a (cyc i)) :
    ∀ k, entries vol (nu k) a = splitting (entries vol (nu 0) a 0 2) (axis k) := by
  have hs : ∀ k, (entries vol (nu k) a).IsHermitian := by
    intro k
    rw [Matrix.isHermitian_iff_isSymm]
    ext i j
    exact variation_symm vol (nu k) (a j) (a i)
  have hxm : ∀ k, turnX * entries vol (nu k) a * turnX = charX k • entries vol (nu k) a :=
    fun k => by
      rw [turnX_diag]
      exact halfturn_matrix gX _ (charX k) (charX_sq k) (nu k) a (hx k) hax
  have hzm : ∀ k, turnZ * entries vol (nu k) a * turnZ = charZ k • entries vol (nu k) a :=
    fun k => by
      rw [turnZ_diag]
      exact halfturn_matrix gZ _ (charZ k) (charZ_sq k) (nu k) a (hz k) haz
  have hc0 : cycle.transpose * entries vol (nu 0) a * cycle = -entries vol (nu 2) a := by
    have h := cycle_entry gC (nu 0) (nu 2) (-1) a (by rw [h0, neg_one_smul]) hac
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [cycle, cyc, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_succ, h]
  have hc1 : cycle.transpose * entries vol (nu 1) a * cycle = entries vol (nu 0) a := by
    have h := cycle_entry gC (nu 1) (nu 0) 1 a (by rw [h1, one_smul]) hac
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [cycle, cyc, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_succ, h]
  exact basis_classification (fun k => entries vol (nu k) a) hs hxm hzm hc0 hc1

/-- Linearity of the first variation in a finite real combination of coefficients. -/
theorem variation_sum {ι : Type*} (vol : Measure X) (s : Finset ι) (c : ι → ℝ)
    (mu : ι → X → ℂ) (a b : X → ℂ)
    (hi : ∀ k ∈ s, Integrable (fun x => (mu k x * a x * b x).re) vol) :
    variation vol (∑ k ∈ s, c k • mu k) a b = ∑ k ∈ s, c k * variation vol (mu k) a b := by
  have he : (fun x => ((∑ k ∈ s, c k • mu k) x * a x * b x).re) =
      fun x => ∑ k ∈ s, c k * (mu k x * a x * b x).re := by
    funext x
    rw [Finset.sum_apply, Finset.sum_mul, Finset.sum_mul, Complex.re_sum]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [Pi.smul_apply, smul_mul_assoc, smul_mul_assoc, Complex.smul_re, smul_eq_mul]
  unfold variation
  rw [he, integral_finsetSum _ (fun k hk => (hi k hk).const_mul (c k)), Finset.mul_sum]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [integral_const_mul]
  ring

theorem splitting_sum (β : ℝ) (y : Triple) (i j : Fin 3) :
    ∑ k, y k * splitting β (axis k) i j = splitting β y i j := by
  fin_cases i <;> fin_cases j <;>
    simp [splitting, axis, Pi.single_apply] <;> ring

/-- Character identity. `nu1` is odd under `gA` with an odd frame (antipodal mechanism);
`nu2` carries the two half-turn characters and the signed cycle. For EVERY combination
`mu = ∑ x_k nu1_k + ∑ ys_k nu2_k`, the frame matrix of the first variation is
`splitting β ys` with `β = variation (nu2 0) (a 0) (a 2)`. -/
theorem character_identity {vol : Measure X} (gX gZ gC gA : Change vol)
    (nu1 nu2 : Fin 3 → X → ℂ) (a : Fin 3 → X → ℂ)
    (hx : ∀ k, gX.beltrami (nu2 k) = charX k • nu2 k)
    (hz : ∀ k, gZ.beltrami (nu2 k) = charZ k • nu2 k)
    (h0 : gC.beltrami (nu2 0) = -nu2 2) (h1 : gC.beltrami (nu2 1) = nu2 0)
    (hA : ∀ k, gA.beltrami (nu1 k) = -nu1 k)
    (hax : ∀ i, gX.covector (a i) = turnX i i • a i)
    (haz : ∀ i, gZ.covector (a i) = turnZ i i • a i)
    (hac : ∀ i, gC.covector (a i) = a (cyc i))
    (haa : ∀ i, gA.covector (a i) = -a i)
    (hi1 : ∀ k i j, Integrable (fun x => (nu1 k x * a i x * a j x).re) vol)
    (hi2 : ∀ k i j, Integrable (fun x => (nu2 k x * a i x * a j x).re) vol)
    (x ys : Triple) (mu : X → ℂ)
    (hmu : mu = ∑ k, x k • nu1 k + ∑ k, ys k • nu2 k) (i j : Fin 3) :
    variation vol mu (a i) (a j) =
      splitting (variation vol (nu2 0) (a 0) (a 2)) ys i j := by
  have hsplit := basis_entries gX gZ gC nu2 a hx hz h0 h1 hax haz hac
  have hodd : ∀ k, variation vol (nu1 k) (a i) (a j) = 0 := fun k =>
    odd_variation_zero gA (nu1 k) (a i) (a j) (hA k) (haa i) (haa j)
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

/-- The same identity for the actual integral form `GradientForm.l2Form` on a frame `F`
of a test space, with integrability from L∞ bounds on the basis coefficients. -/
theorem l2_character_identity {V : Type*} [AddCommGroup V] [Module ℝ V] {vol : Measure X}
    (d : V →ₗ[ℝ] (X → ℂ)) (hd : ∀ u, MemLp (d u) 2 vol) (F : Fin 3 → V)
    (gX gZ gC gA : Change vol) (nu1 nu2 : Fin 3 → X → ℂ) (c1 c2 : ℝ)
    (hm1 : ∀ k, AEStronglyMeasurable (nu1 k) vol) (hb1 : ∀ k, ∀ᵐ p ∂vol, ‖nu1 k p‖ ≤ c1)
    (hm2 : ∀ k, AEStronglyMeasurable (nu2 k) vol) (hb2 : ∀ k, ∀ᵐ p ∂vol, ‖nu2 k p‖ ≤ c2)
    (hx : ∀ k, gX.beltrami (nu2 k) = charX k • nu2 k)
    (hz : ∀ k, gZ.beltrami (nu2 k) = charZ k • nu2 k)
    (h0 : gC.beltrami (nu2 0) = -nu2 2) (h1 : gC.beltrami (nu2 1) = nu2 0)
    (hA : ∀ k, gA.beltrami (nu1 k) = -nu1 k)
    (hax : ∀ i, gX.covector (d (F i)) = turnX i i • d (F i))
    (haz : ∀ i, gZ.covector (d (F i)) = turnZ i i • d (F i))
    (hac : ∀ i, gC.covector (d (F i)) = d (F (cyc i)))
    (haa : ∀ i, gA.covector (d (F i)) = -d (F i))
    (x ys : Triple) (mu : X → ℂ) (k : ℝ) (hmu : AEStronglyMeasurable mu vol)
    (hb : ∀ᵐ p ∂vol, ‖mu p‖ ≤ k)
    (hdec : mu = ∑ m, x m • nu1 m + ∑ m, ys m • nu2 m) (j l : Fin 3) :
    GradientForm.l2Form vol d hd mu k hmu hb (F j) (F l) =
      splitting (variation vol (nu2 0) (d (F 0)) (d (F 2))) ys j l := by
  show variation vol mu (d (F j)) (d (F l)) = _
  exact character_identity gX gZ gC gA nu1 nu2 (fun i => d (F i)) hx hz h0 h1 hA hax haz hac
    haa (fun m i i' => GradientForm.variation_integrable (hm1 m) (hb1 m) (hd _) (hd _))
    (fun m i i' => GradientForm.variation_integrable (hm2 m) (hb2 m) (hd _) (hd _))
    x ys mu hdec j l

/-- The cone premise of `T3NativeFrameChange.slots_character` in its exact form, from the
equivariance data and a decomposition of the direction with `∑ ys² = Y²` in the cone. -/
theorem character_premise {V : Type*} [AddCommGroup V] [Module ℝ V] {vol : Measure X}
    (d : V →ₗ[ℝ] (X → ℂ)) (hd : ∀ u, MemLp (d u) 2 vol) (F : Fin 3 → V)
    (gX gZ gC gA : Change vol) (nu1 nu2 : Fin 3 → X → ℂ) (c1 c2 : ℝ)
    (hm1 : ∀ k, AEStronglyMeasurable (nu1 k) vol) (hb1 : ∀ k, ∀ᵐ p ∂vol, ‖nu1 k p‖ ≤ c1)
    (hm2 : ∀ k, AEStronglyMeasurable (nu2 k) vol) (hb2 : ∀ k, ∀ᵐ p ∂vol, ‖nu2 k p‖ ≤ c2)
    (hx : ∀ k, gX.beltrami (nu2 k) = charX k • nu2 k)
    (hz : ∀ k, gZ.beltrami (nu2 k) = charZ k • nu2 k)
    (h0 : gC.beltrami (nu2 0) = -nu2 2) (h1 : gC.beltrami (nu2 1) = nu2 0)
    (hA : ∀ k, gA.beltrami (nu1 k) = -nu1 k)
    (hax : ∀ i, gX.covector (d (F i)) = turnX i i • d (F i))
    (haz : ∀ i, gZ.covector (d (F i)) = turnZ i i • d (F i))
    (hac : ∀ i, gC.covector (d (F i)) = d (F (cyc i)))
    (haa : ∀ i, gA.covector (d (F i)) = -d (F i))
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
  exact ⟨ys, fun j l => l2_character_identity d hd F gX gZ gC gA nu1 nu2 c1 c2 hm1 hb1 hm2
    hb2 hx hz h0 h1 hA hax haz hac haa x ys mu k hmu hb hmu' j l, hY⟩

theorem beltrami_zero {vol : Measure X} (g : Change vol) : g.beltrami 0 = 0 := by
  funext p
  simp only [Change.beltrami, Pi.zero_apply]
  cases g.anti <;> simp [twist]

theorem covector_zero {vol : Measure X} (g : Change vol) : g.covector 0 = 0 := by
  funext p
  simp only [Change.covector, Pi.zero_apply]
  cases g.anti <;> simp [twist]

/-- Satisfiability of every hypothesis (zero data, identity changes). This is a consistency
check only; it has β = 0 and is not a nonvacuous splitting instance. -/
theorem example_character :
    let vol := Measure.dirac (0 : ℝ)
    ∀ i j : Fin 3, variation vol 0 ((fun _ : Fin 3 => (0 : ℝ → ℂ)) i)
      ((fun _ : Fin 3 => (0 : ℝ → ℂ)) j) =
      splitting (variation vol (0 : ℝ → ℂ) 0 0) 0 i j := by
  intro vol
  let g := constantChange vol 1 (by norm_num [Complex.normSq]) false
  exact character_identity g g g g (fun _ => 0) (fun _ => 0) (fun _ => 0)
    (fun _ => by rw [beltrami_zero, smul_zero]) (fun _ => by rw [beltrami_zero, smul_zero])
    (by rw [beltrami_zero, neg_zero]) (beltrami_zero g)
    (fun _ => by rw [beltrami_zero, neg_zero])
    (fun _ => by rw [covector_zero, smul_zero]) (fun _ => by rw [covector_zero, smul_zero])
    (fun _ => covector_zero g) (fun _ => by rw [covector_zero, neg_zero])
    (fun _ _ _ => by simp) (fun _ _ _ => by simp) 0 0 0 (by simp)

end Bolza.T3NativeCharacterIdentity

run_cmd do
  for n in [``Bolza.T3NativeCharacterIdentity.basis_entries,
      ``Bolza.T3NativeCharacterIdentity.variation_sum,
      ``Bolza.T3NativeCharacterIdentity.character_identity,
      ``Bolza.T3NativeCharacterIdentity.l2_character_identity,
      ``Bolza.T3NativeCharacterIdentity.character_premise,
      ``Bolza.T3NativeCharacterIdentity.example_character] do
    let info ← Lean.getConstInfo n
    if info.type.hasSorry then Lean.throwError m!"{n}: recovery in TYPE"
    if let some value := info.value? then
      if value.hasSorry then Lean.throwError m!"{n}: recovery in VALUE"

#print axioms Bolza.T3NativeCharacterIdentity.basis_entries
#print axioms Bolza.T3NativeCharacterIdentity.variation_sum
#print axioms Bolza.T3NativeCharacterIdentity.character_identity
#print axioms Bolza.T3NativeCharacterIdentity.l2_character_identity
#print axioms Bolza.T3NativeCharacterIdentity.character_premise
#print axioms Bolza.T3NativeCharacterIdentity.example_character
