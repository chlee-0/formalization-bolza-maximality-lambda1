/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ChartPullback
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

@[expose] public section
noncomputable section
namespace Bolza.FormPullback
open Complex MeasureTheory
open scoped ComplexConjugate ENNReal

def twist (anti : Bool) (z : ℂ) : ℂ := if anti then conj z else z

theorem phase_cancel (p : ℂ) (hp : normSq p = 1) : (conj p) ^ 2 * p ^ 2 = 1 := by
  have he : conj p * p = 1 := by rw [← normSq_eq_conj_mul_self, hp]; rfl
  calc
    _ = (conj p * p) ^ 2 := by ring
    _ = 1 := by rw [he]; norm_num

theorem phase_variation (p mu a b : ℂ) (hp : normSq p = 1) :
    mu * (conj p) ^ 2 * (a * p) * (b * p) = mu * a * b := by
  calc
    _ = (mu * a * b) * ((conj p) ^ 2 * p ^ 2) := by ring
    _ = _ := by rw [phase_cancel p hp, mul_one]

theorem phase_wp (p mu nu : ℂ) (hp : normSq p = 1) :
    (mu * (conj p) ^ 2) * conj (nu * (conj p) ^ 2) = mu * conj nu := by
  simp only [map_mul, map_pow, conj_conj]
  calc
    _ = (mu * conj nu) * ((conj p) ^ 2 * p ^ 2) := by ring
    _ = _ := by rw [phase_cancel p hp, mul_one]

variable {X : Type*} [MeasurableSpace X]

/-- Explicit transport data in orthonormal coefficient frames. No form-invariance
or spectral conclusion is a field. The surface adapter must construct these data. -/
structure Change (vol : Measure X) where
  map : X ≃ᵐ X
  preserving : MeasurePreserving map vol vol
  phase : X → ℂ
  unit : ∀ᵐ x ∂vol, normSq (phase x) = 1
  anti : Bool

def Change.covector {vol : Measure X} (g : Change vol) (a : X → ℂ) : X → ℂ :=
  fun x => twist g.anti (a (g.map x)) * g.phase x

def Change.beltrami {vol : Measure X} (g : Change vol) (mu : X → ℂ) : X → ℂ :=
  fun x => twist g.anti (mu (g.map x)) * (conj (g.phase x)) ^ 2

/-- Real WP pairing with the actual volume measure as an argument. -/
def wp (vol : Measure X) (mu nu : X → ℂ) : ℝ :=
  ∫ x, (mu x * conj (nu x)).re ∂vol

/-- In orthonormal frames a=f_z/sqrt(rho), so this is exactly the source
-8 Re ∫ mu f_z g_z d²z, using dA=rho d²z. The gradient adapter remains explicit. -/
def variation (vol : Measure X) (mu a b : X → ℂ) : ℝ :=
  -8 * ∫ x, (mu x * a x * b x).re ∂vol

theorem wp_invariant {vol : Measure X} (g : Change vol) (mu nu : X → ℂ) :
    wp vol (g.beltrami mu) (g.beltrami nu) = wp vol mu nu := by
  unfold wp
  calc
    _ = ∫ x, (mu (g.map x) * conj (nu (g.map x))).re ∂vol := by
      apply integral_congr_ae
      filter_upwards [g.unit] with x hx
      dsimp [Change.beltrami]
      rw [phase_wp _ _ _ hx]
      cases g.anti <;> simp [twist, map_mul]
    _ = _ := g.preserving.integral_comp' (fun x => (mu x * conj (nu x)).re)

theorem variation_invariant {vol : Measure X} (g : Change vol) (mu a b : X → ℂ) :
    variation vol (g.beltrami mu) (g.covector a) (g.covector b) =
      variation vol mu a b := by
  unfold variation
  congr 1
  calc
    _ = ∫ x, (mu (g.map x) * a (g.map x) * b (g.map x)).re ∂vol := by
      apply integral_congr_ae
      filter_upwards [g.unit] with x hx
      dsimp [Change.beltrami, Change.covector]
      rw [phase_variation _ _ _ _ hx]
      cases g.anti <;> simp [twist, ← map_mul]
    _ = _ := g.preserving.integral_comp' (fun x => (mu x * a x * b x).re)

theorem wp_smul (vol : Measure X) (r s : ℝ) (mu nu : X → ℂ) :
    wp vol (r • mu) (s • nu) = r * s * wp vol mu nu := by
  have he : (fun x => ((r • mu) x * conj ((s • nu) x)).re) =
      (fun x => (r * s) * (mu x * conj (nu x)).re) := by
    funext x
    simp [Complex.real_smul, Complex.mul_re]
    <;> ring
  unfold wp
  rw [he, integral_const_mul]

theorem wp_neg_left (vol : Measure X) (mu nu : X → ℂ) :
    wp vol (-mu) nu = -wp vol mu nu := by
  simpa using wp_smul vol (-1) 1 mu nu

theorem wp_neg_right (vol : Measure X) (mu nu : X → ℂ) :
    wp vol mu (-nu) = -wp vol mu nu := by
  simpa using wp_smul vol 1 (-1) mu nu

def gram (vol : Measure X) (mu : Fin 3 → X → ℂ) : Bolza.Octahedral.Mat :=
  fun i j => wp vol (mu i) (mu j)

theorem gram_halfturn {vol : Measure X} (g : Change vol) (r : Bolza.Octahedral.Triple)
    (mu : Fin 3 → X → ℂ) (hact : ∀ k, g.beltrami (mu k) = r k • mu k) :
    Matrix.diagonal r * gram vol mu * Matrix.diagonal r = gram vol mu := by
  ext i j
  have hi := wp_invariant g (mu i) (mu j)
  rw [hact i, hact j, wp_smul] at hi
  simpa [gram, Matrix.mul_apply, Matrix.diagonal_apply, mul_assoc,
    mul_left_comm, mul_comm] using hi

theorem gram_cycle {vol : Measure X} (g : Change vol) (mu : Fin 3 → X → ℂ)
    (h0 : g.beltrami (mu 0) = -mu 2) (h1 : g.beltrami (mu 1) = mu 0)
    (h2 : g.beltrami (mu 2) = -mu 1) :
    Bolza.Octahedral.sourceCycle * gram vol mu * Bolza.Octahedral.sourceCycle.transpose =
      gram vol mu := by
  ext i j
  have hi := wp_invariant g (mu i) (mu j)
  fin_cases i <;> fin_cases j <;>
    simpa [Bolza.Octahedral.sourceCycle, gram, Matrix.mul_apply, Matrix.vecMul,
      dotProduct, Matrix.transpose_apply, Fin.sum_univ_succ,
      h0, h1, h2, wp_neg_left, wp_neg_right] using hi

/-- The scalar WP Gram is now derived from explicit integral transport and the
source basis action, instead of assumed as a matrix invariance input. -/
theorem gram_scalar {vol : Measure X} (gX gZ gC : Change vol) (mu : Fin 3 → X → ℂ)
    (hx : ∀ k, gX.beltrami (mu k) = Bolza.Octahedral.charX k • mu k)
    (hz : ∀ k, gZ.beltrami (mu k) = Bolza.Octahedral.charZ k • mu k)
    (h0 : gC.beltrami (mu 0) = -mu 2) (h1 : gC.beltrami (mu 1) = mu 0)
    (h2 : gC.beltrami (mu 2) = -mu 1) :
    gram vol mu = wp vol (mu 0) (mu 0) • (1 : Bolza.Octahedral.Mat) :=
  Bolza.Octahedral.invariant_gram _ (gram_halfturn gX _ mu hx)
    (gram_halfturn gZ _ mu hz) (gram_cycle gC mu h0 h1 h2)

/-- Surface-to-quotient WP factor from the actual pushforward-measure identity.
This input is about volume, not an assumed norm comparison. -/
theorem wp_double_cover {Y : Type*} [MeasurableSpace Y] (volX : Measure X) (volY : Measure Y)
    (pi : X → Y) (hpi : Measurable pi)
    (hvol : Measure.map pi volX = (2 : ℝ≥0∞) • volY) (mu nu : Y → ℂ)
    (hf : StronglyMeasurable (fun y => (mu y * conj (nu y)).re)) :
    wp volX (mu ∘ pi) (nu ∘ pi) = 2 * wp volY mu nu := by
  unfold wp
  change (∫ x, (mu (pi x) * conj (nu (pi x))).re ∂volX) = _
  rw [← integral_map_of_stronglyMeasurable hpi hf, hvol, integral_smul_measure]
  norm_num

/-- The actual lifted Beltrami coefficients may carry frame phases. Their WP
product cancels those phases before the double-cover measure comparison. -/
theorem wp_cover_lift {Y : Type*} [MeasurableSpace Y] (volX : Measure X) (volY : Measure Y)
    (pi : X → Y) (hpi : Measurable pi)
    (hvol : Measure.map pi volX = (2 : ℝ≥0∞) • volY) (mu nu : Y → ℂ)
    (hf : StronglyMeasurable (fun y => (mu y * conj (nu y)).re))
    (p : X → ℂ) (hp : ∀ᵐ x ∂volX, normSq (p x) = 1) :
    wp volX (fun x => mu (pi x) * (conj (p x)) ^ 2)
      (fun x => nu (pi x) * (conj (p x)) ^ 2) = 2 * wp volY mu nu := by
  calc
    _ = wp volX (mu ∘ pi) (nu ∘ pi) := by
      unfold wp
      apply integral_congr_ae
      filter_upwards [hp] with x hx
      exact congrArg Complex.re (phase_wp (p x) (mu (pi x)) (nu (pi x)) hx)
    _ = _ := wp_double_cover volX volY pi hpi hvol mu nu hf

theorem variation_smul (vol : Measure X) (r s t : ℝ) (mu a b : X → ℂ) :
    variation vol (r • mu) (s • a) (t • b) = (r * s * t) * variation vol mu a b := by
  have he : (fun x => ((r • mu) x * (s • a) x * (t • b) x).re) =
      (fun x => (r * s * t) * (mu x * a x * b x).re) := by
    funext x
    simp [Complex.real_smul, Complex.mul_re, Complex.mul_im]
    <;> ring
  unfold variation
  rw [he, integral_const_mul]
  ring

/-- The antipodal odd/even mechanism: invariance plus three odd inputs forces
the first-variation pairing to vanish, rather than assuming a kernel conclusion. -/
theorem odd_variation_zero {vol : Measure X} (g : Change vol) (mu a b : X → ℂ)
    (hmu : g.beltrami mu = -mu) (ha : g.covector a = -a) (hb : g.covector b = -b) :
    variation vol mu a b = 0 := by
  have hi := variation_invariant g mu a b
  rw [hmu, ha, hb] at hi
  have hn := variation_smul vol (-1) (-1) (-1) mu a b
  simp only [neg_one_smul] at hn
  linarith

theorem variation_symm (vol : Measure X) (mu a b : X → ℂ) :
    variation vol mu a b = variation vol mu b a := by
  unfold variation
  congr 1
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun x => congrArg Complex.re (by ring))

theorem variation_add_left (vol : Measure X) (mu a b c : X → ℂ)
    (ha : Integrable (fun x => (mu x * a x * c x).re) vol)
    (hb : Integrable (fun x => (mu x * b x * c x).re) vol) :
    variation vol mu (a + b) c = variation vol mu a c + variation vol mu b c := by
  have he : (fun x => (mu x * (a + b) x * c x).re) =
      (fun x => (mu x * a x * c x).re + (mu x * b x * c x).re) := by
    funext x
    simp [mul_add, add_mul]
  unfold variation
  rw [he, integral_add ha hb]
  ring

theorem variation_add_right (vol : Measure X) (mu a b c : X → ℂ)
    (hb : Integrable (fun x => (mu x * a x * b x).re) vol)
    (hc : Integrable (fun x => (mu x * a x * c x).re) vol) :
    variation vol mu a (b + c) = variation vol mu a b + variation vol mu a c := by
  have he : (fun x => (mu x * a x * (b + c) x).re) =
      (fun x => (mu x * a x * b x).re + (mu x * a x * c x).re) := by
    funext x
    simp [mul_add]
  unfold variation
  rw [he, integral_add hb hc]
  ring

/-- A genuine bilinear form on a specified test space. Pair-product integrability
is required for additivity; the undefined-integral convention is not used to
assert bilinearity on arbitrary coefficient functions. -/
def form {V : Type*} [AddCommGroup V] [Module ℝ V] (vol : Measure X)
    (d : V →ₗ[ℝ] (X → ℂ)) (mu : X → ℂ)
    (hint : ∀ u v, Integrable (fun x => (mu x * d u x * d v x).re) vol) :
    V →ₗ[ℝ] V →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun u v => variation vol mu (d u) (d v))
    (by intro u v w; rw [map_add]; exact variation_add_left vol mu _ _ _ (hint u w) (hint v w))
    (by intro r u v; rw [map_smul]; simpa using variation_smul vol 1 r 1 mu (d u) (d v))
    (by intro u v w; rw [map_add]; exact variation_add_right vol mu _ _ _ (hint u v) (hint u w))
    (by intro r u v; rw [map_smul]; simpa using variation_smul vol 1 1 r mu (d u) (d v))

theorem form_symm {V : Type*} [AddCommGroup V] [Module ℝ V] (vol : Measure X)
    (d : V →ₗ[ℝ] (X → ℂ)) (mu : X → ℂ)
    (hint : ∀ u v, Integrable (fun x => (mu x * d u x * d v x).re) vol) (u v : V) :
    form vol d mu hint u v = form vol d mu hint v u :=
  variation_symm vol mu (d u) (d v)

theorem form_invariant {V : Type*} [AddCommGroup V] [Module ℝ V] {vol : Measure X}
    (g : Change vol) (d : V →ₗ[ℝ] (X → ℂ)) (R : V →ₗ[ℝ] V) (mu : X → ℂ)
    (hint : ∀ u v, Integrable (fun x => (mu x * d u x * d v x).re) vol)
    (hint' : ∀ u v, Integrable (fun x => (g.beltrami mu x * d u x * d v x).re) vol)
    (hd : ∀ u, d (R u) = g.covector (d u)) (u v : V) :
    form vol d (g.beltrami mu) hint' (R u) (R v) = form vol d mu hint u v := by
  change variation vol (g.beltrami mu) (d (R u)) (d (R v)) = _
  rw [hd u, hd v]
  exact variation_invariant g mu (d u) (d v)

/-- Vanishing of the whole first-variation form follows from the stated parity
of its coefficient and every test covector; no kernel field is assumed. -/
theorem form_zero_of_odd {V : Type*} [AddCommGroup V] [Module ℝ V] {vol : Measure X}
    (g : Change vol) (d : V →ₗ[ℝ] (X → ℂ)) (mu : X → ℂ)
    (hint : ∀ u v, Integrable (fun x => (mu x * d u x * d v x).re) vol)
    (hmu : g.beltrami mu = -mu) (hd : ∀ u, g.covector (d u) = -d u) :
    form vol d mu hint = 0 := by
  ext u v
  exact odd_variation_zero g mu (d u) (d v) hmu (hd u) (hd v)

def constantChange (vol : Measure X) (p : ℂ) (hp : normSq p = 1) (anti : Bool) :
    Change vol where
  map := MeasurableEquiv.refl X
  preserving := { measurable := measurable_id, map_eq := by change Measure.map id vol = vol; exact Measure.map_id }
  phase := fun _ => p
  unit := Filter.Eventually.of_forall (fun _ => hp)
  anti := anti

/-- Nonzero integrals: these are not consequences of nonintegrability or a zero measure. -/
theorem dirac_model :
    wp (Measure.dirac (0 : ℝ)) (fun _ => 1) (fun _ => 1) = 1 ∧
      variation (Measure.dirac (0 : ℝ)) (fun _ => 1) (fun _ => 1) (fun _ => 1) = -8 := by
  simp [wp, variation]

theorem phase_model :
    let vol := Measure.dirac (0 : ℝ)
    let g := constantChange vol I (by norm_num [normSq]) false
    variation vol (g.beltrami (fun _ => 1)) (g.covector (fun _ => 1))
      (g.covector (fun _ => 1)) = -8 := by
  dsimp only
  rw [variation_invariant]
  simp [variation]

theorem anti_model :
    let vol := Measure.dirac (0 : ℝ)
    let g := constantChange vol 1 (by norm_num [normSq]) true
    variation vol (g.beltrami (fun _ => I)) (g.covector (fun _ => I))
      (g.covector (fun _ => 1)) = 8 := by
  dsimp only
  rw [variation_invariant]
  simp [variation, I_mul_I]

theorem odd_model : variation (Measure.dirac (0 : ℝ))
    (fun _ => I) (fun _ => I) (fun _ => I) = 0 := by
  let g := constantChange (Measure.dirac (0 : ℝ)) 1 (by norm_num [normSq]) true
  apply odd_variation_zero g
  all_goals funext x; simp [g, constantChange, Change.beltrami, Change.covector, twist]

def constantGradient : ℂ →ₗ[ℝ] (ℝ → ℂ) where
  toFun := fun u _ => u
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

theorem form_model :
    form (Measure.dirac (0 : ℝ)) constantGradient (fun _ => 1)
      (by intro u v; exact integrable_const (μ := Measure.dirac (0 : ℝ)) ((1 * u * v).re)) 1 1 = -8 := by
  change variation (Measure.dirac (0 : ℝ)) (fun _ => 1) (fun _ => 1) (fun _ => 1) = -8
  simp [variation]

theorem double_cover_model :
    wp ((2 : ℝ≥0∞) • Measure.dirac (0 : ℝ)) (fun _ => 1) (fun _ => 1) = 2 := by
  have h := wp_double_cover ((2 : ℝ≥0∞) • Measure.dirac (0 : ℝ))
    (Measure.dirac (0 : ℝ)) id measurable_id (by simp) (fun _ => 1) (fun _ => 1)
    stronglyMeasurable_const
  simpa [wp] using h

end Bolza.FormPullback
