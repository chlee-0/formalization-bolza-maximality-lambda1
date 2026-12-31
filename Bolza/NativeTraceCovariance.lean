/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module
public import Bolza.NativeRotationCoordinates
public import Bolza.NativeDirectionalEnergy
public import Bolza.NativeCorrectorIdentification
public import Bolza.NativeDirectionScale
public import Bolza.NativeCharacterPremise
public import Bolza.NativeReferenceLoads
public import Bolza.FormCharacterFrame

/-! Transport of the physical quadratic trace under the native signed actions. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.NativeTraceCovariance

open GluedCurve MeasureTheory Complex TraceQuadSlot FormPullback
open GeneratorTransport NativeDirectionalEnergy
open scoped BigOperators ENNReal Manifold ContDiff ComplexConjugate

def signedDirection (σ : Equiv.Perm (Fin 3)) (s t : Fin 3 → ℝ) (q : K) : K :=
  (fun i => s (σ.symm i) * q.1 (σ.symm i), fun i => t (σ.symm i) * q.2 (σ.symm i))

/-- Read the cycle sign at the input axis of each output slot. -/
def cycleSign (i : Fin 3) : ℝ := Generator.cycle.sign ((axes .cycle).symm i)

theorem cycleSign_sq (i : Fin 3) : cycleSign i ^ 2 = 1 := by
  fin_cases i <;> norm_num [cycleSign, axes, Generator.sign]

theorem generator_directions (q : K) :
    signedDirection (axes .negation) Generator.negation.sign Generator.negation.sign q = sflip s01 q ∧
    signedDirection (axes .reciprocal) Generator.reciprocal.sign Generator.reciprocal.sign
      (signedDirection (axes .negation) Generator.negation.sign Generator.negation.sign q) = sflip s02 q ∧
    signedDirection (axes .cycle) Generator.cycle.sign Generator.cycle.sign q = rot cycleSign cycleSign q := by
  refine ⟨?_, ?_, ?_⟩
  · apply Prod.ext <;> funext i <;> fin_cases i <;> rfl
  · apply Prod.ext <;> funext i <;> fin_cases i <;>
      norm_num [signedDirection, axes, Generator.sign, Octahedral.charX, Octahedral.charZ,
        sflip, s02, Pi.mul_apply]
  · rfl

theorem antipodal_direction (q : K) :
    signedDirection (Equiv.refl _) (fun _ => -1) (fun _ => 1) q = anti q := by
  apply Prod.ext <;> funext i <;> simp [signedDirection, anti]

section Literal

open T3MultipletBaseline

local notation "coord" => SphereGeneratorAction.coordinates

theorem coordinates_even_pow (g : Generator) (p : Space) (i : Fin 3) (n : ℕ) :
    coord (g.homeomorph p) i ^ (2 * n) = coord p (axes g i) ^ (2 * n) := by
  rw [coordinates_action, pow_mul, mul_pow, trialSign_sq, one_mul, ← pow_mul]

theorem branch_action (g : Generator) (p : Space) (i : Fin 3) :
    EquivariantRegularity.branchFactor i (g.homeomorph p) =
      EquivariantRegularity.branchFactor (axes g i) p := by
  simpa only [EquivariantRegularity.branchFactor, Nat.mul_one] using
    congrArg (fun u : ℝ => Real.sqrt (1 - u)) (coordinates_even_pow g p i 1)

theorem envelope_action (g : Generator) (p : Space) (n : Fin 2) :
    envelope n (g.homeomorph p) = envelope n p := by
  have h4 : sigma4 (g.homeomorph p) = sigma4 p := by
    unfold sigma4
    change coord (g.homeomorph p) 1 ^ (2 * 2) + coord (g.homeomorph p) 2 ^ (2 * 2) +
      coord (g.homeomorph p) 0 ^ (2 * 2) = _
    simp only [coordinates_even_pow]
    cases g <;> norm_num [axes] <;> ring
  have h6 : sigma6 (g.homeomorph p) = sigma6 p := by
    have h := fun i => coordinates_even_pow g p i 1
    simp only [Nat.mul_one] at h
    simp only [sigma6, h]
    cases g <;> norm_num [axes] <;> ring
  have hb : beta (g.homeomorph p) = beta p := by
    simp only [beta, branch_action]
    cases g <;> norm_num [axes] <;> ring
  simp only [envelope, invariantRow, h4, h6, hb]

/-- The common even-power sums in the source doublet. -/
def doubletAxis (p : Space) (i : Fin 3) : ℝ :=
  ∑ n : Fin 2, coord p i ^ (2 * (n.val + 1)) * envelope n p

theorem doubletAxis_action (g : Generator) (p : Space) (i : Fin 3) :
    doubletAxis (g.homeomorph p) i = doubletAxis p (axes g i) := by
  simp only [doubletAxis, coordinates_even_pow, envelope_action]

theorem doublet_zero (p : Space) :
    doubletRaw p 0 = doubletAxis p 1 - doubletAxis p 2 := by
  simp only [doubletRaw, doubletGenerator, ite_true, doubletAxis, sub_mul, Finset.sum_sub_distrib]

theorem doublet_plus_minus (p : Space) :
    (1 / 2) * doubletRaw p 0 + (Real.sqrt 3 / 2) * doubletRaw p 1 =
      doubletAxis p 0 - doubletAxis p 2 ∧
    (1 / 2) * doubletRaw p 0 - (Real.sqrt 3 / 2) * doubletRaw p 1 =
      doubletAxis p 1 - doubletAxis p 0 := by
  have hthree : Real.sqrt 3 ≠ 0 := by positivity
  have h1 : Real.sqrt 3 * doubletRaw p 1 =
      2 * doubletAxis p 0 - doubletAxis p 1 - doubletAxis p 2 := by
    rw [doubletRaw, Finset.mul_sum]
    unfold doubletAxis
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro n _
    simp only [doubletGenerator, show (1 : Fin 2) ≠ 0 by decide, ite_false]
    field_simp
  rw [doublet_zero]
  constructor <;> nlinarith

theorem tripletAxial_action (g : Generator) (p : Space) (r t u : Fin 3) :
    tripletAxial r t u (g.homeomorph p) =
      (trialSign g r * trialSign g t) * tripletAxial (axes g r) (axes g t) (axes g u) p := by
  unfold tripletAxial
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  have hs : (coord (g.homeomorph p) r * coord (g.homeomorph p) t) ^ 2 =
      (coord p (axes g r) * coord p (axes g t)) ^ 2 := by
    have h := fun i => coordinates_even_pow g p i 1
    simp only [Nat.mul_one] at h
    rw [mul_pow, mul_pow, h, h]
  simp only [tripletRow, hs, coordinates_even_pow, branch_action]
  rw [coordinates_action, coordinates_action]
  ring

theorem triplet_action (g : Generator) (p : Space) (i : Fin 3) :
    tripletRaw (g.homeomorph p) i = trialSign g i * tripletRaw p (axes g i) := by
  cases g <;> fin_cases i <;>
    norm_num [tripletRaw, tripletAxial_action, trialSign, axes, SphereGeneratorAction.matrix,
      Octahedral.turnX, Octahedral.turnZ, Octahedral.cycle]

/-- Express the three mixed doublet entries by differences of axis sums. -/
theorem chiS_axis_matrix (p : Space) : (fun v i => T3Corrector.chiS v i p) =
    ![![-T3Corrector.cT * tripletRaw p 2, T3Corrector.cD * (doubletAxis p 0 - doubletAxis p 2),
          T3Corrector.cT * tripletRaw p 0],
      ![T3Corrector.cT * tripletRaw p 1, -T3Corrector.cT * tripletRaw p 0,
          T3Corrector.cD * (doubletAxis p 1 - doubletAxis p 0)],
      ![T3Corrector.cD * (doubletAxis p 1 - doubletAxis p 2), -T3Corrector.cT * tripletRaw p 2,
          T3Corrector.cT * tripletRaw p 1]] := by
  rw [T3Corrector.chiS_matrix, (doublet_plus_minus p).1, (doublet_plus_minus p).2, doublet_zero]

/-- Entrywise covariance of the literal frozen matrix in the NU axes. -/
theorem chiS_action (g : Generator) (p : Space) (v i : Fin 3) :
    T3Corrector.chiS v i (g.homeomorph p) =
      g.sign v * trialSign g i * T3Corrector.chiS (axes g v) (axes g i) p := by
  have hmatrix (p : Space) (v i : Fin 3) := congrFun (congrFun (chiS_axis_matrix p) v) i
  rw [hmatrix, hmatrix]
  cases g <;> fin_cases v <;> fin_cases i <;>
    simp [axes, Generator.sign, Octahedral.charX, Octahedral.charZ, trialSign,
      SphereGeneratorAction.matrix, Octahedral.turnX, Octahedral.turnZ, Octahedral.cycle,
      doubletAxis_action, triplet_action] <;> ring

theorem correctorValue_action (g : Generator) (p : Space) (q : K) (i : Fin 3) (w : ℝ) :
    T3Corrector.correctorValue w q.1 i (g.homeomorph p) =
      trialSign g i * T3Corrector.correctorValue w
        (signedDirection (axes g) g.sign g.sign q).1 (axes g i) p := by
  unfold T3Corrector.correctorValue
  have hsum : (∑ v, q.1 v * T3Corrector.chiS v i (g.homeomorph p)) =
      trialSign g i * ∑ j, (signedDirection (axes g) g.sign g.sign q).1 j *
        T3Corrector.chiS j (axes g i) p := by
    rw [Finset.mul_sum]
    calc
      _ = ∑ v, trialSign g i *
          ((signedDirection (axes g) g.sign g.sign q).1 (axes g v) *
            T3Corrector.chiS (axes g v) (axes g i) p) := by
        apply Finset.sum_congr rfl
        intro v _
        rw [chiS_action]
        simp only [signedDirection, Equiv.symm_apply_apply]
        ring
      _ = _ := Equiv.sum_comp (axes g) (fun j =>
        trialSign g i * ((signedDirection (axes g) g.sign g.sign q).1 j *
          T3Corrector.chiS j (axes g i) p))
  rw [hsum]
  ring

end Literal

section Coefficients

variable {X : Type*} [MeasurableSpace X] {vol : Measure X}

def pullCoefficient (ch : Change vol) : (X → ℂ) →ₗ[ℝ] (X → ℂ) where
  toFun := ch.beltrami
  map_add' a b := by
    funext x
    change twist ch.anti (a (ch.map x) + b (ch.map x)) * (conj (ch.phase x)) ^ 2 =
      twist ch.anti (a (ch.map x)) * (conj (ch.phase x)) ^ 2 +
      twist ch.anti (b (ch.map x)) * (conj (ch.phase x)) ^ 2
    cases ch.anti <;> simp [twist, add_mul]
  map_smul' r a := ChangeComp.beltrami_smul ch r a

theorem pull_sphere (ch : Change vol) (σ : Equiv.Perm (Fin 3)) (s t : Fin 3 → ℝ)
    (A B : Fin 3 → X → ℂ) (hA : ∀ n, ch.beltrami (A n) = s n • A (σ n))
    (hB : ∀ n, ch.beltrami (B n) = t n • B (σ n)) (q : K) :
    ch.beltrami (NativeDirectionSphere.sphereDir A B q.1 q.2) =
      NativeDirectionSphere.sphereDir A B (signedDirection σ s t q).1 (signedDirection σ s t q).2 := by
  have hsum (C : Fin 3 → X → ℂ) (c x : Fin 3 → ℝ)
      (hC : ∀ n, ch.beltrami (C n) = c n • C (σ n)) :
      pullCoefficient ch (∑ n, x n • C n) =
        ∑ n, (c (σ.symm n) * x (σ.symm n)) • C n := by
    rw [map_sum]
    calc
      _ = ∑ i, (c (σ.symm (σ i)) * x (σ.symm (σ i))) • C (σ i) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [map_smul, show pullCoefficient ch (C i) = c i • C (σ i) from hC i, smul_smul]
        simp only [Equiv.symm_apply_apply, mul_comm]
      _ = _ := Equiv.sum_comp σ (fun n => (c (σ.symm n) * x (σ.symm n)) • C n)
  change pullCoefficient ch (NativeDirectionSphere.sphereDir A B q.1 q.2) = _
  rw [NativeDirectionSphere.sphereDir, map_add, hsum A s q.1 hA, hsum B t q.2 hB]
  rfl

end Coefficients

variable (G : WPNativeBolzaEvaluation.Geometry)

local notation "NU" => GeneratorTransport.sourceSelected MeasurableFrame.canonicalCover G.rho

theorem selected_raw (ν : K →ₗ[ℝ] (Fin 3 → ℂ))
    (hν : ∀ q n, ν q n = (q.1 n : ℂ) + I * (q.2 n : ℂ)) (q : K) :
    selectedLinear G (ν q) = NativeDirectionSphere.sphereDir NU (fun n => I • NU n) q.1 q.2 := by
  rw [NativeDirectionScale.sphere_selected]
  have hc : T3QuadraticDictionary.quadraticCoordinates (ν q) =
      fun n => (q.1 n : ℂ) - I * (q.2 n : ℂ) := by
    funext n
    simp [T3QuadraticDictionary.quadraticCoordinates, hν, map_add, map_mul, sub_eq_add_neg]
  change QuadraticGram.selectedMap MeasurableFrame.canonicalCover G.rho
      (T3QuadraticDictionary.quadraticCoordinates (ν q)) = _
  rw [hc]

theorem selected_phase (ν : K →ₗ[ℝ] (Fin 3 → ℂ))
    (hν : ∀ q n, ν q n = (q.1 n : ℂ) + I * (q.2 n : ℂ)) (q : K) :
    selectedLinear G (ν (phase q)) = I • selectedLinear G (ν q) := by
  have hp : ν (phase q) = I • ν q := by
    funext n
    simp only [hν, phase, Pi.neg_apply, ofReal_neg, Pi.smul_apply, smul_eq_mul]
    rw [mul_add, ← mul_assoc, I_mul_I, neg_one_mul]
    ring
  rw [hp, map_smul]


section FormTransport

variable {X V : Type*} [MeasurableSpace X] [AddCommGroup V] [Module ℝ V]
variable (vol : Measure X) (D0 M0 : LinearMap.BilinForm ℝ V)
variable (d : V →ₗ[ℝ] (X → ℂ)) (ev : V → X → ℝ) (mu : K → X → ℂ)
variable (F : Fin 3 → V) (χ : Fin 3 → Fin 3 → V)

/-- Simultaneous pullback data for one action, with a common column permutation. -/
structure Action (f : K → K) where
  changeOfFrame : Change vol
  pull : V →ₗ[ℝ] V
  perm : Equiv.Perm (Fin 3)
  sign : Fin 3 → ℝ
  sign_sq : ∀ i, sign i ^ 2 = 1
  onto : Function.Surjective pull
  energy : ∀ u v, D0 (pull u) (pull v) = D0 u v
  mass : ∀ u v, M0 (pull u) (pull v) = M0 u v
  grad : ∀ u, d (pull u) =ᵐ[vol] changeOfFrame.covector (d u)
  value : ∀ u, ev (pull u) =ᵐ[vol] fun p => ev u (changeOfFrame.map p)
  coefficient : ∀ q, changeOfFrame.beltrami (mu q) = mu (f q)
  frame : ∀ i, pull (F i) = sign i • F (perm i)
  corrector : ∀ q i, pull (uL χ i q) = sign i • uL χ (perm i) (f q)

variable {vol D0 M0 d ev mu F χ} {f : K → K}

/-- Simultaneous transport composes on the same columns and coefficients. -/
def compose_action {h : K → K} (a : Action vol D0 M0 d ev mu F χ f)
    (b : Action vol D0 M0 d ev mu F χ h) : Action vol D0 M0 d ev mu F χ (f ∘ h) where
  changeOfFrame := ChangeComp.comp a.changeOfFrame b.changeOfFrame
  pull := a.pull.comp b.pull
  perm := b.perm.trans a.perm
  sign i := b.sign i * a.sign (b.perm i)
  sign_sq i := by rw [mul_pow, a.sign_sq, b.sign_sq, one_mul]
  onto := a.onto.comp b.onto
  energy u v := (a.energy _ _).trans (b.energy u v)
  mass u v := (a.mass _ _).trans (b.mass u v)
  grad := ChangeComp.law_comp (fun u => d u) a.pull b.pull a.changeOfFrame b.changeOfFrame a.grad b.grad
  value u := (a.value (b.pull u)).trans
    (a.changeOfFrame.preserving.quasiMeasurePreserving.ae_eq_comp (b.value u))
  coefficient q := by
    change (ChangeComp.comp a.changeOfFrame b.changeOfFrame).beltrami (mu q) = mu (f (h q))
    rw [ChangeComp.beltrami_comp, b.coefficient, a.coefficient]
  frame i := by
    change a.pull (b.pull (F i)) = (b.sign i * a.sign (b.perm i)) • F (a.perm (b.perm i))
    rw [b.frame, map_smul, a.frame, smul_smul]
  corrector q i := by
    change a.pull (b.pull (uL χ i q)) =
      (b.sign i * a.sign (b.perm i)) • uL χ (a.perm (b.perm i)) (f (h q))
    rw [b.corrector, map_smul, a.corrector, smul_smul]

/-- The pulled first form uses the same coefficient and covectors. -/
theorem variation_action (a : Action vol D0 M0 d ev mu F χ f) (q : K) (u v : V) :
    variation vol (mu (f q)) (d (a.pull u)) (d (a.pull v)) =
      variation vol (mu q) (d u) (d v) := by
  rw [← a.coefficient q]
  exact (FormPullbackAe.variation_congr_ae vol _ _ _ _ _ _
      (Filter.EventuallyEq.refl _ _) (a.grad u) (a.grad v)).trans
    (variation_invariant a.changeOfFrame (mu q) (d u) (d v))

/-- The exact corrector trace after transporting its two columns together. -/
theorem cForm_action {Dir : Type*} [AddCommGroup Dir] [Module ℝ Dir]
    (ν : K →ₗ[ℝ] Dir) (Q : Dir →ₗ[ℝ] LinearMap.BilinForm ℝ V)
    (hQ : ∀ q u v, Q (ν q) u v = variation vol (mu q) (d u) (d v))
    (a : Action vol D0 M0 d ev mu F χ f) (lam : ℝ) (q : K) :
    cForm ν Q (D0 - lam • M0) F χ (f q) = cForm ν Q (D0 - lam • M0) F χ q := by
  let E := D0 - lam • M0
  have hE : ∀ u v, E (a.pull u) (a.pull v) = E u v := by
    intro u v
    simp only [E, LinearMap.sub_apply, LinearMap.smul_apply, a.energy, a.mass]
  have hv (i : Fin 3) :
      Q (ν (f q)) (F (a.perm i)) (uL χ (a.perm i) (f q)) = Q (ν q) (F i) (uL χ i q) := by
    have h : Q (ν (f q)) (a.pull (F i)) (a.pull (uL χ i q)) = Q (ν q) (F i) (uL χ i q) := by
      simp only [hQ]
      exact variation_action a q _ _
    rw [a.frame, a.corrector] at h
    simpa only [map_smul, LinearMap.smul_apply, smul_eq_mul, ← mul_assoc, ← pow_two,
      a.sign_sq, one_mul] using h
  have he (i : Fin 3) :
      E (uL χ (a.perm i) (f q)) (uL χ (a.perm i) (f q)) = E (uL χ i q) (uL χ i q) := by
    have h := hE (uL χ i q) (uL χ i q)
    rw [a.corrector] at h
    simpa only [map_smul, LinearMap.smul_apply, smul_eq_mul, ← mul_assoc, ← pow_two,
      a.sign_sq, one_mul] using h
  change cForm ν Q E F χ (f q) = cForm ν Q E F χ q
  unfold cForm
  calc
    _ = ∑ i, (2 * Q (ν (f q)) (F (a.perm i)) (uL χ (a.perm i) (f q)) +
        E (uL χ (a.perm i) (f q)) (uL χ (a.perm i) (f q))) :=
      (Equiv.sum_comp a.perm _).symm
    _ = _ := Finset.sum_congr rfl fun i _ => by rw [hv, he]

theorem twist_norm (b : Bool) (z : ℂ) : ‖twist b z‖ = ‖z‖ := by
  cases b <;> simp [twist]

theorem coefficient_sq_action (a : Action vol D0 M0 d ev mu F χ f) (q : K) :
    (fun p => ‖mu (f q) p‖ ^ 2) =ᵐ[vol]
      fun p => ‖mu q (a.changeOfFrame.map p)‖ ^ 2 := by
  rw [← a.coefficient q]
  filter_upwards [a.changeOfFrame.unit] with p hp
  rw [Complex.normSq_eq_norm_sq] at hp
  simp only [Change.beltrami, norm_mul, norm_pow, norm_conj, twist_norm, hp, mul_one]

theorem gradient_sq_action (a : Action vol D0 M0 d ev mu F χ f) (i : Fin 3) :
    (fun p => ‖d (F (a.perm i)) p‖ ^ 2) =ᵐ[vol]
      fun p => ‖d (F i) (a.changeOfFrame.map p)‖ ^ 2 := by
  have hg := a.grad (F i)
  rw [a.frame] at hg
  filter_upwards [hg, a.changeOfFrame.unit] with p hp hunit
  have hi := congrArg (fun z : ℂ => ‖z‖ ^ 2) hp
  rw [Complex.normSq_eq_norm_sq] at hunit
  simpa only [map_smul, Pi.smul_apply, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
    a.sign_sq, one_mul, Change.covector, norm_mul, twist_norm, hunit, mul_one] using hi

variable (vol d ev mu F)

/-- Physical energy-minus-mass diagonal, with the reference response to m. -/
def physicalDiagonal (ψ : K → V) (lam : ℝ) (q : K) : ℝ :=
  ∑ i, (8 * (∫ p, ‖mu q p‖ ^ 2 * ‖d (F i) p‖ ^ 2 ∂vol) +
    lam * (∫ p, (‖mu q p‖ ^ 2 - 2 * ev (ψ q) p) * (ev (F i) p) ^ 2 ∂vol))

variable {vol d ev mu F}

theorem response_action (a : Action vol D0 M0 d ev mu F χ f) (ψ : K → V)
    (hweak : ∀ q u, D0 (ψ q) u + 2 * M0 (ψ q) u = ∫ p, ‖mu q p‖ ^ 2 * ev u p ∂vol)
    (hunq : ∀ u v, (∀ b, D0 u b + 2 * M0 u b = D0 v b + 2 * M0 v b) → u = v)
    (q : K) : ψ (f q) = a.pull (ψ q) := by
  apply hunq
  intro b
  obtain ⟨u, rfl⟩ := a.onto b
  rw [hweak, a.energy, a.mass, hweak]
  calc
    _ = ∫ p, ‖mu q (a.changeOfFrame.map p)‖ ^ 2 * ev u (a.changeOfFrame.map p) ∂vol := by
      apply integral_congr_ae
      filter_upwards [coefficient_sq_action a q, a.value u] with p hm hv
      rw [hm, hv]
    _ = _ := a.changeOfFrame.preserving.integral_comp' (fun p => ‖mu q p‖ ^ 2 * ev u p)

theorem physicalDiagonal_action (a : Action vol D0 M0 d ev mu F χ f) (ψ : K → V)
    (hweak : ∀ q u, D0 (ψ q) u + 2 * M0 (ψ q) u = ∫ p, ‖mu q p‖ ^ 2 * ev u p ∂vol)
    (hunq : ∀ u v, (∀ b, D0 u b + 2 * M0 u b = D0 v b + 2 * M0 v b) → u = v)
    (hev : ∀ (c : ℝ) u, ev (c • u) =ᵐ[vol] fun p => c * ev u p)
    (lam : ℝ) (q : K) :
    physicalDiagonal vol d ev mu F ψ lam (f q) = physicalDiagonal vol d ev mu F ψ lam q := by
  have hp := response_action a ψ hweak hunq q
  have hψ : ev (ψ (f q)) =ᵐ[vol] fun p => ev (ψ q) (a.changeOfFrame.map p) := by
    rw [hp]
    exact a.value (ψ q)
  have hv (i : Fin 3) : (fun p => (ev (F (a.perm i)) p) ^ 2) =ᵐ[vol]
      fun p => (ev (F i) (a.changeOfFrame.map p)) ^ 2 := by
    have h := a.value (F i)
    rw [a.frame] at h
    filter_upwards [h, hev (a.sign i) (F (a.perm i))] with p h₁ h₂
    have hh := congrArg (fun z : ℝ => z ^ 2) (h₂.symm.trans h₁)
    simpa only [mul_pow, a.sign_sq, one_mul] using hh
  have hE (i : Fin 3) :
      (∫ p, ‖mu (f q) p‖ ^ 2 * ‖d (F (a.perm i)) p‖ ^ 2 ∂vol) =
        ∫ p, ‖mu q p‖ ^ 2 * ‖d (F i) p‖ ^ 2 ∂vol := by
    calc
      _ = ∫ p, ‖mu q (a.changeOfFrame.map p)‖ ^ 2 *
          ‖d (F i) (a.changeOfFrame.map p)‖ ^ 2 ∂vol := by
        apply integral_congr_ae
        filter_upwards [coefficient_sq_action a q, gradient_sq_action a i] with p h₁ h₂
        rw [h₁, h₂]
      _ = _ := a.changeOfFrame.preserving.integral_comp' (fun p => ‖mu q p‖ ^ 2 * ‖d (F i) p‖ ^ 2)
  have hM (i : Fin 3) :
      (∫ p, (‖mu (f q) p‖ ^ 2 - 2 * ev (ψ (f q)) p) * (ev (F (a.perm i)) p) ^ 2 ∂vol) =
        ∫ p, (‖mu q p‖ ^ 2 - 2 * ev (ψ q) p) * (ev (F i) p) ^ 2 ∂vol := by
    calc
      _ = ∫ p, (‖mu q (a.changeOfFrame.map p)‖ ^ 2 -
          2 * ev (ψ q) (a.changeOfFrame.map p)) *
          (ev (F i) (a.changeOfFrame.map p)) ^ 2 ∂vol := by
        apply integral_congr_ae
        filter_upwards [coefficient_sq_action a q, hψ, hv i] with p h₁ h₂ h₃
        rw [h₁, h₂, h₃]
      _ = _ := a.changeOfFrame.preserving.integral_comp'
        (fun p => (‖mu q p‖ ^ 2 - 2 * ev (ψ q) p) * (ev (F i) p) ^ 2)
  unfold physicalDiagonal
  rw [← Equiv.sum_comp a.perm (fun i =>
    8 * (∫ p, ‖mu (f q) p‖ ^ 2 * ‖d (F i) p‖ ^ 2 ∂vol) +
      lam * (∫ p, (‖mu (f q) p‖ ^ 2 - 2 * ev (ψ (f q)) p) * (ev (F i) p) ^ 2 ∂vol))]
  exact Finset.sum_congr rfl fun i _ => by rw [hE, hM]

theorem physicalDiagonal_phase (ψ : K → V) (lam : ℝ)
    (hphase : ∀ q, mu (phase q) = I • mu q)
    (hweak : ∀ q u, D0 (ψ q) u + 2 * M0 (ψ q) u = ∫ p, ‖mu q p‖ ^ 2 * ev u p ∂vol)
    (hunq : ∀ u v, (∀ b, D0 u b + 2 * M0 u b = D0 v b + 2 * M0 v b) → u = v)
    (q : K) :
    physicalDiagonal vol d ev mu F ψ lam (phase q) = physicalDiagonal vol d ev mu F ψ lam q := by
  have hp : ∀ p, ‖mu (phase q) p‖ = ‖mu q p‖ := by
    intro p
    simp [hphase, Pi.smul_apply]
  have hs : ψ (phase q) = ψ q := by
    apply hunq
    intro u
    simp only [hweak, hp]
  simp only [physicalDiagonal, hp, hs]

end FormTransport

section Native

open Bundle

attribute [local instance] T3AxialBaseline.sourcePseudoMetric
  T3AxialBaseline.sourceCharts T3AxialBaseline.sourceManifold

local notation "P" => 𝓘(ℝ, ThinPartFermi.Plane)
variable (A : ThinPartAmbientL2.Cover G.group G.disjoint)
local notation "gR" => LocalMaximalityModelMetric.bundle (gC := G.metric)
local notation "HG" => LocalMaximalityCurveDensityRegularity.cover_isometry
  G.metric G.projection G.localDiffeo G.pullback
local notation "H0" => ThinPartSourceH1.ScalarH1 G.group G.disjoint G.projection G.quotient
  G.projection_eq G.localDiffeo HG A
local notation "mu0" => ThinPartSourceVolume.metricVolume G.group G.disjoint G.quotient
local notation "sv" => ThinPartSourceH1.value G.group G.disjoint G.projection G.quotient
  G.projection_eq G.localDiffeo HG A
local notation "ev" => (fun u : H0 => (sv u : Space → ℝ))
local notation "GRAD" => ThinPartSourceH1.gradient G.group G.disjoint G.projection G.quotient
  G.projection_eq G.localDiffeo HG A
local notation "RAW" => LocalMaximalityCurveH1Coefficient.raw MeasurableFrame.canonicalCover G.rho
local notation "D0n" => LocalMaximalitySourceRayleigh.energyForm G.group G.disjoint
  G.projection G.quotient G.projection_eq G.localDiffeo HG A
local notation "M0n" => LocalMaximalitySourceRayleigh.massForm G.group G.disjoint
  G.projection G.quotient G.projection_eq G.localDiffeo HG A
local notation "reg" => ThinPartSourceMetricRegularity.source_analytic_bundle G.projection
  G.localDiffeo HG (LocalMaximalityCurveDensityTransport.sourceCover_surjective G.group
    G.projection G.quotient G.projection_eq)

/-- Projection and scalar Gram alignment preserve the signed column law. -/
theorem aligned_action {V : Type*} [AddCommGroup V] [Module ℝ V]
    (M : LinearMap.BilinForm ℝ V) (basis trial : Fin 3 → V) (R : V →ₗ[ℝ] V)
    (hON : ∀ i j, M (basis i) (basis j) = if i = j then 1 else 0)
    (hm : ∀ u v, M (R u) (R v) = M u v)
    (hspan : ∀ i, R (basis i) ∈ Submodule.span ℝ (Set.range basis))
    (s : Fin 3 → ℝ) (σ : Fin 3 → Fin 3) (hT : ∀ i, R (trial i) = s i • trial (σ i))
    (i : Fin 3) :
    R (TraceProjectionInputs.alignedFrame M basis trial i) =
      s i • TraceProjectionInputs.alignedFrame M basis trial (σ i) := by
  simp only [TraceProjectionInputs.alignedFrame, map_smul,
    FormCharacterFrame.proj_law M basis hON R hm hspan trial s σ hT]
  exact smul_comm _ _ _

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 16384 in
/-- The generator action on the original trial columns, with its literal pullback map. -/
theorem native_generator_with_trial_permutation (k : Generator) :
    letI : RiemannianBundle (fun p : Space => TangentSpace P p) := gR
    letI : IsContMDiffRiemannianBundle P ω ThinPartFermi.Plane
      (fun p : Space => TangentSpace P p) := reg
    letI : IsContMDiffRiemannianBundle P 1 ThinPartFermi.Plane
      (fun p : Space => TangentSpace P p) := IsContMDiffRiemannianBundle.of_le (n := ω) (by simp)
    ∀ (d : H0 →ₗ[ℝ] (Space → ℂ)), (∀ u, d u =ᵐ[mu0] RAW (GRAD u)) →
    ∀ (trial : Fin 3 → H0)
      (ν : K →ₗ[ℝ] (Fin 3 → ℂ)),
      (∀ q n, ν q n = (q.1 n : ℂ) + I * (q.2 n : ℂ)) →
      (∀ i, (fun p => ev (trial i) (k.homeomorph p)) =ᵐ[mu0]
        fun p => trialSign k i * ev (trial (axes k i)) p) →
      ∃ a : Action mu0 D0n M0n d ev (fun q => selectedLinear G (ν q))
        trial
        (NativeCorrectorIdentification.frozen G A) (signedDirection (axes k) k.sign k.sign),
      (a.changeOfFrame.map : Space → Space) = k.homeomorph ∧ a.perm = axes k := by
  letI : RiemannianBundle (fun p : Space => TangentSpace P p) := gR
  letI : IsContMDiffRiemannianBundle P ω ThinPartFermi.Plane
      (fun p : Space => TangentSpace P p) := reg
  letI : IsContMDiffRiemannianBundle P 1 ThinPartFermi.Plane
      (fun p : Space => TangentSpace P p) := IsContMDiffRiemannianBundle.of_le (n := ω) (by simp)
  intro d hd trial ν hν hTrial
  obtain ⟨R, ch, hv, hD, hM, hmap, hanti, hgrad, hB⟩ :=
    GeneratorBeltramiAction.generator_beltrami_change G A k
  have hsur := NativeCharacterPremise.generator_surjective G A k R hv
  have hmp : MeasurePreserving (k.homeomorph : Space → Space) mu0 mu0 := by
    have hm := ch.preserving
    rw [show (ch.map : Space → Space) = k.homeomorph from funext hmap] at hm
    exact hm
  have hT : ∀ i, R (trial i) = trialSign k i • trial (axes k i) := fun i =>
    T3NativeGeneratorAction.law_of_ae G.group G.disjoint G.projection G.quotient
      G.projection_eq G.localDiffeo HG A R _ hv _ _ _ (hTrial i)
  refine ⟨⟨ch, R, axes k, trialSign k, trialSign_sq k, hsur, hD, hM, hgrad d hd,
    ?_, ?_, hT, ?_⟩, funext hmap, rfl⟩
  · intro u
    simpa only [hmap] using hv u
  · intro q
    rw [selected_raw G ν hν, selected_raw G ν hν]
    apply pull_sphere ch (axes k) k.sign k.sign
    · intro n
      rw [axes_index, ← CharacterPremiseLaws.smul_ofReal]
      exact hB n
    · intro n
      rw [axes_index, ← CharacterPremiseLaws.smul_ofReal]
      exact GeneratorBeltramiImag.beltrami_imag_holo ch hanti _ _ _ (hB n)
  · intro q i
    rw [NativeCorrectorIdentification.uL_eq_corrector, NativeCorrectorIdentification.uL_eq_corrector]
    apply T3NativeGeneratorAction.law_of_ae G.group G.disjoint G.projection G.quotient
      G.projection_eq G.localDiffeo HG A R _ hv
    have h := T3Corrector.corrector_ae G A (T3NativeWPUnits.weight G)
      (Real.sqrt (T3NativeWPUnits.weight G) • q.1) i
    have h' := T3Corrector.corrector_ae G A (T3NativeWPUnits.weight G)
      (Real.sqrt (T3NativeWPUnits.weight G) • (signedDirection (axes k) k.sign k.sign q).1)
      (axes k i)
    filter_upwards [hmp.quasiMeasurePreserving.ae_eq_comp h, h'] with p hp hp'
    change (sv (T3Corrector.corrector G A (T3NativeWPUnits.weight G)
      (Real.sqrt (T3NativeWPUnits.weight G) • q.1) i) : Space → ℝ) (k.homeomorph p) = _ at hp
    rw [hp, hp']
    simp only [Function.comp_apply, T3Corrector.correctorValue_smul, correctorValue_action]
    ring

/-- The trial action with its native map. -/
theorem native_generator_with_trial (k : Generator) :
    letI : RiemannianBundle (fun p : Space => TangentSpace P p) := gR
    letI : IsContMDiffRiemannianBundle P ω ThinPartFermi.Plane
      (fun p : Space => TangentSpace P p) := reg
    letI : IsContMDiffRiemannianBundle P 1 ThinPartFermi.Plane
      (fun p : Space => TangentSpace P p) := IsContMDiffRiemannianBundle.of_le (n := ω) (by simp)
    ∀ (d : H0 →ₗ[ℝ] (Space → ℂ)), (∀ u, d u =ᵐ[mu0] RAW (GRAD u)) →
    ∀ (trial : Fin 3 → H0)
      (ν : K →ₗ[ℝ] (Fin 3 → ℂ)),
      (∀ q n, ν q n = (q.1 n : ℂ) + I * (q.2 n : ℂ)) →
      (∀ i, (fun p => ev (trial i) (k.homeomorph p)) =ᵐ[mu0]
        fun p => trialSign k i * ev (trial (axes k i)) p) →
      ∃ a : Action mu0 D0n M0n d ev (fun q => selectedLinear G (ν q))
        trial
        (NativeCorrectorIdentification.frozen G A) (signedDirection (axes k) k.sign k.sign),
      (a.changeOfFrame.map : Space → Space) = k.homeomorph := by
  letI : RiemannianBundle (fun p : Space => TangentSpace P p) := gR
  letI : IsContMDiffRiemannianBundle P ω ThinPartFermi.Plane
      (fun p : Space => TangentSpace P p) := reg
  letI : IsContMDiffRiemannianBundle P 1 ThinPartFermi.Plane
      (fun p : Space => TangentSpace P p) := IsContMDiffRiemannianBundle.of_le (n := ω) (by simp)
  intro d hd trial ν hν hTrial
  obtain ⟨a, hMap, _⟩ := native_generator_with_trial_permutation G A k d hd trial ν hν hTrial
  exact ⟨a, hMap⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 16384 in
/-- Simultaneous generator action on the actual coefficient, aligned frame and
literal frozen columns. The trial pullback and invariant basis span are the
usual hypotheses of the native character-frame construction. -/
theorem native_generator (k : Generator) :
    letI : RiemannianBundle (fun p : Space => TangentSpace P p) := gR
    letI : IsContMDiffRiemannianBundle P ω ThinPartFermi.Plane
      (fun p : Space => TangentSpace P p) := reg
    letI : IsContMDiffRiemannianBundle P 1 ThinPartFermi.Plane
      (fun p : Space => TangentSpace P p) := IsContMDiffRiemannianBundle.of_le (n := ω) (by simp)
    ∀ (d : H0 →ₗ[ℝ] (Space → ℂ)), (∀ u, d u =ᵐ[mu0] RAW (GRAD u)) →
    ∀ (basis trial : Fin 3 → H0)
      (ν : K →ₗ[ℝ] (Fin 3 → ℂ)),
      (∀ q n, ν q n = (q.1 n : ℂ) + I * (q.2 n : ℂ)) →
      (∀ i j, M0n (basis i) (basis j) = if i = j then 1 else 0) →
      (∀ R : H0 →ₗ[ℝ] H0, (∀ u v, D0n (R u) (R v) = D0n u v) →
        (∀ u v, M0n (R u) (R v) = M0n u v) → Function.Surjective R →
        ∀ i, R (basis i) ∈ Submodule.span ℝ (Set.range basis)) →
      (∀ i, (fun p => ev (trial i) (k.homeomorph p)) =ᵐ[mu0]
        fun p => trialSign k i * ev (trial (axes k i)) p) →
      Nonempty (Action mu0 D0n M0n d ev (fun q => selectedLinear G (ν q))
        (TraceProjectionInputs.alignedFrame M0n basis trial)
        (NativeCorrectorIdentification.frozen G A) (signedDirection (axes k) k.sign k.sign)) := by
  letI : RiemannianBundle (fun p : Space => TangentSpace P p) := gR
  letI : IsContMDiffRiemannianBundle P ω ThinPartFermi.Plane
      (fun p : Space => TangentSpace P p) := reg
  letI : IsContMDiffRiemannianBundle P 1 ThinPartFermi.Plane
      (fun p : Space => TangentSpace P p) := IsContMDiffRiemannianBundle.of_le (n := ω) (by simp)
  intro d hd basis trial ν hν hON hspan hTrial
  obtain ⟨a, _⟩ := native_generator_with_trial G A k d hd trial ν hν hTrial
  exact ⟨⟨a.changeOfFrame, a.pull, a.perm, a.sign, a.sign_sq, a.onto, a.energy, a.mass,
    a.grad, a.value, a.coefficient,
    aligned_action M0n basis trial a.pull hON a.mass (hspan a.pull a.energy a.mass a.onto)
      a.sign a.perm a.frame, a.corrector⟩⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 16384 in
/-- The antipodal action on the original trial columns, with its literal pullback map. -/
theorem native_antipodal_with_trial :
    letI : RiemannianBundle (fun p : Space => TangentSpace P p) := gR
    letI : IsContMDiffRiemannianBundle P ω ThinPartFermi.Plane
      (fun p : Space => TangentSpace P p) := reg
    letI : IsContMDiffRiemannianBundle P 1 ThinPartFermi.Plane
      (fun p : Space => TangentSpace P p) := IsContMDiffRiemannianBundle.of_le (n := ω) (by simp)
    ∀ (d : H0 →ₗ[ℝ] (Space → ℂ)), (∀ u, d u =ᵐ[mu0] RAW (GRAD u)) →
    ∀ (trial : Fin 3 → H0)
      (ν : K →ₗ[ℝ] (Fin 3 → ℂ)),
      (∀ q n, ν q n = (q.1 n : ℂ) + I * (q.2 n : ℂ)) →
      (∀ i, (fun p => ev (trial i) (Antipodal.antipodal p)) =ᵐ[mu0]
        fun p => -ev (trial i) p) →
      ∃ a : Action mu0 D0n M0n d ev (fun q => selectedLinear G (ν q))
        trial
        (NativeCorrectorIdentification.frozen G A) anti,
      (a.changeOfFrame.map : Space → Space) = Antipodal.antipodal := by
  letI : RiemannianBundle (fun p : Space => TangentSpace P p) := gR
  letI : IsContMDiffRiemannianBundle P ω ThinPartFermi.Plane
      (fun p : Space => TangentSpace P p) := reg
  letI : IsContMDiffRiemannianBundle P 1 ThinPartFermi.Plane
      (fun p : Space => TangentSpace P p) := IsContMDiffRiemannianBundle.of_le (n := ω) (by simp)
  intro d hd trial ν hν hTrial
  obtain ⟨R, ch, hv, hD, hM, hmap, _, hgrad, hB, hBI, _, hsur, hodd, _, _⟩ :=
    AntipodalFrame.antipodal_frame G A
  have hmp : MeasurePreserving Antipodal.antipodal mu0 mu0 := by
    have hm := ch.preserving
    rwa [show (ch.map : Space → Space) = Antipodal.antipodal from funext hmap] at hm
  have hT : ∀ i, R (trial i) = (-1 : ℝ) • trial i := fun i => by
    simpa only [neg_one_smul] using hodd (trial i) (hTrial i)
  refine ⟨⟨ch, R, Equiv.refl _, fun _ => -1, fun _ => by norm_num, hsur, hD, hM, hgrad d hd,
    ?_, ?_, hT, ?_⟩, funext hmap⟩
  · intro u
    simpa only [hmap] using hv u
  · intro q
    rw [← antipodal_direction q, selected_raw G ν hν, selected_raw G ν hν]
    exact pull_sphere ch (Equiv.refl _) (fun _ => -1) (fun _ => 1) NU (fun n => I • NU n)
      (fun n => by simpa only [Equiv.refl_apply, neg_one_smul] using hB n)
      (fun n => by simpa only [Equiv.refl_apply, one_smul] using hBI n) q
  · intro q i
    rw [Equiv.refl_apply, NativeCorrectorIdentification.uL_eq_corrector,
      NativeCorrectorIdentification.uL_eq_corrector]
    let w := T3NativeWPUnits.weight G
    have heven := NativeCorrectorOrthogonality.corrector_value_even G A w (Real.sqrt w • q.1) i hmp
    let u := T3Corrector.corrector G A w (Real.sqrt w • q.1) i
    have hf : R u = (1 : ℝ) • u := by
      apply T3NativeGeneratorAction.law_of_ae G.group G.disjoint G.projection G.quotient
        G.projection_eq G.localDiffeo HG A R _ hv
      simpa only [one_mul] using heven
    change R u = _
    rw [hf, one_smul]
    simp only [anti, smul_neg, map_neg, Pi.neg_apply, neg_one_smul, neg_neg, u, w]

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 16384 in
/-- The antipodal action has odd trial columns and even literal correctors.
The reflected direction reverses the real block. -/
theorem native_antipodal :
    letI : RiemannianBundle (fun p : Space => TangentSpace P p) := gR
    letI : IsContMDiffRiemannianBundle P ω ThinPartFermi.Plane
      (fun p : Space => TangentSpace P p) := reg
    letI : IsContMDiffRiemannianBundle P 1 ThinPartFermi.Plane
      (fun p : Space => TangentSpace P p) := IsContMDiffRiemannianBundle.of_le (n := ω) (by simp)
    ∀ (d : H0 →ₗ[ℝ] (Space → ℂ)), (∀ u, d u =ᵐ[mu0] RAW (GRAD u)) →
    ∀ (basis trial : Fin 3 → H0)
      (ν : K →ₗ[ℝ] (Fin 3 → ℂ)),
      (∀ q n, ν q n = (q.1 n : ℂ) + I * (q.2 n : ℂ)) →
      (∀ i j, M0n (basis i) (basis j) = if i = j then 1 else 0) →
      (∀ R : H0 →ₗ[ℝ] H0, (∀ u v, D0n (R u) (R v) = D0n u v) →
        (∀ u v, M0n (R u) (R v) = M0n u v) → Function.Surjective R →
        ∀ i, R (basis i) ∈ Submodule.span ℝ (Set.range basis)) →
      (∀ i, (fun p => ev (trial i) (Antipodal.antipodal p)) =ᵐ[mu0]
        fun p => -ev (trial i) p) →
      Nonempty (Action mu0 D0n M0n d ev (fun q => selectedLinear G (ν q))
        (TraceProjectionInputs.alignedFrame M0n basis trial)
        (NativeCorrectorIdentification.frozen G A) anti) := by
  letI : RiemannianBundle (fun p : Space => TangentSpace P p) := gR
  letI : IsContMDiffRiemannianBundle P ω ThinPartFermi.Plane
      (fun p : Space => TangentSpace P p) := reg
  letI : IsContMDiffRiemannianBundle P 1 ThinPartFermi.Plane
      (fun p : Space => TangentSpace P p) := IsContMDiffRiemannianBundle.of_le (n := ω) (by simp)
  intro d hd basis trial ν hν hON hspan hTrial
  obtain ⟨a, _⟩ := native_antipodal_with_trial G A d hd trial ν hν hTrial
  exact ⟨⟨a.changeOfFrame, a.pull, a.perm, a.sign, a.sign_sq, a.onto, a.energy, a.mass,
    a.grad, a.value, a.coefficient,
    aligned_action M0n basis trial a.pull hON a.mass (hspan a.pull a.energy a.mass a.onto)
      a.sign a.perm a.frame, a.corrector⟩⟩

set_option maxHeartbeats 3000000 in
/-- Choose the physical reference response to the squared coefficient in
each raw direction. The shifted weak equation has at most one solution. -/
theorem native_reference_response :
    letI : RiemannianBundle (fun p : Space => TangentSpace P p) := gR
    letI : IsContMDiffRiemannianBundle P ω ThinPartFermi.Plane
      (fun p : Space => TangentSpace P p) := reg
    letI : IsContMDiffRiemannianBundle P 1 ThinPartFermi.Plane
      (fun p : Space => TangentSpace P p) := IsContMDiffRiemannianBundle.of_le (n := ω) (by simp)
    ∀ ν : K →ₗ[ℝ] (Fin 3 → ℂ), ∃ ψ : K → H0,
      (∀ q u, D0n (ψ q) u + 2 * M0n (ψ q) u =
        ∫ p, ‖selectedLinear G (ν q) p‖ ^ 2 * ev u p ∂mu0) ∧
      (∀ u v : H0, (∀ b, D0n u b + 2 * M0n u b = D0n v b + 2 * M0n v b) → u = v) ∧
      (∀ (c : ℝ) (u : H0), ev (c • u) =ᵐ[mu0] fun p => c * ev u p) := by
  letI : RiemannianBundle (fun p : Space => TangentSpace P p) := gR
  letI : IsContMDiffRiemannianBundle P ω ThinPartFermi.Plane
      (fun p : Space => TangentSpace P p) := reg
  letI : IsContMDiffRiemannianBundle P 1 ThinPartFermi.Plane
      (fun p : Space => TangentSpace P p) := IsContMDiffRiemannianBundle.of_le (n := ω) (by simp)
  letI : IsFiniteMeasure mu0 := by
    rw [← T3NativeWPMeasure.native_volume G]
    exact T3NativeWPMeasure.finite_native_volume G
  intro ν
  let m (q : K) : Space → ℝ := fun p => ‖selectedLinear G (ν q) p‖ ^ 2
  have hm (q : K) : MemLp (m q) 2 mu0 := by
    have hz : MemLp (selectedLinear G (ν q)) ∞ mu0 := (directionCoefficient G mu0 (ν q)).property
    have hc : Continuous (fun z : ℂ => ‖z‖ ^ 2) := by fun_prop
    have hmeas : AEStronglyMeasurable (m q) mu0 :=
      (hc.measurable.comp_aemeasurable hz.aestronglyMeasurable.aemeasurable).aestronglyMeasurable
    obtain ⟨k, hk⟩ := NativeBeltramiBounds.ae_bound_of_memLp_top hz
    apply MemLp.mono_exponent
      (memLp_top_of_bound hmeas (max k 0 ^ 2) ?_) (by simp)
    filter_upwards [hk] with p hp
    change ‖‖selectedLinear G (ν q) p‖ ^ 2‖ ≤ max k 0 ^ 2
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (hp.trans (le_max_left _ _)) 2
  let ψ (q : K) : H0 := NativeReferenceLoads.resolvent G.group G.disjoint G.projection G.quotient
    G.projection_eq G.localDiffeo HG A ((hm q).toLp (m q))
  refine ⟨ψ, ?_, ?_, ?_⟩
  · intro q u
    exact NativeReferenceLoads.resolvent_weak_integral G.group G.disjoint G.projection G.quotient
      G.projection_eq G.localDiffeo HG A (m q) (hm q) u
  · intro u v h
    letI : NormedAddCommGroup H0 := ThinPartSourceH1.scalarNormedGroup G.group G.disjoint
      G.projection G.quotient G.projection_eq G.localDiffeo HG A
    letI : NormedSpace ℝ H0 := ThinPartSourceH1.scalarNormedSpace G.group G.disjoint
      G.projection G.quotient G.projection_eq G.localDiffeo HG A
    letI : InnerProductSpace ℝ H0 := ThinPartSourceH1.scalarInnerProduct G.group G.disjoint
      G.projection G.quotient G.projection_eq G.localDiffeo HG A
    letI : CompleteSpace H0 := ThinPartSourceH1.scalar_complete G.group G.disjoint
      G.projection G.quotient G.projection_eq G.localDiffeo HG A
    let a₀ := LocalMaximalitySourceShifted.reference G.group G.disjoint G.projection G.quotient
      G.projection_eq G.localDiffeo HG A
    obtain ⟨z, _, hu⟩ := a₀.existsUnique_weak (a₀.form u)
    exact (hu u (fun _ => rfl)).trans (hu v (fun b => (h b).symm)).symm
  · intro c u
    change (sv (c • u) : Space → ℝ) =ᵐ[mu0] _
    rw [T3NativeGeneratorAction.value_smul G.group G.disjoint G.projection G.quotient
      G.projection_eq G.localDiffeo HG A c u]
    filter_upwards [Lp.coeFn_smul c (sv u)] with p hp
    simpa only [Pi.smul_apply, smul_eq_mul] using hp

end Native

section Rows

variable {V : Type*} [AddCommGroup V] [Module ℝ V]
variable (vol : Measure Space) [IsFiniteMeasure vol]
variable (D0 M0 : LinearMap.BilinForm ℝ V) (d : V →ₗ[ℝ] (Space → ℂ))
variable (hd : ∀ u, MemLp (d u) 2 vol) (ev : V → Space → ℝ)
variable (ν : K →ₗ[ℝ] (Fin 3 → ℂ)) (F : Fin 3 → V) (χ : Fin 3 → Fin 3 → V)
variable (Q2 M2 : Fin 3 → (Fin 3 → ℂ) →ₗ[ℝ] (Fin 3 → ℂ) →ₗ[ℝ] ℝ) (lam : ℝ)
local notation "mu" => (fun q => selectedLinear G (ν q))

set_option maxHeartbeats 600000 in
/-- Exact covariance fields, in the order of the raw trace ledger. The
physical diagonal identification is shared across all five d rows. -/
theorem covariance_rows (hν : ∀ q n, ν q n = (q.1 n : ℂ) + I * (q.2 n : ℂ))
    (hgen : ∀ k : Generator, Nonempty (Action vol D0 M0 d ev mu F χ
      (signedDirection (axes k) k.sign k.sign)))
    (ha : Nonempty (Action vol D0 M0 d ev mu F χ anti))
    (ψ : K → V)
    (hweak : ∀ q u, D0 (ψ q) u + 2 * M0 (ψ q) u = ∫ p, ‖mu q p‖ ^ 2 * ev u p ∂vol)
    (hunq : ∀ u v, (∀ b, D0 u b + 2 * M0 u b = D0 v b + 2 * M0 v b) → u = v)
    (hev : ∀ (c : ℝ) u, ev (c • u) =ᵐ[vol] fun p => c * ev u p)
    (hdPhys : ∀ q, dForm ν Q2 M2 lam q = physicalDiagonal vol d ev mu F ψ lam q) :
    let D := dForm ν Q2 M2 lam
    let C := cForm ν (linearEnergy G vol d hd) (D0 - lam • M0) F χ
    (∀ v, D (sflip s01 v) = D v) ∧ (∀ v, D (sflip s02 v) = D v) ∧
    (∀ v, D (anti v) = D v) ∧ (∀ v, D (rot cycleSign cycleSign v) = D v) ∧
    (∀ v, D (phase v) = D v) ∧
    (∀ v, C (sflip s01 v) = C v) ∧ (∀ v, C (sflip s02 v) = C v) ∧
    (∀ v, C (anti v) = C v) ∧ (∀ v, C (rot cycleSign cycleSign v) = C v) ∧
    (∀ i, cycleSign i ^ 2 = 1) ∧ (∀ i, cycleSign i ^ 2 = 1) := by
  intro D C
  obtain ⟨a⟩ := ha
  obtain ⟨az⟩ := hgen .negation
  obtain ⟨ax⟩ := hgen .reciprocal
  obtain ⟨ac⟩ := hgen .cycle
  let axz := compose_action ax az
  have hD {f : K → K} (A : Action vol D0 M0 d ev mu F χ f) (q : K) : D (f q) = D q :=
    (hdPhys (f q)).trans ((physicalDiagonal_action A ψ hweak hunq hev lam q).trans (hdPhys q).symm)
  have hC {f : K → K} (A : Action vol D0 M0 d ev mu F χ f) (q : K) : C (f q) = C q :=
    cForm_action ν (linearEnergy G vol d hd) (fun _ _ _ => rfl) A lam q
  refine ⟨?_, ?_, hD a, ?_, ?_, ?_, ?_, hC a, ?_, cycleSign_sq, cycleSign_sq⟩
  · intro v
    simpa only [(generator_directions v).1] using hD az v
  · intro v
    simpa only [Function.comp_apply, (generator_directions v).2.1] using hD axz v
  · intro v
    simpa only [(generator_directions v).2.2] using hD ac v
  · intro v
    exact (hdPhys (phase v)).trans ((physicalDiagonal_phase ψ lam
      (selected_phase G ν hν) hweak hunq v).trans (hdPhys v).symm)
  · intro v
    simpa only [(generator_directions v).1] using hC az v
  · intro v
    simpa only [Function.comp_apply, (generator_directions v).2.1] using hC axz v
  · intro v
    simpa only [(generator_directions v).2.2] using hC ac v

end Rows

end Bolza.NativeTraceCovariance

run_cmd do
  for n in [``Bolza.NativeTraceCovariance.axes,
      ``Bolza.NativeTraceCovariance.axes_index,
      ``Bolza.NativeTraceCovariance.trialSign,
      ``Bolza.NativeTraceCovariance.trialSign_sq,
      ``Bolza.NativeTraceCovariance.signedDirection,
      ``Bolza.NativeTraceCovariance.cycleSign,
      ``Bolza.NativeTraceCovariance.cycleSign_sq,
      ``Bolza.NativeTraceCovariance.generator_directions,
      ``Bolza.NativeTraceCovariance.antipodal_direction,
      ``Bolza.NativeTraceCovariance.coordinates_action,
      ``Bolza.NativeTraceCovariance.coordinates_even_pow,
      ``Bolza.NativeTraceCovariance.branch_action,
      ``Bolza.NativeTraceCovariance.envelope_action,
      ``Bolza.NativeTraceCovariance.doubletAxis,
      ``Bolza.NativeTraceCovariance.doubletAxis_action,
      ``Bolza.NativeTraceCovariance.doublet_zero,
      ``Bolza.NativeTraceCovariance.doublet_plus_minus,
      ``Bolza.NativeTraceCovariance.tripletAxial_action,
      ``Bolza.NativeTraceCovariance.triplet_action,
      ``Bolza.NativeTraceCovariance.chiS_axis_matrix,
      ``Bolza.NativeTraceCovariance.chiS_action,
      ``Bolza.NativeTraceCovariance.correctorValue_action,
      ``Bolza.NativeTraceCovariance.pullCoefficient,
      ``Bolza.NativeTraceCovariance.pull_sphere,
      ``Bolza.NativeTraceCovariance.selected_raw,
      ``Bolza.NativeTraceCovariance.selected_phase,
      ``Bolza.NativeTraceCovariance.Action,
      ``Bolza.NativeTraceCovariance.compose_action,
      ``Bolza.NativeTraceCovariance.variation_action,
      ``Bolza.NativeTraceCovariance.cForm_action,
      ``Bolza.NativeTraceCovariance.twist_norm,
      ``Bolza.NativeTraceCovariance.coefficient_sq_action,
      ``Bolza.NativeTraceCovariance.gradient_sq_action,
      ``Bolza.NativeTraceCovariance.physicalDiagonal,
      ``Bolza.NativeTraceCovariance.response_action,
      ``Bolza.NativeTraceCovariance.physicalDiagonal_action,
      ``Bolza.NativeTraceCovariance.physicalDiagonal_phase,
      ``Bolza.NativeTraceCovariance.aligned_action,
      ``Bolza.NativeTraceCovariance.native_generator_with_trial,
      ``Bolza.NativeTraceCovariance.native_generator,
      ``Bolza.NativeTraceCovariance.native_antipodal_with_trial,
      ``Bolza.NativeTraceCovariance.native_antipodal,
      ``Bolza.NativeTraceCovariance.native_reference_response,
      ``Bolza.NativeTraceCovariance.covariance_rows] do
    let info ← Lean.getConstInfo n
    if info.type.hasSorry then Lean.throwError m!"{n}: recovery in type"
    if let some value := info.value? then
      if value.hasSorry then Lean.throwError m!"{n}: recovery in value"

#print axioms Bolza.NativeTraceCovariance.axes
#print axioms Bolza.NativeTraceCovariance.axes_index
#print axioms Bolza.NativeTraceCovariance.trialSign
#print axioms Bolza.NativeTraceCovariance.trialSign_sq
#print axioms Bolza.NativeTraceCovariance.signedDirection
#print axioms Bolza.NativeTraceCovariance.cycleSign
#print axioms Bolza.NativeTraceCovariance.cycleSign_sq
#print axioms Bolza.NativeTraceCovariance.generator_directions
#print axioms Bolza.NativeTraceCovariance.antipodal_direction
#print axioms Bolza.NativeTraceCovariance.coordinates_action
#print axioms Bolza.NativeTraceCovariance.coordinates_even_pow
#print axioms Bolza.NativeTraceCovariance.branch_action
#print axioms Bolza.NativeTraceCovariance.envelope_action
#print axioms Bolza.NativeTraceCovariance.doubletAxis
#print axioms Bolza.NativeTraceCovariance.doubletAxis_action
#print axioms Bolza.NativeTraceCovariance.doublet_zero
#print axioms Bolza.NativeTraceCovariance.doublet_plus_minus
#print axioms Bolza.NativeTraceCovariance.tripletAxial_action
#print axioms Bolza.NativeTraceCovariance.triplet_action
#print axioms Bolza.NativeTraceCovariance.chiS_axis_matrix
#print axioms Bolza.NativeTraceCovariance.chiS_action
#print axioms Bolza.NativeTraceCovariance.correctorValue_action
#print axioms Bolza.NativeTraceCovariance.pullCoefficient
#print axioms Bolza.NativeTraceCovariance.pull_sphere
#print axioms Bolza.NativeTraceCovariance.selected_raw
#print axioms Bolza.NativeTraceCovariance.selected_phase
#print axioms Bolza.NativeTraceCovariance.Action
#print axioms Bolza.NativeTraceCovariance.compose_action
#print axioms Bolza.NativeTraceCovariance.variation_action
#print axioms Bolza.NativeTraceCovariance.cForm_action
#print axioms Bolza.NativeTraceCovariance.twist_norm
#print axioms Bolza.NativeTraceCovariance.coefficient_sq_action
#print axioms Bolza.NativeTraceCovariance.gradient_sq_action
#print axioms Bolza.NativeTraceCovariance.physicalDiagonal
#print axioms Bolza.NativeTraceCovariance.response_action
#print axioms Bolza.NativeTraceCovariance.physicalDiagonal_action
#print axioms Bolza.NativeTraceCovariance.physicalDiagonal_phase
#print axioms Bolza.NativeTraceCovariance.aligned_action
#print axioms Bolza.NativeTraceCovariance.native_generator_with_trial
#print axioms Bolza.NativeTraceCovariance.native_generator
#print axioms Bolza.NativeTraceCovariance.native_antipodal_with_trial
#print axioms Bolza.NativeTraceCovariance.native_antipodal
#print axioms Bolza.NativeTraceCovariance.native_reference_response
#print axioms Bolza.NativeTraceCovariance.covariance_rows

#print axioms Bolza.NativeTraceCovariance.native_generator_with_trial_permutation
