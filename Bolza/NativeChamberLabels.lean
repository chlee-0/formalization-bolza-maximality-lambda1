/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module
public import Bolza.ThinPartCoordinateChambers
public import Bolza.T3NativeQuarter
public import Bolza.T3NativeReflectionAction

/-! All 48 signed coordinate permutations are realized by actual curve symmetries.

Labels are `ThinPartCoordinateChambers.Label` (a permutation σ and signs ε of `Fin 3`), acting
by `motion g x i = sign (ε i) * x (σ i)`.

Label algebra (no premise):
* `mul`, `motion_mul`: the label product with `motion (mul g k) = motion g ∘ motion k`.
* `generate`: a set of labels closed under `mul` that contains the five generator labels
  `LX` (`Octahedral.turnX`), `LZ` (`Octahedral.turnZ`), `LR` (`(v₀, v₁, −v₂)`),
  `LC` (`Octahedral.cycle`) and `LQ` (`(v₀, −v₂, v₁)`) contains every label. Proof: every label
  is `mul (diag ε) (perm σ)`; the eight sign labels are products of `LX`, `LZ`, `LR`; the
  transposition is `mul LQ LR`; the six permutations are words in it and the cycle.
* `basis_motion`: every literal axial trial term is equivariant under EVERY label.

Actual curve (SAME G, native volume `μN`, coordinates `SphereGeneratorAction.coordinates`):
* `realized`: for EVERY label g there is a homeomorphism D of the actual curve with
  `coordinates (D p) = motion g (coordinates p)` and `MeasurePreserving D μN μN`. The
  generators are the actual reciprocal, negation and cycle (`GeneratorTransport.Generator`),
  the antiholomorphic reflection and the quarter turn; their volume laws are derived from the
  native lift (no measure or isometry premise).
* `massDensity_motion`: the summed trial mass density `∑ₙ (trialₙ)²`, as a function of the
  coordinates, is invariant under every label.
* `mass_48`: `∫ ∑ₙ componentₙ² dμN = 48 · ∫_{chamber} ∑ₙ componentₙ² dμN`, where the chamber is
  `{p | 0 < c₂ < c₁ < c₀}` in the coordinates. Conditional on the explicit null-wall premises
  (`μN {cᵢ = 0} = 0`, `μN {cᵢ = ±cⱼ} = 0`, i ≠ j) and integrability of the density.

Not proved here: the null walls, the energy-density (`D0n`) chamber identity, the identification
of the chamber integral with the record cell enclosures, family, WP coverage, radius or local
maximality. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768
set_option backward.isDefEq.respectTransparency false
namespace Bolza.NativeChamberLabels
open Set Topology Filter Bundle MeasureTheory
open scoped Manifold ContDiff ENNReal
open GluedCurve GeneratorTransport
open ThinPartCoordinateChambers (Label V motion motion_apply sourceChamber)

attribute [local instance] T3AxialBaseline.sourcePseudoMetric
  T3AxialBaseline.sourceCharts T3AxialBaseline.sourceManifold
local notation "P" => 𝓘(ℝ,ThinPartFermi.Plane)
local notation "crd" => SphereGeneratorAction.coordinates
local notation "sgn" => ThinPartCoordinateChambers.sign

section Labels

theorem sign_xor (a b : Bool) : sgn (xor a b) = sgn a * sgn b := by
  cases a <;> cases b <;> norm_num [ThinPartCoordinateChambers.sign]

theorem motion_mul (g k : Label) (x : V) : motion (mul g k) x = motion g (motion k x) := by
  funext i
  simp only [motion_apply]
  show sgn (xor (g.2 i) (k.2 (g.1 i))) * x (k.1 (g.1 i)) =
    sgn (g.2 i) * (sgn (k.2 (g.1 i)) * x (k.1 (g.1 i)))
  rw [sign_xor, mul_assoc]

theorem label_ext {g k : Label} (h1 : ∀ i, g.1 i = k.1 i) (h2 : ∀ i, g.2 i = k.2 i) : g = k :=
  Prod.ext (Equiv.ext h1) (funext h2)

theorem decompose (g : Label) : g = mul (diag g.2) (perm g.1) :=
  label_ext (fun _ => rfl) (fun i => by simp [mul, diag, perm])

/-- Five generator labels generate all 48 labels under `mul`. -/
theorem generate (S : Set Label) (hmul : ∀ g ∈ S, ∀ k ∈ S, mul g k ∈ S)
    (hX : LX ∈ S) (hZ : LZ ∈ S) (hR : LR ∈ S) (hC : LC ∈ S) (hQ : LQ ∈ S) (g : Label) :
    g ∈ S := by
  have h1 := hmul _ hX _ hX
  have hXZ := hmul _ hX _ hZ
  have hXR := hmul _ hX _ hR
  have hZR := hmul _ hZ _ hR
  have hXZR := hmul _ hX _ hZR
  have key : ∀ k ∈ S, ∀ e : Fin 3 → Bool, (∀ i, (1 : Equiv.Perm (Fin 3)) i = k.1 i) →
      (∀ i, e i = k.2 i) → diag e ∈ S := by
    intro k hk e he1 he2
    rw [label_ext (g := diag e) (k := k) he1 he2]
    exact hk
  have hdiag : ∀ e : Fin 3 → Bool, diag e ∈ S := by
    intro e
    obtain ⟨a, b, c, rfl⟩ : ∃ a b c : Bool, e = ![a, b, c] :=
      ⟨e 0, e 1, e 2, funext fun i => by fin_cases i <;> rfl⟩
    cases a <;> cases b <;> cases c
    · exact key _ h1 _ (fun i => by fin_cases i <;> rfl) (fun i => by fin_cases i <;> rfl)
    · exact key _ hR _ (fun i => by fin_cases i <;> rfl) (fun i => by fin_cases i <;> rfl)
    · exact key _ hZR _ (fun i => by fin_cases i <;> rfl) (fun i => by fin_cases i <;> rfl)
    · exact key _ hZ _ (fun i => by fin_cases i <;> rfl) (fun i => by fin_cases i <;> rfl)
    · exact key _ hXR _ (fun i => by fin_cases i <;> rfl) (fun i => by fin_cases i <;> rfl)
    · exact key _ hX _ (fun i => by fin_cases i <;> rfl) (fun i => by fin_cases i <;> rfl)
    · exact key _ hXZ _ (fun i => by fin_cases i <;> rfl) (fun i => by fin_cases i <;> rfl)
    · exact key _ hXZR _ (fun i => by fin_cases i <;> rfl) (fun i => by fin_cases i <;> rfl)
  have hpm : ∀ σ τ : Equiv.Perm (Fin 3), perm σ ∈ S → perm τ ∈ S → perm (σ.trans τ) ∈ S := by
    intro σ τ hs ht
    rw [label_ext (g := perm (σ.trans τ)) (k := mul (perm σ) (perm τ)) (fun _ => rfl)
      (fun _ => rfl)]
    exact hmul _ hs _ ht
  have hT : perm swp ∈ S := by
    rw [label_ext (g := perm swp) (k := mul LQ LR) (fun i => by fin_cases i <;> rfl)
      (fun i => by fin_cases i <;> rfl)]
    exact hmul _ hQ _ hR
  have hone : perm 1 ∈ S := by
    rw [label_ext (g := perm 1) (k := perm (swp.trans swp)) (fun i => by fin_cases i <;> rfl)
      (fun _ => rfl)]
    exact hpm _ _ hT hT
  have hperm : ∀ σ : Equiv.Perm (Fin 3), perm σ ∈ S := by
    intro σ
    have hσ : σ = 1 ∨ σ = cyc ∨ σ = cyc.trans cyc ∨ σ = swp ∨ σ = swp.trans cyc ∨
        σ = swp.trans (cyc.trans cyc) := by
      revert σ
      decide
    rcases hσ with rfl | rfl | rfl | rfl | rfl | rfl
    · exact hone
    · exact hC
    · exact hpm _ _ hC hC
    · exact hT
    · exact hpm _ _ hT hC
    · exact hpm _ _ hT (hpm _ _ hC hC)
  rw [decompose g]
  exact hmul _ (hdiag _) _ (hperm _)

theorem motion_LX (v : V) : motion LX v = Matrix.mulVec Octahedral.turnX v := by
  funext i
  fin_cases i <;> simp [motion_apply, LX, diag, ThinPartCoordinateChambers.sign, Octahedral.turnX,
    Matrix.mulVec, dotProduct, Fin.sum_univ_succ]

theorem motion_LZ (v : V) : motion LZ v = Matrix.mulVec Octahedral.turnZ v := by
  funext i
  fin_cases i <;> simp [motion_apply, LZ, diag, ThinPartCoordinateChambers.sign, Octahedral.turnZ,
    Matrix.mulVec, dotProduct, Fin.sum_univ_succ]

theorem motion_LC (v : V) : motion LC v = Matrix.mulVec Octahedral.cycle v := by
  funext i
  fin_cases i <;> simp [motion_apply, LC, perm, cyc, ThinPartCoordinateChambers.sign,
    Octahedral.cycle, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]

theorem motion_LR (v : V) : motion LR v = ![v 0, v 1, -v 2] := by
  funext i
  fin_cases i <;> simp [motion_apply, LR, diag, ThinPartCoordinateChambers.sign]

theorem motion_LQ (v : V) : motion LQ v = ![v 0, -v 2, v 1] := by
  funext i
  fin_cases i <;> simp [motion_apply, LQ, swp, ThinPartCoordinateChambers.sign]

/-- Every literal axial trial term is equivariant under every one of the 48 labels. -/
theorem basis_motion (a b : ℕ) (c d : Fin 2) (g : Label) (v : V) :
    EquivariantTrial.basis a b c d (motion g v) = motion g (EquivariantTrial.basis a b c d v) := by
  refine generate {g | ∀ v, EquivariantTrial.basis a b c d (motion g v) =
      motion g (EquivariantTrial.basis a b c d v)} ?_ ?_ ?_ ?_ ?_ ?_ g v
  · intro g hg k hk v
    rw [motion_mul, motion_mul, hg, hk]
  · intro v
    rw [motion_LX, motion_LX]
    exact EquivariantTrial.basis_generator a b c d .reciprocal v
  · intro v
    rw [motion_LZ, motion_LZ]
    exact EquivariantTrial.basis_generator a b c d .negation v
  · intro v
    rw [motion_LR, motion_LR]
    exact EquivariantTrial.basis_reflection a b c d v
  · intro v
    rw [motion_LC, motion_LC]
    exact EquivariantTrial.basis_generator a b c d .cycle v
  · intro v
    rw [motion_LQ, motion_LQ]
    exact T3NativeQuarter.basis_quarter a b c d v

end Labels

section Density
variable {ι : Type*} (s : Finset ι) (coef : ι → ℝ) (a b : ι → ℕ) (c d : ι → Fin 2)

/-- The summed trial mass density as a function of the coordinates. -/
def massDensity (v : V) : ℝ :=
  ∑ n : Fin 3, (∑ j ∈ s, coef j * EquivariantTrial.basis (a j) (b j) (c j) (d j) v n) ^ 2

theorem massDensity_coordinates (p : Space) :
    massDensity s coef a b c d (crd p) =
      ∑ n : Fin 3, T3NativeTrialLaws.component s coef a b c d n p ^ 2 := rfl

theorem massDensity_motion (g : Label) (v : V) :
    massDensity s coef a b c d (motion g v) = massDensity s coef a b c d v := by
  unfold massDensity
  have h : ∀ n : Fin 3,
      (∑ j ∈ s, coef j * EquivariantTrial.basis (a j) (b j) (c j) (d j) (motion g v) n) ^ 2 =
        (∑ j ∈ s, coef j * EquivariantTrial.basis (a j) (b j) (c j) (d j) v (g.1 n)) ^ 2 := by
    intro n
    have e : ∑ j ∈ s, coef j * EquivariantTrial.basis (a j) (b j) (c j) (d j) (motion g v) n =
        sgn (g.2 n) * ∑ j ∈ s, coef j * EquivariantTrial.basis (a j) (b j) (c j) (d j) v (g.1 n) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [basis_motion, motion_apply]
      ring
    rw [e, mul_pow, ThinPartCoordinateChambers.sign_sq, one_mul]
  rw [Finset.sum_congr rfl (fun n _ => h n)]
  exact Equiv.sum_comp g.1
    (fun m => (∑ j ∈ s, coef j * EquivariantTrial.basis (a j) (b j) (c j) (d j) v m) ^ 2)

end Density

section Native
variable (G : WPNativeBolzaEvaluation.Geometry)
local notation "gR" => LocalMaximalityModelMetric.bundle (gC:=G.metric)
local notation "μN" => ThinPartSourceVolume.metricVolume G.group G.disjoint G.quotient

theorem reflection_coordinates (p : Space) :
    crd (GlobalReflection.homeomorph p) = motion LR (crd p) := by
  have hc : crd (GlobalReflection.reflection p) = ![crd p 0, crd p 1, -crd p 2] := by
    unfold SphereGeneratorAction.coordinates
    rw [GlobalReflection.sphere_surface]
    rfl
  exact hc.trans (motion_LR _).symm

/-- EVERY one of the 48 labels is realized by an actual homeomorphism of the curve that
preserves the native volume. -/
theorem realized (g : Label) :
    letI : RiemannianBundle (fun p : Space => TangentSpace P p) := gR
    ∃ D : Space ≃ₜ Space, (∀ p, crd (D p) = motion g (crd p)) ∧
      MeasurePreserving (D : Space → Space) μN μN := by
  letI : RiemannianBundle (fun p : Space => TangentSpace P p) := gR
  refine generate {g | ∃ D : Space ≃ₜ Space, (∀ p, crd (D p) = motion g (crd p)) ∧
      MeasurePreserving (D : Space → Space) μN μN} ?_ ?_ ?_ ?_ ?_ ?_ g
  · rintro g ⟨D, hD, hmD⟩ k ⟨E, hE, hmE⟩
    refine ⟨E.trans D, fun p => ?_, hmD.comp hmE⟩
    rw [motion_mul, Homeomorph.trans_apply, hD, hE]
  · exact ⟨Generator.reciprocal.homeomorph,
      fun p => (SphereGeneratorAction.coordinate_matrix .reciprocal p).trans (motion_LX _).symm,
      T3NativeTrialLaws.generator_measurePreserving G .reciprocal⟩
  · exact ⟨Generator.negation.homeomorph,
      fun p => (SphereGeneratorAction.coordinate_matrix .negation p).trans (motion_LZ _).symm,
      T3NativeTrialLaws.generator_measurePreserving G .negation⟩
  · exact ⟨GlobalReflection.homeomorph, reflection_coordinates,
      T3NativeReflectionAction.reflection_measurePreserving G⟩
  · exact ⟨Generator.cycle.homeomorph,
      fun p => (SphereGeneratorAction.coordinate_matrix .cycle p).trans (motion_LC _).symm,
      T3NativeTrialLaws.generator_measurePreserving G .cycle⟩
  · exact ⟨GlobalQuarter.homeomorph,
      fun p => (GlobalQuarter.coordinate_law p).trans (motion_LQ _).symm,
      T3NativeQuarter.quarter_measurePreserving G⟩

theorem coordinates_measurable : Measurable (crd : Space → V) :=
  (continuous_pi fun i => VectorTrial.coordinate_continuous i).measurable

/-- The trial mass integral is 48 times its chamber integral, under the explicit null-wall and
integrability premises. -/
theorem mass_48 {ι : Type*} (s : Finset ι) (coef : ι → ℝ) (a b : ι → ℕ) (c d : ι → Fin 2) :
    letI : RiemannianBundle (fun p : Space => TangentSpace P p) := gR
    (∀ i : Fin 3, μN {p | crd p i = 0} = 0) →
    (∀ i j : Fin 3, i ≠ j → μN {p | crd p i = crd p j} = 0) →
    (∀ i j : Fin 3, i ≠ j → μN {p | crd p i = -crd p j} = 0) →
    Integrable (fun p => ∑ n : Fin 3, T3NativeTrialLaws.component s coef a b c d n p ^ 2) μN →
    (∫ p, ∑ n : Fin 3, T3NativeTrialLaws.component s coef a b c d n p ^ 2 ∂μN) =
      48 * ∫ p in sourceChamber crd,
        ∑ n : Fin 3, T3NativeTrialLaws.component s coef a b c d n p ^ 2 ∂μN := by
  letI : RiemannianBundle (fun p : Space => TangentSpace P p) := gR
  intro h0 hp hn hi
  have hR : ∀ g : Label, ∃ D : Space ≃ₜ Space, (∀ p, crd (D p) = motion g (crd p)) ∧
      MeasurePreserving (D : Space → Space) μN μN := fun g => realized G g
  choose D hD hm using hR
  refine ThinPartCoordinateChambers.source_integral_48 μN crd coordinates_measurable
    (fun g => (D g).toMeasurableEquiv) (fun g x => hD g x)
    (fun g => MeasurePreserving.symm (D g).toMeasurableEquiv (hm g)) h0 hp hn _ hi ?_
  intro g x _
  have hx : (D g) ((D g).toMeasurableEquiv.symm x) = x :=
    (D g).toMeasurableEquiv.apply_symm_apply x
  have hy := hD g ((D g).toMeasurableEquiv.symm x)
  rw [hx] at hy
  rw [← massDensity_coordinates, ← massDensity_coordinates, hy, massDensity_motion]

end Native

end Bolza.NativeChamberLabels

run_cmd do
  for n in [
    ``Bolza.NativeChamberLabels.motion_mul,
    ``Bolza.NativeChamberLabels.generate,
    ``Bolza.NativeChamberLabels.basis_motion,
    ``Bolza.NativeChamberLabels.massDensity_motion,
    ``Bolza.NativeChamberLabels.realized,
    ``Bolza.NativeChamberLabels.mass_48] do
    let info ← Lean.getConstInfo n
    if info.type.hasSorry then Lean.throwError m!"{n}: recovery in TYPE"
    if let some value := info.value? then
      if value.hasSorry then Lean.throwError m!"{n}: recovery in VALUE"

#print axioms Bolza.NativeChamberLabels.motion_mul
#print axioms Bolza.NativeChamberLabels.generate
#print axioms Bolza.NativeChamberLabels.basis_motion
#print axioms Bolza.NativeChamberLabels.massDensity_motion
#print axioms Bolza.NativeChamberLabels.realized
#print axioms Bolza.NativeChamberLabels.mass_48
