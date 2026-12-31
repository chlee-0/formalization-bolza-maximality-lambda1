/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module
public import Bolza.NativeDirectionalEnergy
public import Bolza.NativeCorrectorIdentification

/-! Compose the directional and corrector identifications in the same raw coordinates.

The directional identity
`(t/κ) • ν (xh, yh) = normalizedDirection G x y` (`NativeDirectionalEnergy.member_evaluations`) and
the scale premises `Wraw = w / 2`, `x = t • DT xh` (`NativeCorrectorIdentification.
u_eq_nativeCorrector`) follow from ONE specialization of the raw coordinates:

* `ν (a, b) = a + i b` componentwise (`nuC`),
* `Wraw = w / 2`, so `κ = √(2 Wraw) = √w`,
* `x = t • DT xh` and `y = t • DT yh`.

* `hdir`: this specialization implies the bridge (by direct substitution).
* `member_identifications`: on the installed record (`install`) with the frozen
  literal correctors (`frozen`), the member's first form, its cubic form and the
  corrector columns are all identified at once: `Qa = l2Form`, `Qc = cubic` at `nativeMu G x y`,
  and `u i = nativeCorrector G A x i`.

Not here: that the physical member actually makes these coordinate choices (ν, Wraw, x, y) with
the record's `t`, `xh`, `yh`; the bound `hm` on `nativeMu`; covariance rows. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Bolza.NativeMemberBridge

open MeasureTheory Bundle
open scoped Manifold ContDiff ENNReal
open GluedCurve CurveAtlas TraceAssembledNative

attribute [local instance] T3AxialBaseline.sourcePseudoMetric
  T3AxialBaseline.sourceCharts T3AxialBaseline.sourceManifold

local notation "P" => 𝓘(ℝ, ThinPartFermi.Plane)
variable (G : WPNativeBolzaEvaluation.Geometry)
variable (A : ThinPartAmbientL2.Cover G.group G.disjoint)
local notation "gR" => LocalMaximalityModelMetric.bundle (gC := G.metric)
local notation "HG" => LocalMaximalityCurveDensityRegularity.cover_isometry
  G.metric G.projection G.localDiffeo G.pullback
local notation "H0" => ThinPartSourceH1.ScalarH1 G.group G.disjoint G.projection G.quotient
  G.projection_eq G.localDiffeo HG A
local notation "mu0" => ThinPartSourceVolume.metricVolume G.group G.disjoint G.quotient
local notation "w" => T3NativeWPUnits.weight G

/-- The physical raw direction map `(a, b) ↦ a + i b`, componentwise. -/
def nuC : TraceQuadSlot.K →ₗ[ℝ] (Fin 3 → ℂ) where
  toFun q n := (q.1 n : ℂ) + Complex.I * (q.2 n : ℂ)
  map_add' q r := by
    funext n
    simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, Complex.ofReal_add]
    ring
  map_smul' c q := by
    funext n
    simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul,
      RingHom.id_apply, Complex.real_smul]
    ring

theorem nuC_apply (q : TraceQuadSlot.K) (n : Fin 3) :
    nuC q n = (q.1 n : ℂ) + Complex.I * (q.2 n : ℂ) := rfl

theorem nuC_pair (a b : Fin 3 → ℝ) (n : Fin 3) :
    nuC (a, b) n = (a n : ℂ) + Complex.I * (b n : ℂ) := rfl

/-- Specializing the raw coordinates gives the directional identity. -/
theorem hdir {V Ev Ef : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup Ev] [Module ℝ Ev]
    [AddCommGroup Ef] [Module ℝ Ef]
    (R : RawData V Ev Ef (Fin 3 → ℂ) Space) (x y : Fin 3 → ℝ)
    (hν : R.ν = nuC) (hW : R.Wraw = w / 2)
    (hx : x = R.t • T3Corrector.DT R.xh) (hy : y = R.t • T3Corrector.DT R.yh) :
    (R.t / R.κ) • R.ν (R.xh, R.yh) = T3NativeWPUnits.normalizedDirection G x y := by
  have hκ : R.κ = Real.sqrt w := by
    unfold RawData.κ
    rw [hW, show 2 * (w / 2) = w by ring]
  have hDx : T3Corrector.DT x = R.t • R.xh := by
    rw [hx, map_smul, T3Corrector.DT_involution]
  have hDy : T3Corrector.DT y = R.t • R.yh := by
    rw [hy, map_smul, T3Corrector.DT_involution]
  funext n
  have h1 : T3Corrector.DT x n = R.t * R.xh n := by rw [hDx, Pi.smul_apply, smul_eq_mul]
  have h2 : T3Corrector.DT y n = R.t * R.yh n := by rw [hDy, Pi.smul_apply, smul_eq_mul]
  rw [hν, hκ, Pi.smul_apply, nuC_pair, Complex.real_smul]
  simp only [T3NativeWPUnits.normalizedDirection]
  rw [T3QuadraticDictionary.direction_eq, h1, h2]
  push_cast
  ring

/-- Both task 9 identifications at once, on the installed record with the frozen correctors. -/
theorem member_identifications {Ev Ef : Type*} [AddCommGroup Ev] [Module ℝ Ev]
    [AddCommGroup Ef] [Module ℝ Ef] :
    letI : RiemannianBundle (fun p : Space => TangentSpace P p) := gR
    letI : IsFiniteMeasure mu0 := LocalMaximalityModelSourceTrial.finite_volume
      (gC := G.metric) G.group G.disjoint G.projection G.quotient G.projection_eq
      G.localDiffeo HG
    ∀ (R : RawData H0 Ev Ef (Fin 3 → ℂ) Space) (x y : Fin 3 → ℝ)
      (D : H0 →ₗ[ℝ] (Space → ℂ)) (hd : ∀ u, MemLp (D u) 2 mu0)
      (k : ℝ) (hk : 0 ≤ k)
      (hmu : AEStronglyMeasurable (T3NativeFullEnergy.nativeMu G x y) mu0)
      (hm : ∀ᵐ p ∂mu0, ‖T3NativeFullEnergy.nativeMu G x y p‖ ≤ k),
      R.ν = nuC → R.Wraw = w / 2 → x = R.t • T3Corrector.DT R.xh →
      y = R.t • T3Corrector.DT R.yh → R.χ = NativeCorrectorIdentification.frozen G A →
      (NativeDirectionalEnergy.install G mu0 D hd R).Qa =
          GradientForm.l2Form mu0 D hd (T3NativeFullEnergy.nativeMu G x y) k hmu hm ∧
        (NativeDirectionalEnergy.install G mu0 D hd R).Qc =
          HigherEnergy.cubic mu0 D hd (T3NativeFullEnergy.nativeMu G x y) k hk hmu hm ∧
        ∀ i, (NativeDirectionalEnergy.install G mu0 D hd R).u i =
          T3JointNativeForms.nativeCorrector G A x i := by
  letI : RiemannianBundle (fun p : Space => TangentSpace P p) := gR
  letI : IsFiniteMeasure mu0 := LocalMaximalityModelSourceTrial.finite_volume
    (gC := G.metric) G.group G.disjoint G.projection G.quotient G.projection_eq
    G.localDiffeo HG
  intro R x y D hd k hk hmu hm hν hW hx hy hχ
  obtain ⟨h1, h2⟩ := NativeDirectionalEnergy.member_evaluations G mu0 D hd R x y
    (hdir G R x y hν hW hx hy) k hk hmu hm
  exact ⟨h1, h2, NativeCorrectorIdentification.u_eq_nativeCorrector G A
    (NativeDirectionalEnergy.install G mu0 D hd R) x hχ hW hx⟩

end Bolza.NativeMemberBridge

run_cmd do
  for n in [``Bolza.NativeMemberBridge.nuC, ``Bolza.NativeMemberBridge.nuC_apply,
      ``Bolza.NativeMemberBridge.nuC_pair, ``Bolza.NativeMemberBridge.hdir, ``Bolza.NativeMemberBridge.member_identifications] do
    let info ← Lean.getConstInfo n
    if info.type.hasSorry then Lean.throwError m!"{n}: recovery in TYPE"
    if let some value := info.value? then
      if value.hasSorry then Lean.throwError m!"{n}: recovery in VALUE"

#print axioms Bolza.NativeMemberBridge.nuC
#print axioms Bolza.NativeMemberBridge.nuC_apply
#print axioms Bolza.NativeMemberBridge.nuC_pair
#print axioms Bolza.NativeMemberBridge.hdir
#print axioms Bolza.NativeMemberBridge.member_identifications
