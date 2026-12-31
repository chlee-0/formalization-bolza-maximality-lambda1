/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module
public import Bolza.GeneratorCellTransport
public import Bolza.LocalMaximalityCurveH1Coefficient

/-! Covector law of the actual generators for the H1 gradient coefficient `raw`.

`LocalMaximalityCurveH1Coefficient.raw cover rho V` is `coefficient cover rho` of the
`tangentEquiv` image of a real-plane field V. The H1 action of a generator transports
gradients by `LocalMaximalitySourceIsometryH1.tfield` (`dᴾφ⁻¹ V ∘ φ`, `action_gradient`).

* `real_fwd`: `dᴾg_p (dᴾg⁻¹_{g p} w) = w` for the actual generators (real analytic
  diffeomorphisms `T3NativeGeneratorAction.realGenerator`).
* `raw_law`: for every actual generator g and every cover there is ONE unit phase function c
  with `raw Cv G.rho (tfield g V) p = raw Cv G.rho V (g p) · c p` for EVERY real-plane field
  V and EVERY point p. Proof: `GeneratorDensityInvariant.bridge` turns the real-plane chain
  rule into the complex hypothesis of `GeneratorCellTransport.cell_law`.

This is the exact (everywhere) covector law `raw (tfield V) = g.covector (raw V)` for a
`FormPullback.Change` with `anti = false` and phase c. Not in this file: packaging c as the `phase` of a
`Change` together with the map, measure preservation and the a.e. unit law, and the a.e.
assembly with `action_gradient`, `raw_congr_ae` and `FormPullbackAe.form_invariant_ae`. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace Bolza.GeneratorRawTransport
open Complex Topology Filter Bundle
open scoped Manifold ContDiff ComplexConjugate
open GluedCurve CurveAtlas GeneratorTransport

local notation "P" => 𝓘(ℝ,ThinPartFermi.Plane)
local notation "Ic" => 𝓘(ℝ,ℂ)

attribute [local instance] T3AxialBaseline.sourcePseudoMetric
  T3AxialBaseline.sourceCharts T3AxialBaseline.sourceManifold

variable (G : WPNativeBolzaEvaluation.Geometry) (Cv : MeasurableFrame.Cover)

include G in
/-- Real-plane chain rule for the inverse of an actual generator. -/
theorem real_fwd (g : Generator) (p : Space) (w : TangentSpace P (g.homeomorph p)) :
    mfderiv P P g.homeomorph p (mfderiv P P g.homeomorph.symm (g.homeomorph p) w) = w := by
  have hφ : ContMDiff P P ∞ (g.homeomorph : Space → Space) :=
    (T3NativeGeneratorAction.realGenerator G g).contMDiff.of_le le_top
  have hφs : ContMDiff P P ∞ (g.homeomorph.symm : Space → Space) :=
    (T3NativeGeneratorAction.realGenerator G g).symm.contMDiff.of_le le_top
  have hc := mfderiv_comp_apply_of_eq (g.homeomorph p) (hφ.mdifferentiable (by simp) p)
    (hφs.mdifferentiable (by simp) (g.homeomorph p)) (g.homeomorph.symm_apply_apply p) w
  have hid : (g.homeomorph ∘ g.homeomorph.symm) = id := funext g.homeomorph.apply_symm_apply
  rw [hid, mfderiv_id] at hc
  exact hc.symm

/-- The exact covector law for `raw` with ONE unit phase function. -/
theorem raw_law (g : Generator) :
    letI : RiemannianBundle (fun p : Space => TangentSpace P p) :=
      LocalMaximalityModelMetric.bundle (gC := G.metric)
    ∃ c : Space → ℂ, (∀ p, normSq (c p) = 1) ∧
      ∀ (V : Space → ThinPartFermi.Plane) (p : Space),
        LocalMaximalityCurveH1Coefficient.raw Cv G.rho
            (LocalMaximalitySourceIsometryH1.tfield g.homeomorph V) p =
          LocalMaximalityCurveH1Coefficient.raw Cv G.rho V (g.homeomorph p) * c p := by
  letI : RiemannianBundle (fun p : Space => TangentSpace P p) :=
    LocalMaximalityModelMetric.bundle (gC := G.metric)
  obtain ⟨c, hc1, hc2⟩ := GeneratorCellTransport.cell_law G Cv g
  refine ⟨c, hc1, fun V p => ?_⟩
  change LocalMaximalityCurveCoefficient.coefficient Cv G.rho
      (fun q => LocalMaximalityModelMetric.tangentEquiv q
        (LocalMaximalitySourceIsometryH1.tfield g.homeomorph V q)) p =
    LocalMaximalityCurveCoefficient.coefficient Cv G.rho
      (fun q => LocalMaximalityModelMetric.tangentEquiv q (V q)) (g.homeomorph p) * c p
  apply hc2
  have hb := GeneratorDensityInvariant.bridge g.homeomorph p
    (GeneratorDensityInvariant.generator_mdiff_all g p)
    (GeneratorDensityInvariant.generator_real_mdiff G g p)
    (LocalMaximalitySourceIsometryH1.tfield g.homeomorph V p)
  rw [← hb]
  congr 1
  exact real_fwd G g p (V (g.homeomorph p))

end Bolza.GeneratorRawTransport

run_cmd do
  for n in [``Bolza.GeneratorRawTransport.real_fwd,
      ``Bolza.GeneratorRawTransport.raw_law] do
    let info ← Lean.getConstInfo n
    if info.type.hasSorry then Lean.throwError m!"{n}: recovery in TYPE"
    if let some value := info.value? then
      if value.hasSorry then Lean.throwError m!"{n}: recovery in VALUE"

#print axioms Bolza.GeneratorRawTransport.real_fwd
#print axioms Bolza.GeneratorRawTransport.raw_law
