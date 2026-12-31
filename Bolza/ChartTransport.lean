/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module
public import Mathlib.Geometry.Manifold.VectorField.Pullback
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

/-! Chart transport of tangent coordinates (covector law, local step).

Generic over a manifold M modelled on ℂ with the real model `𝓘(ℝ,ℂ)`, as for the actual
`CurveAtlas` charts. For charts `e` at p and `e'` at f p in the atlas, write
`written e e' f w = e' (f (e.symm w))` (for the actual generators this is literally
`Generator.coordinate`).

* `mdiff_of_written`: f is differentiable at p when it is continuous there and `written`
  has a complex derivative d at `e p`.
* `chart_transport`: then `de'_{f p} (df_p v) = d · de_p v`: the derivative multiplies chart
  tangent coordinates (`LocalConformalFrame.coordinates`) by d.
* `coefficient_transport`: with the density law `r = r' ‖d‖²`
  (`Generator.DensityInvariant`), the normalized conjugate coordinate
  `(√r/2) · conj(c/d)` of the pulled vector equals `(√r'/2) · conj c` times
  `d/‖d‖ = GeneratorTransport.pullPhase d`.

So in one chart pair the pullback `dφ⁻¹ w` of a vector w at φ p has local coefficient equal to
the coefficient of w times the unit phase `pullPhase d`, as the `FormPullback.Change` covector
law requires. Not in this file: the actual instance (CurveAtlas charts, IsManifold for `𝓘(ℝ,ℂ)`, the
generator transition `Generator.coordinate`, its derivative), the change of cell charts by
`FrameChange` phases, the P/Ic tangent bridge `tangentEquiv`, and the a.e. assembly. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
namespace Bolza.ChartTransport
open Topology Filter Complex
open scoped Manifold ComplexConjugate

local notation "Ic" => 𝓘(ℝ, ℂ)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold Ic 1 M]

/-- A chart tangent vector of the complex model space, read as a complex number. -/
def toC {x : ℂ} (v : TangentSpace Ic x) : ℂ := v

/-- Transition of `f` written in the charts `e` (at p) and `e'` (at f p). -/
def written (e e' : OpenPartialHomeomorph M ℂ) (f : M → M) : ℂ → ℂ :=
  fun w => e' (f (e.symm w))

omit [ChartedSpace ℂ M] [IsManifold Ic 1 M] in
theorem written_eventually (e e' : OpenPartialHomeomorph M ℂ) (f : M → M) {p : M}
    (hp : p ∈ e.source) :
    (fun x => e' (f x)) =ᶠ[𝓝 p] (fun x => written e e' f (e x)) := by
  filter_upwards [e.open_source.mem_nhds hp] with x hx
  simp only [written, e.left_inv hx]

/-- Differentiability of `f` from its complex-differentiable chart transition. -/
theorem mdiff_of_written (e e' : OpenPartialHomeomorph M ℂ) (he : e ∈ atlas ℂ M)
    (he' : e' ∈ atlas ℂ M) (f : M → M) (p : M) (hp : p ∈ e.source) (hfp : f p ∈ e'.source)
    (hc : ContinuousAt f p) (d : ℂ) (hF : HasDerivAt (written e e' f) d (e p)) :
    MDifferentiableAt Ic Ic f p := by
  rw [← mdifferentiableWithinAt_univ, mdifferentiableWithinAt_iff_of_mem_maximalAtlas
    (IsManifold.subset_maximalAtlas he) (IsManifold.subset_maximalAtlas he') hp hfp]
  refine ⟨hc.continuousWithinAt, ?_⟩
  have hw : (↑(e'.extend Ic) ∘ f ∘ ↑(e.extend Ic).symm) = written e e' f := by
    funext w
    simp [written, OpenPartialHomeomorph.extend]
  rw [hw]
  simpa using (hF.differentiableAt.restrictScalars ℝ).differentiableWithinAt

/-- Chart-coordinate chain rule: if `f` written in complex charts has complex derivative `d`,
then `f` is differentiable and its derivative multiplies chart tangent coordinates by `d`. -/
theorem chart_transport (e e' : OpenPartialHomeomorph M ℂ) (he : e ∈ atlas ℂ M)
    (he' : e' ∈ atlas ℂ M) (f : M → M) (p : M) (hp : p ∈ e.source) (hfp : f p ∈ e'.source)
    (hf : MDifferentiableAt Ic Ic f p) (d : ℂ)
    (hF : HasDerivAt (written e e' f) d (e p)) (v : TangentSpace Ic p) :
    toC (mfderiv Ic Ic e' (f p) (mfderiv Ic Ic f p v)) = d * toC (mfderiv Ic Ic e p v) := by
  have he'd : MDifferentiableAt Ic Ic e' (f p) := mdifferentiableAt_atlas he' hfp
  have hed : MDifferentiableAt Ic Ic e p := mdifferentiableAt_atlas he hp
  have hFd : MDifferentiableAt Ic Ic (written e e' f) (e p) :=
    (hF.differentiableAt.restrictScalars ℝ).mdifferentiableAt
  have h1 : mfderiv Ic Ic (e' ∘ f) p = (mfderiv Ic Ic e' (f p)).comp (mfderiv Ic Ic f p) :=
    mfderiv_comp p he'd hf
  have h2 : mfderiv Ic Ic (e' ∘ f) p = mfderiv Ic Ic (written e e' f ∘ e) p :=
    Filter.EventuallyEq.mfderiv_eq (written_eventually e e' f hp)
  have h3 : mfderiv Ic Ic (written e e' f ∘ e) p =
      (mfderiv Ic Ic (written e e' f) (e p)).comp (mfderiv Ic Ic e p) :=
    mfderiv_comp p hFd hed
  have h4 : mfderiv Ic Ic (written e e' f) (e p) = fderiv ℝ (written e e' f) (e p) :=
    mfderiv_eq_fderiv
  have h5 : fderiv ℝ (written e e' f) (e p) =
      ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) d).restrictScalars ℝ) :=
    (hF.hasFDerivAt.restrictScalars ℝ).fderiv
  have hc := congrArg (fun L => L v) (h1.symm.trans (h2.trans h3))
  simp only [ContinuousLinearMap.comp_apply, h4, h5] at hc
  unfold toC
  rw [hc]
  show (ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) d) (toC (mfderiv Ic Ic e p v)) =
    d * toC (mfderiv Ic Ic e p v)
  rw [ContinuousLinearMap.smulRight_apply]
  simp [smul_eq_mul, mul_comm]

/-- The pulled local coefficient: with the density law `r = r' ‖d‖²`, the normalized
conjugate coordinate at the source is the target one times `pullPhase d = d/‖d‖`. -/
theorem coefficient_transport (c d : ℂ) (r r' : ℝ) (hd : d ≠ 0) (hr' : 0 ≤ r')
    (hr : r = r' * ‖d‖ ^ 2) :
    ((Real.sqrt r / 2 : ℝ) : ℂ) * conj (c / d) =
      (((Real.sqrt r' / 2 : ℝ) : ℂ) * conj c) * (d / (‖d‖ : ℂ)) := by
  have hn : ‖d‖ ≠ 0 := norm_ne_zero_iff.mpr hd
  have hsq : Real.sqrt r = Real.sqrt r' * ‖d‖ := by
    rw [hr, Real.sqrt_mul hr', Real.sqrt_sq (norm_nonneg d)]
  have hdd : (‖d‖ : ℂ) ^ 2 = conj d * d := by
    rw [← Complex.ofReal_pow, Complex.sq_norm, normSq_eq_conj_mul_self]
  have hnc : (‖d‖ : ℂ) ≠ 0 := by exact_mod_cast hn
  have hcd : conj d ≠ 0 := by simpa using hd
  rw [hsq, map_div₀]
  push_cast
  field_simp
  linear_combination (Real.sqrt r' * conj c) * hdd


end Bolza.ChartTransport

run_cmd do
  for n in [``Bolza.ChartTransport.written_eventually,
      ``Bolza.ChartTransport.mdiff_of_written,
      ``Bolza.ChartTransport.chart_transport,
      ``Bolza.ChartTransport.coefficient_transport] do
    let info ← Lean.getConstInfo n
    if info.type.hasSorry then Lean.throwError m!"{n}: recovery in TYPE"
    if let some value := info.value? then
      if value.hasSorry then Lean.throwError m!"{n}: recovery in VALUE"

#print axioms Bolza.ChartTransport.written_eventually
#print axioms Bolza.ChartTransport.mdiff_of_written
#print axioms Bolza.ChartTransport.chart_transport
#print axioms Bolza.ChartTransport.coefficient_transport
