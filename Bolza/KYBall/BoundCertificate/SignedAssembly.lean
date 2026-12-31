/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.BoundCertificate.NativeVariation
import Bolza.KYBall.BoundCertificate.Beltrami
import Bolza.KYBall.FrameNeg

/-! The signed KY bounds assemble the splitting row, the common Beltrami cap,
and the six remaining rows for a common choice of frame sign.

## Source and evidence

* KY gives the inputs, the octagon trial, the errors and the integrals.
* `HLineTrial.trial` is the 16-term `NativeMemberUnionTemple.raw5` of the Temple reference.
  The KY bounds use the degree-52 octagon residual trial. These are distinct
  triples and the Temple Rayleigh evidence does not enclose the KY trial rows.
* The computation outputs include checked arithmetic and a diagnostic for the alpha convention
  (`certified=false`).

## Trial rows and native error budgets

Write `h_i = f_i/m`, put `F_h = Σ h_i²`, `G_h = Σ |∇h_i|²` and
`Z_i^h = h_(i+1)² - h_(i+2)²` with cyclic indices. Set
`u_i = ‖φ_i-h_i‖₂`, `g_i = √Q₀(φ_i-h_i)`, and `v_i = ‖φ_i-h_i‖∞`.
These norms use `Reference.value`, `Reference.energy` and the same actual
native volume. KY takes `u_i ≤ .25ε`, `g_i ≤ .7ε`, `v_i ≤ ε`,
`ε = 10⁻⁷`, unit L2 columns, gradient norms at most two, and sup norms
at most one. The centering in `eigenNorm` uses actual area `4π`.
The WP axes are `Inputs.mu G i`, including the `-2z` sign.
`Reference.gradient` is half the complex gradient in the selected frame.
The contraction is `-8 Re ∫ ν a b dA` in these half-gradients,
or `-2 Re ∫ ν (2a)(2b) dA` in the source disk coframe.

With `M = ‖S‖∞`, `σ = .378`, the following sufficient costs are the
KY product bounds. For the square rows use
`L_i = (‖φ_i‖∞+‖h_i‖∞) u_i` and
`K_i = 2(‖h_i‖∞ g_i + v_i ‖∇φ_i‖₂)`.
Then `LZ_i = L_(i+1)+L_(i+2)` and `KZ_i = K_(i+1)+K_(i+2)`
bound the L2 and energy-seminorm errors of the quadratic corrector.
The transfer estimates apply to the outward-rounded quadrature results.
They require the chart, trial and error identifications.

| Field | Trial quantity and dependency for transfer | Existing evidence |
| --- | --- | --- |
| `beltrami` | No eigenfunction trial. KY needs the native WP norm `n²` and a pointwise cap for `(1-x)²|L|`. These imply `S ≤ 2/n²` via the native chart. `Beltrami.axis_cap` consumes the resulting a.e. field. | The computation gives the cap and `1/n < .377787`. |
| `splitting` | `trialAlpha h = Q₁^{I μ₂}(h₀,h₁)`. KY bounds the cost by `2σ(g₀ ‖∇φ₁‖₂ + ‖∇h₀‖₂ g₁)`. The Lean row uses both trial energies and the two Dirichlet errors, with the explicit extra quadratic product from `BilinearTransfer.transfer_of_energy_le`. | Trial centre `-2.000803` within `10⁻⁶`, final `(-2.0008029,-2.0008023)`. |
| `energy` | `(2/3)∫ S G_h dA`. KY cost `(2M/3) Σ g_i(‖∇φ_i‖₂+‖∇h_i‖₂)`. Requires the weighted weak-gradient square on the same native coefficient map. | Final `(1.7784780,1.7784784)`. |
| `mass` | `(1/3)∫ S F_h dA`. KY cost `(M/3) Σ u_i(‖φ_i‖₂+‖h_i‖₂)`. Requires the unit native mass normalization and L2 errors. | Final `(0.2422682,0.2422683)`. |
| `eigenNorm` | `‖F_h-3/(4π)‖₂`. KY cost `Σ L_i`. Requires `Reference.ReferenceArea`, the square L2 product bound and the exact frame cap from `NativeEigenFrame.frame_bound`. | Final `(0.1663396,0.1663398)`. |
| `correctorMass` | `‖Z_i^h‖₂²`. KY cost `LZ_i(‖Z_i‖₂+‖Z_i^h‖₂)`. Requires the L2 square error and the corrector trial norm. | Final `(0.3363778,0.3363780)`. |
| `correctorEnergy` | `Q₀(Z_i^h)`. KY cost `KZ_i(‖∇Z_i‖₂+‖∇Z_i^h‖₂)`. Requires the weak product rule and both energy and uniform column errors. | Final `(2.7780639,2.7780694)`. |
| `mixed` | `Q₁^{μ_i}(h_i,Z_i^h)`. KY cost `2σ(g_i ‖∇Z_i‖₂ + ‖∇h_i‖₂ KZ_i)`. Requires the axis cap, corrector gradient error, and the positive pole normalization common to all components. | Final `(1.8547198,1.8547225)` for the chosen sign. |

## Approximation and remaining interfaces

The projection and Gram normalization estimates are
`EnergyGap.projection_bounds`, `Gram.projected_gram_posDef`,
`Orthonormalization.correction_sub_one_le`,
`Orthonormalization.polar_error_norm_sq_le` and
`FormTransfer.polar_error_energy_le`.
The last theorem adds the squared Gram correction in the eigenspace to
the complementary Dirichlet error. Its output has the form of the errors
consumed by the splitting theorem after identifying the lifted normalized
columns with `column P i` for a single common sign.

KY bounds the column errors using the octagon operator
residual, a gap above eight in the symmetry class, and the sign of the
projection coefficient.

The residual argument uses the H¹ lift and the weak operator equation
across the octagon mirrors, together with the native residual and norm
readouts. The normalized projected triple must agree with the ordered
frame used by the bounds.

The uniform estimate uses the Laplacian error and
`NativeDiskTransfer.disk_transfer` with its regularity hypotheses.
A Rayleigh bound for the Temple triple alone does not supply these inputs.

Using the aggregated integrals requires a factor of 96 from the native
chart and transport to each cyclic row. This transport uses the fixed
axes `μ_i`, the ordered frame and the signed corrector.

The six remaining rows enter as explicit premises of the assembly,
all for a common choice of frame sign.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Bolza.KYBall.BoundCertificate.SignedAssembly

open GluedCurve MeasureTheory WPNativeBolzaEvaluation
open NativeVariation Beltrami

variable {G : Geometry} {A : ThinPartAmbientL2.Cover G.group G.disjoint}

private theorem column_neg (P : Inputs.Frame G A) (i : Fin 3) :
    column (FrameNeg.neg P) i = -column P i := by
  apply Subtype.ext
  change Reference.value G A (column (FrameNeg.neg P) i) =
    -Reference.value G A (column P i)
  exact FrameNeg.value_lift_neg (P.phi i) (P.smooth i)

/-- The normalized signed entry has even degree in the eigenframe. -/
theorem alpha_neg (P : Inputs.Frame G A)
    (hS : ∀ᵐ p ∂BolzaSpectralInput.nativeVolume G, Inputs.S G p ≤ 2 * (0.378 : ℝ) ^ 2) :
    Inputs.alpha (FrameNeg.neg P) = Inputs.alpha P := by
  obtain ⟨B, hB, _⟩ := q1_bilinear (G := G) (A := A) (splittingDirection G) 0.378 (by norm_num)
    (splitting_measurable G).aestronglyMeasurable (splitting_cap G hS)
  have h (Q : Inputs.Frame G A) : B (column Q 0) (column Q 1) = Inputs.alpha Q :=
    (hB (column Q 0) (column Q 1)).trans
      (q1_lift (G := G) (A := A) (splittingDirection G) (Q.phi 0) (Q.phi 1)
        (Q.smooth 0) (Q.smooth 1))
  rw [← h (FrameNeg.neg P), ← h P]
  simp only [column_neg, map_neg, LinearMap.neg_apply, neg_neg]

/-- The six rows still needed after the Beltrami and signed alpha rows.
The mixed inequalities concern one common normalization for all three slots. -/
structure RemainingBounds (P : Inputs.Frame G A) : Prop where
  energy : Inputs.D P < 1.779
  mass : Inputs.J P < 0.2425
  eigenNorm : Inputs.l2 G (fun p => Inputs.F P p - 3 / (4 * Real.pi)) < 0.167
  correctorMass : ∀ i, 0.336 < Inputs.NZ P i ∧ Inputs.NZ P i < 0.337
  correctorEnergy : ∀ i, Inputs.HZ P i < 2.779
  mixed : ∀ i, 1.854 < Inputs.bZ P i

/-- A single disjunction assembles into exactly the premise for the signed KY bounds. -/
theorem signed_of_rows (P : Inputs.Frame G A)
    (hS : ∀ᵐ p ∂BolzaSpectralInput.nativeVolume G, Inputs.S G p ≤ 2 * (0.378 : ℝ) ^ 2)
    (hα : -2.001 < Inputs.alpha P ∧ Inputs.alpha P < -2)
    (hRows : RemainingBounds P ∨ RemainingBounds (FrameNeg.neg P)) :
    Inputs.Bounds P ∨ Inputs.Bounds (FrameNeg.neg P) := by
  have assemble (Q : Inputs.Frame G A) (hQ : -2.001 < Inputs.alpha Q ∧ Inputs.alpha Q < -2)
      (r : RemainingBounds Q) : Inputs.Bounds Q :=
    ⟨hS, hQ, r.energy, r.mass, r.eigenNorm, r.correctorMass, r.correctorEnergy, r.mixed⟩
  rcases hRows with h | h
  · exact Or.inl (assemble P hα h)
  · exact Or.inr (assemble (FrameNeg.neg P) (by simpa only [alpha_neg P hS] using hα) h)

end Bolza.KYBall.BoundCertificate.SignedAssembly
