/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module
public import Bolza.ReflectionChartTransport

/-! Chart-level Beltrami law of the actual antiholomorphic reflection.

For p in the chart (i,k) and R p in a same-side chart (i,l), with
D = `ReflectionChartTransport.derivative i i k l (chart i k p)`:

  `conj (beltrami n ρ i l (R p)) · conj (pullPhase (conj D))² = sign n · beltrami n ρ i k p`

with `GlobalReflection.sign = ![1,-1,1]`. Proof: `ReflectionDifferential.source_pullback`
at z = t = 1 with `fderiv_formula` gives `q_l(R p)·D² = sign n · conj q_k(p)`; the derived
`density_law` gives `ρ_ik = ρ_il · ‖D‖²`; `anti_transport` is the algebra. The phase
`pullPhase (conj D)` is the one of `ReflectionChartTransport.coefficient_law`.

* `anti_transport`: the conjugate-linear analogue of `GeneratorTransport.normalized_transport`.
* `chart_beltrami`: the law above (anti = true form of `Change.beltrami` in ONE chart pair).

Not yet: the cell-level and global laws on the cover (the cell chart of R p and
`beltrami_compatible`), the reflection `Change` with this Beltrami law, and the composite.
No splitting identity, family, WP coverage or radius follows. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace Bolza.ReflectionBeltramiChart
open Complex Topology Filter Bundle
open scoped Manifold ContDiff ComplexConjugate
open GluedCurve CurveAtlas ReflectionDifferential

/-- The conjugate-linear transport identity behind the reflection Beltrami law. -/
theorem anti_transport (a b D σ : ℂ) (r s : ℝ) (hD : D ≠ 0) (hs : s ≠ 0)
    (hab : b * D ^ 2 = σ * conj a) (hrs : r = s * ‖D‖ ^ 2) :
    conj (conj b / (s : ℂ)) * conj (GeneratorTransport.pullPhase (conj D)) ^ 2 = σ * (conj a / (r : ℂ)) := by
  have hn : (‖D‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hD
  have hs' : (s : ℂ) ≠ 0 := by exact_mod_cast hs
  have hdc : (‖D‖ : ℂ) ^ 2 = conj D * D := by
    rw [← Complex.ofReal_pow, Complex.sq_norm, normSq_eq_conj_mul_self]
  have hcD : conj D ≠ 0 := by simpa using hD
  rw [hrs]
  simp only [GeneratorTransport.pullPhase, map_div₀, Complex.conj_conj, Complex.conj_ofReal,
    Complex.norm_conj, Complex.ofReal_mul, Complex.ofReal_pow]
  rw [div_pow, hdc]
  field_simp
  linear_combination hab

attribute [local instance] T3AxialBaseline.sourcePseudoMetric
  T3AxialBaseline.sourceCharts T3AxialBaseline.sourceManifold

variable (G : WPNativeBolzaEvaluation.Geometry)

/-- The reflection Beltrami law in ONE same-side chart pair. -/
theorem chart_beltrami (n : Fin 3) (i : Bool) (k l : Kind) (p : Space)
    (hp : p ∈ (chart i k).source) (hq : GlobalReflection.reflection p ∈ (chart i l).source) :
    conj (QuadraticDifferential.beltrami n G.rho i l ⟨GlobalReflection.reflection p, hq⟩) *
        conj (GeneratorTransport.pullPhase
          (conj (ReflectionChartTransport.derivative i i k l (chart i k p)))) ^ 2 =
      (GlobalReflection.sign n : ℂ) * QuadraticDifferential.beltrami n G.rho i k ⟨p, hp⟩ := by
  have hw := ReflectionChartTransport.domain_mem i i k l p hp hq
  have hsp := ReflectionDifferential.source_pullback n i k l (chart i k p) hw 1 1
  rw [ReflectionChartTransport.fderiv_formula i i k l _ hw] at hsp
  simp only [map_one, mul_one] at hsp
  have hc : coordinateMap i i k l (chart i k p) = chart i l (GlobalReflection.reflection p) := by
    unfold coordinateMap
    rw [(chart i k).left_inv hp]
  rw [hc] at hsp
  have hr := ReflectionChartTransport.density_law G i i k l p hp hq
  unfold QuadraticDifferential.beltrami QuadraticDifferential.sourceField
  exact anti_transport (QuadraticDifferential.sourceCoefficient n i k (chart i k p))
    (QuadraticDifferential.sourceCoefficient n i l (chart i l (GlobalReflection.reflection p)))
    (ReflectionChartTransport.derivative i i k l (chart i k p)) (GlobalReflection.sign n : ℂ)
    (G.rho i k ⟨p, hp⟩) (G.rho i l ⟨GlobalReflection.reflection p, hq⟩)
    (ReflectionChartTransport.derivative_ne_zero G i i k l p hp hq)
    (ne_of_gt (G.positive _ _ _)) (by rw [← hsp]; ring) hr

end Bolza.ReflectionBeltramiChart

#print axioms Bolza.ReflectionBeltramiChart.anti_transport
#print axioms Bolza.ReflectionBeltramiChart.chart_beltrami
