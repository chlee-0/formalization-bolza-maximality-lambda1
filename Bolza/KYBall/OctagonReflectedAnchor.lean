/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.OctagonAxisDerivative
import Bolza.KYBall.OctagonMarkedAxisReadout
import Bolza.KYBall.OctagonTriangleInteriors
import Bolza.SpectralTrace.NativeDeckLiftSphereHolomorphic
import Bolza.SpectralTrace.NativeOctahedralRowsCoordinates

/-! A signed interior point for the reflected arithmetic chamber.

The stereographic marking is fixed. The KY comparison selects the positive ray
towards the first coordinate and the chamber with `Z ≥ X ≥ Y ≥ 0`.
The inward derivative supplies the strict signs on the reflected side.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Bolza.KYBall.OctagonReflectedAnchor

open Set Filter Topology GluedCurve
open scoped ContDiff Manifold UpperHalfPlane
open R2EOctagonBelyiSide.Action (pOct)
open R2EOctagonBelyiSide.Points (midpoint)
open R2EOctagonBelyiSide.NormalizedMap (Normalization octagonQuotient)
open R2EOctagonBelyiSide.SectorReflection (mirror mirror_re mirror_modulusSq)
open R2EOctagonBelyiSide.SphereComplex (finiteChart finiteChart_coe)
open R2FMetricTransport.Base (BiholomorphicComparison)
open R2AOctagonGenerators.MatrixBase (a u)
open WPNativeBolzaEvaluation (Geometry systole systole_pos)
open PaperSkeleton.BolzaFN.C7Theta.AxisGeometry (axisLine axis_eq_vertical systole_eq_log)
open SpectralTrace.BolzaTriangleGeometryBase (edgeHeight_sq)
open SpectralTrace.NativeDeckLiftSphereHolomorphic (branchPoints branch_mem_branchPoints_iff)
open SpectralTrace.NativeOctahedralRowsCoordinates (sphereCoords sphereCoords_branch)
open OctagonMarkedDeveloping (comparisonIsometry projection_comparisonIsometry)
open OctagonAxisDerivative (axis)
open OctagonTriangleInteriors (reflectedRegion mem_reflectedRegion_iff)

local notation "IC" => 𝓘(ℂ)
local notation "b" => systole / 2
local notation "branch" => BranchProjection.branch
local notation "coord" => SphereGeneratorAction.coordinates

variable (G : Geometry) {N : Normalization} (F : BiholomorphicComparison (octagonQuotient N))

private def q (z : ℂ) : OnePoint ℂ :=
  branch (F.homeomorph (pOct (UpperHalfPlane.ofComplex z)))

private def readout (z : ℂ) : ℂ := finiteChart (q F z)

private theorem axis_coe (t : ℝ) : ((axisLine t : ℍ) : ℂ) = axis t := by
  rw [axis_eq_vertical]
  rfl

private theorem axis_im (t : ℝ) : (axis t).im = Real.exp t := by
  simp only [axis, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero]

private theorem nonfixed_of_real_branch {p : Space} {x : ℝ} (hx : x ∈ Ioo 0 1)
    (h : branch p = ((x : ℂ) : OnePoint ℂ)) : GlobalReciprocal.hyperelliptic p ≠ p := by
  intro hf
  have hm := (branch_mem_branchPoints_iff p).mpr hf
  rw [h] at hm
  change ((x : ℂ) : OnePoint ℂ) = OnePoint.infty ∨
    ∃ w : ℂ, ((x : ℂ) : OnePoint ℂ) = (w : OnePoint ℂ) ∧ (w = 0 ∨ w ^ 4 = 1) at hm
  rcases hm with hi | ⟨w, hw, hW⟩
  · exact OnePoint.infty_ne_coe _ hi.symm
  · have he := OnePoint.coe_injective hw
    subst w
    rcases hW with hz | hz
    · exact hx.1.ne' (Complex.ofReal_eq_zero.mp hz)
    · have hx4 : x ^ 4 = 1 := by exact_mod_cast hz
      have hlt := pow_lt_pow_left₀ hx.2 hx.1.le (by norm_num : (4 : ℕ) ≠ 0)
      rw [hx4, one_pow] at hlt
      exact (lt_irrefl (1 : ℝ)) hlt

private theorem ordinary_readout {z : ℂ} (hz : 0 < z.im) {x : ℝ} (hx : x ∈ Ioo 0 1)
    (he : q F z = ((x : ℂ) : OnePoint ℂ)) :
    DifferentiableAt ℂ (readout F) z := by
  let p := F.homeomorph (pOct (UpperHalfPlane.ofComplex z))
  have hp : GlobalReciprocal.hyperelliptic p ≠ p := nonfixed_of_real_branch hx he
  have hb := SpectralTrace.NativeDeckLiftBranchGerms.branch_analyticAt_nonfixed p hp
  have hu : ContMDiffAt IC IC ω UpperHalfPlane.ofComplex z :=
    UpperHalfPlane.contMDiffAt_ofComplex hz
  have hF : ContMDiffAt IC IC ω (fun w => F.homeomorph (pOct (UpperHalfPlane.ofComplex w))) z :=
    (F.holomorphic _).comp _ ((R2EOctagonBelyiSide.OctagonComplex.pOct_analytic _).comp _ hu)
  have hq : ContMDiffAt IC IC ω (q F) z := hb.comp z hF
  have hm : q F z ∈ finiteChart.source := by
    rw [he]
    exact R2EOctagonBelyiSide.NormalizedChart.finiteChart_mem _
  have hc := contMDiffAt_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas
    (I := IC) (n := ω) R2EOctagonBelyiSide.NormalizedChart.finiteChart_atlas) hm
  have h : ContMDiffAt IC IC ω (readout F) z := hc.comp z hq
  exact (contMDiffAt_iff_contDiffAt.mp h).differentiableAt (by simp)

private theorem exists_inward_readout (geometry : Geometry) {N' : Normalization}
    (comparison : BiholomorphicComparison (octagonQuotient N'))
    (hm : branch (comparison.homeomorph (pOct midpoint)) = ((1 : ℂ) : OnePoint ℂ)) :
    ∃ t ∈ Ioo 0 (b / 4), ∃ x ∈ Ioo (0 : ℝ) (1 / 4),
      q comparison (axis t) = ((x : ℂ) : OnePoint ℂ) ∧
        ∃ D : ℂ, HasDerivAt (readout comparison) D (axis t) ∧ D.im < 0 := by
  obtain ⟨r, hrc, hrm, hr0, hr1, hr⟩ :=
    OctagonMarkedAxisReadout.exists_axis_readout geometry comparison hm
  have hb : 0 < b := div_pos systole_pos (by norm_num)
  have hb₀ : (0 : ℝ) ∈ Icc 0 b := left_mem_Icc.mpr hb.le
  have hb₁ : b ∈ Icc 0 b := right_mem_Icc.mpr hb.le
  have haxis (t : ℝ) (ht : t ∈ Icc 0 b) :
      q comparison (axis t) = ((r t : ℂ) : OnePoint ℂ) := by
    have he := hr t ht
    rw [projection_comparisonIsometry] at he
    simpa only [q, ← axis_coe t, UpperHalfPlane.ofComplex_apply] using he
  obtain ⟨δ, hδ, hsmall⟩ := Metric.continuousWithinAt_iff.mp (hrc 0 hb₀) (1 / 4) (by norm_num)
  let τ := min (b / 4) (δ / 2)
  have hτ : 0 < τ := lt_min (by positivity) (by positivity)
  have hτb : τ ≤ b / 4 := min_le_left _ _
  have hτδ : τ < δ := (min_le_right _ _).trans_lt (by linarith)
  have hsub : Icc 0 τ ⊆ Icc 0 b :=
    Icc_subset_Icc le_rfl (hτb.trans (by linarith))
  have hint (t : ℝ) (ht : t ∈ Ioo 0 τ) : r t ∈ Ioo 0 1 := by
    have ht' := hsub (Ioo_subset_Icc_self ht)
    constructor
    · simpa only [hr0] using hrm hb₀ ht' ht.1
    · simpa only [hr1] using hrm ht' hb₁ (show t < b by linarith [ht.2, hτb])
  have hd (t : ℝ) (ht : t ∈ Ioo 0 τ) : DifferentiableAt ℂ (readout comparison) (axis t) := by
    apply ordinary_readout comparison
    · rw [axis_im]
      exact Real.exp_pos t
    · exact hint t ht
    · exact haxis t (hsub (Ioo_subset_Icc_self ht))
  have hread (t : ℝ) (ht : t ∈ Icc 0 τ) :
      readout comparison (axis t) = (r t : ℂ) := by
    rw [readout, haxis t (hsub ht), finiteChart_coe]
  obtain ⟨t, ht, D, hD, hneg⟩ :=
    OctagonAxisDerivative.exists_inward_derivative hτ (hrc.mono hsub) (hrm.mono hsub) hd hread
  have hrpos := (hint t ht).1
  have ht' := hsub (Ioo_subset_Icc_self ht)
  have hrsmall : r t < 1 / 4 := by
    have h := hsmall ht' (by
      rw [Real.dist_eq, sub_zero, abs_of_pos ht.1]
      exact ht.2.trans hτδ)
    simpa only [Real.dist_eq, hr0, sub_zero, abs_of_pos hrpos] using h
  exact ⟨t, ⟨ht.1, ht.2.trans_le hτb⟩, r t, ⟨hrpos, hrsmall⟩, haxis t ht', D, hD, hneg⟩

private def leftPath (t s : ℝ) : ℂ := axis t - (s : ℂ)

private theorem leftPath_zero (t : ℝ) : leftPath t 0 = axis t := by
  simp only [leftPath, Complex.ofReal_zero, sub_zero]

private theorem leftPath_im (t s : ℝ) : (leftPath t s).im = Real.exp t := by
  simp only [leftPath, Complex.sub_im, Complex.ofReal_im, sub_zero, axis_im]

private theorem leftPath_re (t s : ℝ) : (leftPath t s).re = -s := by
  simp only [leftPath, axis, Complex.sub_re, Complex.ofReal_re, Complex.mul_re,
    Complex.I_re, Complex.I_im, Complex.ofReal_im, mul_zero, zero_mul, sub_zero,
    zero_sub]

private theorem leftPath_continuous (t : ℝ) : Continuous (leftPath t) :=
  continuous_const.sub Complex.continuous_ofReal

private def leftPoint (t s : ℝ) : ℍ := UpperHalfPlane.ofComplex (leftPath t s)

private theorem leftPoint_coe (t s : ℝ) : (leftPoint t s : ℂ) = leftPath t s := by
  have him : 0 < (leftPath t s).im := by
    rw [leftPath_im]
    exact Real.exp_pos t
  change ((UpperHalfPlane.ofComplex (leftPath t s) : ℍ) : ℂ) = _
  rw [UpperHalfPlane.ofComplex_apply_of_im_pos him] <;> rfl

private theorem eventually_finite_left {t x : ℝ}
    (hx : q F (axis t) = ((x : ℂ) : OnePoint ℂ)) :
    ∀ᶠ s in 𝓝 (0 : ℝ), q F (leftPath t s) ∈ finiteChart.source := by
  have him : 0 < (leftPath t 0).im := by
    rw [leftPath_im]
    exact Real.exp_pos t
  have hqcont : ContinuousAt (fun s => q F (leftPath t s)) (0 : ℝ) := by
    apply BranchProjection.branch_continuous.continuousAt.comp
    apply F.homeomorph.continuous.continuousAt.comp
    apply (ThinPartEmbeddedCollar.ambientProjection_continuous
      R2EOctagonBelyiSide.Action.octagonGroup).continuousAt.comp
    exact (UpperHalfPlane.contMDiffAt_ofComplex (n := ω) him).continuousAt.comp
      (leftPath_continuous t).continuousAt
  have hfin0 : q F (leftPath t 0) ∈ finiteChart.source := by
    rw [leftPath_zero, hx]
    exact R2EOctagonBelyiSide.NormalizedChart.finiteChart_mem _
  exact hqcont.preimage_mem_nhds (finiteChart.open_source.mem_nhds hfin0)

private theorem eventually_signed_readout {t x : ℝ} {D : ℂ}
    (hx : q F (axis t) = ((x : ℂ) : OnePoint ℂ)) (hsmall : x ∈ Ioo (0 : ℝ) (1 / 4))
    (hD : HasDerivAt (readout F) D (axis t)) (hneg : D.im < 0) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ), let w := readout F (leftPath t s)
      0 < w.im ∧ w.im < w.re ∧ Complex.normSq w + 2 * w.re < 1 := by
  let g (s : ℝ) := readout F (leftPath t s)
  have hw : readout F (axis t) = (x : ℂ) := by rw [readout, hx, finiteChart_coe]
  have hg0 : g 0 = (x : ℂ) := by
    change readout F (leftPath t 0) = (x : ℂ)
    rw [leftPath_zero, hw]
  have hg : ContinuousAt g 0 :=
    hD.continuousAt.comp_of_eq (leftPath_continuous t).continuousAt (leftPath_zero t)
  have hy : ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < (g s).im :=
    OctagonAxisDerivative.eventually_im_pos_left hD hneg
      (by rw [hw, Complex.ofReal_im])
  have hre : ContinuousAt (fun s => (g s).re) 0 := Complex.continuous_re.continuousAt.comp hg
  have him : ContinuousAt (fun s => (g s).im) 0 := Complex.continuous_im.continuousAt.comp hg
  have hxy : ∀ᶠ s in 𝓝 (0 : ℝ), (g s).im < (g s).re := by
    apply him.eventually_lt hre
    simpa only [hg0, Complex.ofReal_re, Complex.ofReal_im] using hsmall.1
  have hZ : ContinuousAt (fun s => Complex.normSq (g s) + 2 * (g s).re) 0 :=
    (Complex.continuous_normSq.continuousAt.comp hg).add (continuousAt_const.mul hre)
  have hzx : ∀ᶠ s in 𝓝 (0 : ℝ), Complex.normSq (g s) + 2 * (g s).re < 1 := by
    apply hZ.eventually_lt continuousAt_const
    change Complex.normSq (g 0) + 2 * (g 0).re < 1
    rw [hg0, Complex.ofReal_re, Complex.normSq_ofReal]
    have hsq : x * x < (1 / 4 : ℝ) * (1 / 4 : ℝ) :=
      (mul_lt_mul_of_pos_left hsmall.2 hsmall.1).trans
        (mul_lt_mul_of_pos_right hsmall.2 (by norm_num))
    nlinarith only [hsmall.2, hsq]
  filter_upwards [hy, hxy.filter_mono nhdsWithin_le_nhds, hzx.filter_mono nhdsWithin_le_nhds]
    with s hpos hlt hcap
  exact ⟨hpos, hlt, hcap⟩

private theorem axis_normSq (t : ℝ) : Complex.normSq (axis t) = Real.exp (2 * t) := by
  have hI : Complex.normSq Complex.I = 1 := by norm_num [Complex.normSq_apply]
  rw [axis, Complex.normSq_mul, Complex.normSq_ofReal, hI, mul_one, ← Real.exp_add, ← two_mul]

private theorem eventually_reflected_left {t : ℝ} (ht : t ∈ Ioo 0 (b / 4)) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ), leftPoint t s ∈ reflectedRegion := by
  have hn0 : 1 < Complex.normSq (axis t) := by
    rw [axis_normSq, ← Real.exp_zero]
    exact Real.exp_lt_exp.mpr (mul_pos two_pos ht.1)
  have hnu : Complex.normSq (axis t) < u := by
    have hb : 0 < b := div_pos systole_pos (by norm_num)
    have hb' : b = Real.log u := by rw [systole_eq_log]; ring
    have ht' : 2 * t < Real.log u := by linarith only [ht.2, hb, hb']
    rw [axis_normSq]
    calc
      Real.exp (2 * t) < Real.exp (Real.log u) := Real.exp_lt_exp.mpr ht'
      _ = u := Real.exp_log (lt_trans zero_lt_one R2EOctagonBelyiSide.Points.one_lt_u)
  have hn : ContinuousAt (fun s => Complex.normSq (leftPath t s)) (0 : ℝ) :=
    Complex.continuous_normSq.continuousAt.comp (leftPath_continuous t).continuousAt
  have hwall : ∀ᶠ s in 𝓝 (0 : ℝ), 2 * a * s < Complex.normSq (leftPath t s) - 1 := by
    have hlin : ContinuousAt (fun s : ℝ => 2 * a * s) 0 :=
      continuousAt_const.mul continuousAt_id
    apply hlin.eventually_lt (hn.sub continuousAt_const)
    change 2 * a * 0 < Complex.normSq (leftPath t 0) - 1
    rw [mul_zero, leftPath_zero]
    exact sub_pos.mpr hn0
  have hcap : ∀ᶠ s in 𝓝 (0 : ℝ), Complex.normSq (leftPath t s) < u :=
    hn.eventually_lt continuousAt_const (by simpa only [leftPath_zero] using hnu)
  filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ)),
    hwall.filter_mono nhdsWithin_le_nhds, hcap.filter_mono nhdsWithin_le_nhds]
    with s hs hsWall hsCap
  have hnorm : Complex.normSq (mirror (leftPoint t s) : ℂ) = Complex.normSq (leftPath t s) := by
    calc
      Complex.normSq (mirror (leftPoint t s) : ℂ) = Complex.normSq (leftPoint t s : ℂ) :=
        mirror_modulusSq (leftPoint t s)
      _ = Complex.normSq (leftPath t s) := congrArg Complex.normSq (leftPoint_coe t s)
  have hre : (mirror (leftPoint t s)).re = s := by
    rw [mirror_re, ← UpperHalfPlane.coe_re, leftPoint_coe, leftPath_re, neg_neg]
  apply (mem_reflectedRegion_iff _).mpr
  change 0 < (mirror (leftPoint t s)).re ∧
    2 * a * (mirror (leftPoint t s)).re < Complex.normSq (mirror (leftPoint t s) : ℂ) - 1 ∧
    Complex.normSq (mirror (leftPoint t s) : ℂ) < _
  rw [hre, hnorm, edgeHeight_sq]
  exact ⟨hs, hsWall, hsCap⟩

private theorem coordinates_left {t s : ℝ} (hfin : q F (leftPath t s) ∈ finiteChart.source) :
    let x := readout F (leftPath t s)
    coord (G.projection (comparisonIsometry G F (leftPoint t s))) =
      ![BranchTrial.sphereZ x, BranchTrial.sphereX x, BranchTrial.sphereY x] := by
  let x := readout F (leftPath t s)
  have hb' : branch (G.projection (comparisonIsometry G F (leftPoint t s))) = (x : OnePoint ℂ) := by
    rw [projection_comparisonIsometry]
    exact (finiteChart.left_inv hfin).symm
  change _ = ![BranchTrial.sphereZ x, BranchTrial.sphereX x, BranchTrial.sphereY x]
  rw [← sphereCoords_branch, hb']
  unfold sphereCoords
  rw [show (SphereMarking.lineHomeomorph (x : OnePoint ℂ)).val =
    WithLp.toLp 2 ![BranchTrial.sphereX x, BranchTrial.sphereY x, BranchTrial.sphereZ x]
      from SphereMarking.line_formula x]
  rfl

/-- The strictly positive first-octant inequalities at one actual
reflected interior point, in the chosen covering geometry. -/
theorem exists_anchor
    (hm : branch (F.homeomorph (pOct midpoint)) = ((1 : ℂ) : OnePoint ℂ)) :
    ∃ z ∈ reflectedRegion, let v := coord (G.projection (comparisonIsometry G F z))
      0 < v 2 ∧ v 2 < v 1 ∧ v 1 < v 0 := by
  obtain ⟨t, ht, r, hr, hx, D, hD, hneg⟩ := exists_inward_readout G F hm
  have hreg := eventually_reflected_left ht
  have hphase := eventually_signed_readout F hx hr hD hneg
  have hfin := (eventually_finite_left F hx).filter_mono
    (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 (0 : ℝ))
  obtain ⟨s, hsReg, hsFin, hy, hxy, hzx⟩ := (hreg.and (hfin.and hphase)).exists
  let x := readout F (leftPath t s)
  change 0 < x.im at hy
  change x.im < x.re at hxy
  change Complex.normSq x + 2 * x.re < 1 at hzx
  have hcoords : coord (G.projection (comparisonIsometry G F (leftPoint t s))) =
      ![BranchTrial.sphereZ x, BranchTrial.sphereX x, BranchTrial.sphereY x] :=
    coordinates_left G F hsFin
  refine ⟨leftPoint t s, hsReg, ?_⟩
  dsimp only
  rw [hcoords]
  change 0 < BranchTrial.sphereY x ∧ BranchTrial.sphereY x < BranchTrial.sphereX x ∧
    BranchTrial.sphereX x < BranchTrial.sphereZ x
  have hden : 0 < 1 + Complex.normSq x := add_pos_of_pos_of_nonneg one_pos (Complex.normSq_nonneg x)
  unfold BranchTrial.sphereY BranchTrial.sphereX BranchTrial.sphereZ
  simp only [div_pos_iff_of_pos_right hden, div_lt_div_iff_of_pos_right hden]
  exact ⟨by linarith only [hy], by linarith only [hxy], by linarith only [hzx]⟩

end Bolza.KYBall.OctagonReflectedAnchor
