/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.NativeChamberCurveRamification
public import Bolza.NativeChamberSchwarzConstants
import Bolza.BranchTrial
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Local disk maps at the actual ramification points of the Bolza curve. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.NativeChamberRamifiedDiskLift

open Complex Filter Set Topology
open scoped ContDiff
open GluedCurve CurveAtlas BranchProjection
open NativeChamberSchwarzGerms (Chart)
open ThinPartOctahedralRamification (vertex face edge)
open ThinPartVertexDensityFactor (A B power power_analytic)

/-- A local root of the literal chart argument, with nonzero derivative
in the source coordinate. -/
structure Lift (q : Chart) (f : ℂ → ℂ) (z : ℂ) where
  root : ℂ → ℂ
  analytic : AnalyticAt ℂ root z
  center : root z = 0
  slope : ℂ
  hasDerivAt : HasDerivAt root slope z
  slope_ne : slope ≠ 0
  factor : ∀ᶠ w in 𝓝 z, root w ^ q.order = f w

/-- A holomorphic unit admits a local root after normalizing its value at
the center to one. The initial root of the central value can be arbitrary. -/
theorem unit_root (m : ℕ) (hm : m ≠ 0) {g : ℂ → ℂ} {z : ℂ}
    (hg : AnalyticAt ℂ g z) (hg0 : g z ≠ 0) :
    ∃ r : ℂ → ℂ, AnalyticAt ℂ r z ∧ r z ≠ 0 ∧ ∀ᶠ w in 𝓝 z, r w ^ m = g w := by
  let n : ℂ → ℂ := fun w => g w / g z
  let a : ℂ := (g z) ^ ((m : ℂ)⁻¹)
  let r : ℂ → ℂ := fun w => a * power (n w) ((m : ℂ)⁻¹)
  have hpow : a ^ m = g z := cpow_nat_inv_pow _ hm
  have ha : a ≠ 0 := by
    intro he
    apply hg0
    rw [← hpow, he, zero_pow hm]
  have hn : AnalyticAt ℂ n z := hg.div_const
  have h1 : n z = 1 := div_self hg0
  have hslit : n z ∈ slitPlane := by rw [h1]; simp
  have hr : AnalyticAt ℂ r z := analyticAt_const.mul ((power_analytic _ _ hslit).comp (f := n) (x := z) hn)
  refine ⟨r, hr, ?_, ?_⟩
  · simpa [r, h1, power] using ha
  filter_upwards [hn.continuousAt.eventually (isOpen_slitPlane.mem_nhds hslit)] with w hw
  have hroot : power (n w) ((m : ℂ)⁻¹) ^ m = n w := by
    change exp (log (n w) * (m : ℂ)⁻¹) ^ m = n w
    rw [← cpow_def_of_ne_zero (slitPlane_ne_zero hw) ((m : ℂ)⁻¹)]
    exact cpow_nat_inv_pow _ hm
  change (a * power (n w) ((m : ℂ)⁻¹)) ^ m = g w
  rw [mul_pow, hpow, hroot]
  dsimp only [n]
  field_simp [hg0] <;> ring

/-- A factorization at the exact cone order gives a genuine local root
coordinate of the literal chart argument. -/
theorem of_factor (q : Chart) (f g : ℂ → ℂ) (z : ℂ)
    (hg : AnalyticAt ℂ g z) (hg0 : g z ≠ 0)
    (hfactor : ∀ᶠ w in 𝓝 z, f w = (w - z) ^ q.order * g w) :
    Nonempty (Lift q f z) := by
  have hm : q.order ≠ 0 := by cases q <;> decide
  obtain ⟨r, hr, hr0, hp⟩ := unit_root q.order hm hg hg0
  let v : ℂ → ℂ := fun w => (w - z) * r w
  have hv : AnalyticAt ℂ v z := (analyticAt_id.sub analyticAt_const).mul hr
  have hD : HasDerivAt v (r z) z := by
    have hd := ((hasDerivAt_id z).sub_const z).mul hr.differentiableAt.hasDerivAt
    convert hd using 1 <;> first | rfl | simp [id_eq]
  refine ⟨⟨v, hv, by simp [v], r z, hD, hr0, ?_⟩⟩
  filter_upwards [hp, hfactor] with w hw hf
  simp only [v, mul_pow, hw, hf]

namespace Lift

variable {q : Chart} {f : ℂ → ℂ} {z : ℂ} (L : Lift q f z)

/-- The normalized Schwarz disk map composed with the local root. -/
def disk : ℂ → ℂ := q.ramifiedDisk q.diskScale ∘ L.root

theorem disk_analytic : AnalyticAt ℂ L.disk z := by
  have ha : AnalyticAt ℂ (q.ramifiedDisk q.diskScale) (L.root z) := by
    rw [L.center]
    exact q.ramified_analytic q.diskScale
  exact ha.comp (f := L.root) (x := z) L.analytic

theorem disk_hasDerivAt : HasDerivAt L.disk ((q.diskScale : ℂ) * L.slope) z ∧
    (q.diskScale : ℂ) * L.slope ≠ 0 := by
  obtain ⟨hd, hn⟩ := q.normalized_ramified_derivative
  have hd' : HasDerivAt (q.ramifiedDisk q.diskScale) (q.diskScale : ℂ) (L.root z) := by
    rwa [L.center]
  exact ⟨hd'.comp z L.hasDerivAt, mul_ne_zero hn L.slope_ne⟩

theorem disk_near : ∀ᶠ w in 𝓝 z, ‖L.disk w‖ < 1 := by
  have ht : Tendsto L.root (𝓝 z) (𝓝 0) := by
    rw [← L.center]
    exact L.hasDerivAt.continuousAt
  exact ht.eventually (q.ramified_disk_near_zero q.diskScale)

/-- The pullback of the squared Poincaré coefficient in the local source chart. -/
def density (w : ℂ) : ℝ := 4 * normSq (deriv L.disk w) / (1 - normSq (L.disk w)) ^ 2

/-- The local disk coefficient is real analytic at the ramification point. -/
theorem density_smooth : ContDiffAt ℝ ω L.density z := by
  have hF := (L.disk_analytic.contDiffAt (n := ω)).restrict_scalars ℝ
  have hD := (L.disk_analytic.deriv.contDiffAt (n := ω)).restrict_scalars ℝ
  have hnormF := BranchTrial.smooth_normSq.contDiffAt.comp z hF
  have hnormD := BranchTrial.smooth_normSq.contDiffAt.comp z hD
  have hval : L.disk z = 0 := by simp [disk, L.center, Chart.ramifiedDisk]
  exact (contDiffAt_const.mul hnormD).div ((contDiffAt_const.sub hnormF).pow 2)
    (by rw [hval]; norm_num)

/-- The pullback has a positive density near the center of the actual
ramified coordinate. -/
theorem density_pos_near : ∀ᶠ w in 𝓝 z, 0 < L.density w := by
  have hD : deriv L.disk z ≠ 0 := L.disk_hasDerivAt.1.deriv.symm ▸ L.disk_hasDerivAt.2
  have hc := L.disk_analytic.deriv.continuousAt
  have hU : IsOpen ({(0 : ℂ)} : Set ℂ)ᶜ := isOpen_compl_singleton
  have hmem : deriv L.disk z ∈ ({(0 : ℂ)} : Set ℂ)ᶜ := by simpa using hD
  have hn : ∀ᶠ w in 𝓝 z, deriv L.disk w ≠ 0 := hc.eventually (hU.mem_nhds hmem)
  filter_upwards [hn, L.disk_near] with w hw hDisk
  have hden : 0 < 1 - normSq (L.disk w) := by
    rw [normSq_eq_norm_sq]
    nlinarith [norm_nonneg (L.disk w)]
  exact div_pos (mul_pos (by norm_num) (normSq_pos.mpr hw)) (pow_pos hden 2)

/-- The local expression keeps the actual chart argument as the Euler input. -/
theorem disk_argument : ∀ᶠ w in 𝓝 z,
    L.disk w = (q.diskScale : ℂ) * L.root w * (q.upperEuler (f w) / q.lowerEuler (f w)) := by
  filter_upwards [L.factor] with w hw
  simp only [disk, Function.comp_apply, Chart.ramifiedDisk, hw]

end Lift

/-- The disk germ uses the actual finite chart at zero. -/
theorem vertex_zero :
    ∃ L : Lift Chart.vertex (fun w => vertex (w ^ 2)) 0,
      ∀ᶠ w in 𝓝 (0 : ℂ),
        branch ((chart false .zero).symm w) = ((w ^ 2 : ℂ) : OnePoint ℂ) ∧
        L.root w ^ 8 = vertex (w ^ 2) := by
  obtain ⟨g, hg, hg0, h⟩ := NativeChamberCurveRamification.vertex_at_zero
  have hfactor : ∀ᶠ w in 𝓝 (0 : ℂ), vertex (w ^ 2) = (w - 0) ^ Chart.vertex.order * g w := by
    filter_upwards [h] with w hw
    simpa only [sub_zero, Chart.order] using hw.2
  obtain ⟨L⟩ := of_factor Chart.vertex _ g _ hg hg0 hfactor
  exact ⟨L, h.mp (L.factor.mono fun _ hl hw => ⟨hw.1, hl⟩)⟩

/-- The disk germ uses the actual finite chart at a fourth root of unity. -/
theorem vertex_finite_root {r : ℂ} (hr : r ^ 4 = 1) :
    ∃ L : Lift Chart.vertex (fun w => vertex (r + w ^ 2)) 0,
      ∀ᶠ w in 𝓝 (0 : ℂ),
        branch ((chart false (.root r hr)).symm w) = ((r + w ^ 2 : ℂ) : OnePoint ℂ) ∧
        L.root w ^ 8 = vertex (r + w ^ 2) := by
  obtain ⟨g, hg, hg0, h⟩ := NativeChamberCurveRamification.vertex_at_root hr
  have hfactor : ∀ᶠ w in 𝓝 (0 : ℂ), vertex (r + w ^ 2) = (w - 0) ^ Chart.vertex.order * g w := by
    filter_upwards [h] with w hw
    simpa only [sub_zero, Chart.order] using hw.2
  obtain ⟨L⟩ := of_factor Chart.vertex _ g _ hg hg0 hfactor
  exact ⟨L, h.mp (L.factor.mono fun _ hl hw => ⟨hw.1, hl⟩)⟩

/-- The reciprocal branch argument in the actual infinity chart. -/
theorem vertex_infinity :
    ∃ L : Lift Chart.vertex (fun w => vertex (w ^ 2)) 0,
      ∀ᶠ w in 𝓝 (0 : ℂ),
        inversion (branch ((chart true .zero).symm w)) = ((w ^ 2 : ℂ) : OnePoint ℂ) ∧
        L.root w ^ 8 = vertex (w ^ 2) := by
  obtain ⟨g, hg, hg0, h⟩ := NativeChamberCurveRamification.vertex_at_infinity
  have hfactor : ∀ᶠ w in 𝓝 (0 : ℂ), vertex (w ^ 2) = (w - 0) ^ Chart.vertex.order * g w := by
    filter_upwards [h] with w hw
    simpa only [sub_zero, Chart.order] using hw.2
  obtain ⟨L⟩ := of_factor Chart.vertex _ g _ hg hg0 hfactor
  exact ⟨L, h.mp (L.factor.mono fun _ hl hw => ⟨hw.1, hl⟩)⟩

/-- The graph coordinate at a face preimage gives the order-three lift. -/
theorem face_graph (a : Affine) (hy : a.val.2 ≠ 0) (hA : A a.val.1 = 0) :
    ∃ L : Lift Chart.face face a.val.1,
      ∀ᶠ w in 𝓝 a.val.1,
        branch ((chart false (.graph a hy)).symm w) = (w : OnePoint ℂ) ∧ L.root w ^ 3 = face w := by
  obtain ⟨g, hg, hg0, h⟩ := NativeChamberCurveRamification.face_at_graph a hy hA
  obtain ⟨L⟩ := of_factor Chart.face face g a.val.1 hg hg0 (h.mono fun _ hw => hw.2)
  exact ⟨L, h.mp (L.factor.mono fun _ hl hw => ⟨hw.1, hl⟩)⟩

/-- The graph coordinate at an edge preimage gives the order-two lift. -/
theorem edge_graph (a : Affine) (hy : a.val.2 ≠ 0) (hB : B a.val.1 = 0) :
    ∃ L : Lift Chart.edge edge a.val.1,
      ∀ᶠ w in 𝓝 a.val.1,
        branch ((chart false (.graph a hy)).symm w) = (w : OnePoint ℂ) ∧ L.root w ^ 2 = edge w := by
  obtain ⟨g, hg, hg0, h⟩ := NativeChamberCurveRamification.edge_at_graph a hy hB
  obtain ⟨L⟩ := of_factor Chart.edge edge g a.val.1 hg hg0 (h.mono fun _ hw => hw.2)
  exact ⟨L, h.mp (L.factor.mono fun _ hl hw => ⟨hw.1, hl⟩)⟩

end Bolza.NativeChamberRamifiedDiskLift

#print axioms Bolza.NativeChamberRamifiedDiskLift.of_factor
#print axioms Bolza.NativeChamberRamifiedDiskLift.Lift.disk_analytic
#print axioms Bolza.NativeChamberRamifiedDiskLift.Lift.disk_hasDerivAt
#print axioms Bolza.NativeChamberRamifiedDiskLift.Lift.disk_near
#print axioms Bolza.NativeChamberRamifiedDiskLift.Lift.disk_argument
#print axioms Bolza.NativeChamberRamifiedDiskLift.Lift.density_pos_near
#print axioms Bolza.NativeChamberRamifiedDiskLift.Lift.density_smooth
#print axioms Bolza.NativeChamberRamifiedDiskLift.vertex_zero
#print axioms Bolza.NativeChamberRamifiedDiskLift.vertex_finite_root
#print axioms Bolza.NativeChamberRamifiedDiskLift.vertex_infinity
#print axioms Bolza.NativeChamberRamifiedDiskLift.face_graph
#print axioms Bolza.NativeChamberRamifiedDiskLift.edge_graph
#print axioms Bolza.NativeChamberRamifiedDiskLift.unit_root
