/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.IntegratedChart.TrialSquare.Base

/-! Recover the ruled kinetic polynomial from a scalar derivative in
the upper half-plane. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.IntegratedChart.TrialPhysical.ChartKinetic

open LengthMap (HalfLengths ccross cdot ccross_chart cdot_chart height2 height2_pos
  toC closedSq openSq op_sq ω_pos deriv_of_charts)
open SurfaceTheta.DoubleTrial.KleinDensity (differential)
open TrialRows (Plane Piece Jet)
open TrialSquare.Base (kinetic)
open scoped Topology

private theorem covector_cofactor (D : ℂ →L[ℝ] ℝ) (u v : ℂ) :
    ccross u v ^ 2 * (D 1 ^ 2 + D Complex.I ^ 2) =
      cdot v v * D u ^ 2 - 2 * cdot u v * D u * D v + cdot u u * D v ^ 2 := by
  have h (z : ℂ) : D z = z.re * D 1 + z.im * D Complex.I := by
    have hz : z.re • (1 : ℂ) + z.im • Complex.I = z := by
      apply Complex.ext <;> simp
    calc
      D z = D (z.re • (1 : ℂ) + z.im • Complex.I) := congrArg D hz.symm
      _ = _ := by simp only [map_add, map_smul, smul_eq_mul]
  rw [h u, h v]
  unfold ccross cdot
  ring

/-- Pull a scalar germ back from the square to the upper half-plane.
The derivative is characterized on both columns of the length chart. -/
theorem ambient_deriv (H : HalfLengths) (s : Piece) {x : Plane} (hx : x ∈ openSq)
    {W : ℂ → ℝ} {F : Plane → ℝ} {L : Plane →L[ℝ] ℝ}
    (hF : HasFDerivAt F L x) (hEq : ∀ᶠ y in 𝓝 x, W (H.Φ s y) = F y) :
    ∃ D : ℂ →L[ℝ] ℝ, HasFDerivAt W D (H.Φ s x) ∧ ∀ t, D (H.Φ' s x t) = L t := by
  have hq := op_sq hx
  have hd := H.Z_d s hq
  have hc : ccross (H.Φ' s x (1, 0)) (H.Φ' s x (0, 1)) =
      height2 (H.Z s x) * (HalfLengths.ω s x * H.J s x) := by
    rw [(H.Φ'_one s x).1, (H.Φ'_one s x).2, ccross_chart hd, HalfLengths.J]
    simp only [LengthMap.cross, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring
  have hp : 0 < ccross (H.Φ' s x (1, 0)) (H.Φ' s x (0, 1)) := by
    rw [hc]
    exact mul_pos (height2_pos hd) (mul_pos (ω_pos s hx) (H.J_pos s hq))
  have he : ∀ᶠ y in 𝓝 x, (Complex.ofRealCLM ∘ W) (H.Φ s y) =
      (Complex.ofRealCLM ∘ F) y :=
    hEq.mono fun _ hy => congrArg Complex.ofRealCLM hy
  obtain ⟨D, hD, hcolumns⟩ := deriv_of_charts (H.Φ_strict s hq)
    (Complex.ofRealCLM.hasFDerivAt.comp x hF) he hp
  refine ⟨Complex.reCLM.comp D, ?_, ?_⟩
  · have hre : Complex.reCLM ∘ Complex.ofRealCLM ∘ W = W := by
      funext z
      simp only [Function.comp_apply, Complex.ofRealCLM_apply, Complex.reCLM_apply,
        Complex.ofReal_re]
    rw [← hre]
    exact Complex.reCLM.hasFDerivAt.comp (H.Φ s x) hD
  · intro t
    rw [ContinuousLinearMap.comp_apply, hcolumns t]
    rfl

/-- The scalar cofactor expression is the hyperbolic squared covector
norm multiplied by the unweighted chart density. -/
theorem kinetic_covector (H : HalfLengths) (s : Piece) {x : Plane} (hx : x ∈ closedSq)
    (D : ℂ →L[ℝ] ℝ) (j : Jet)
    (hX : D (toC (differential (H.Z s x) (H.X s x))) = j.2.1)
    (hY : D (toC (differential (H.Z s x) (H.Y s x))) = j.2.2) :
    kinetic H.len s x j j = H.J s x *
      (height2 (H.Z s x) * (D 1 ^ 2 + D Complex.I ^ 2)) := by
  let p := H.Z s x
  let u := toC (differential p (H.X s x))
  let v := toC (differential p (H.Y s x))
  have hd := H.Z_d s hx
  have hj := (H.J_pos s hx).ne'
  have hheight := (height2_pos hd).ne'
  have hcross : ccross u v = height2 p * H.J s x :=
    ccross_chart hd _ _
  have he := covector_cofactor D u v
  change D u = _ at hX
  change D v = _ at hY
  rw [hcross, hX, hY] at he
  have hu : cdot u u = height2 p * H.G s x (H.X s x) (H.X s x) := cdot_chart hd _ _
  have hv : cdot v v = height2 p * H.G s x (H.Y s x) (H.Y s x) := cdot_chart hd _ _
  have huv : cdot u v = height2 p * H.G s x (H.X s x) (H.Y s x) := cdot_chart hd _ _
  rw [hu, hv, huv] at he
  obtain ⟨ha, hb, hc⟩ := H.prog_C s hx
  calc
    kinetic H.len s x j j =
        (H.G s x (H.Y s x) (H.Y s x) * j.2.1 ^ 2 -
          2 * H.G s x (H.X s x) (H.Y s x) * j.2.1 * j.2.2 +
          H.G s x (H.X s x) (H.X s x) * j.2.2 ^ 2) / H.J s x := by
      unfold kinetic
      rw [ha, hb, hc]
      ring
    _ = H.J s x * (height2 p * (D 1 ^ 2 + D Complex.I ^ 2)) := by
      apply (div_eq_iff hj).mpr
      apply mul_left_cancel₀ hheight
      linear_combination -he

end Bolza.PaperSkeleton.IntegratedChart.TrialPhysical.ChartKinetic

#print axioms Bolza.PaperSkeleton.IntegratedChart.TrialPhysical.ChartKinetic.ambient_deriv
#print axioms Bolza.PaperSkeleton.IntegratedChart.TrialPhysical.ChartKinetic.kinetic_covector
