/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.JoinEnergyWeightParity
import Bolza.KYBall.EnergyDirection
import Bolza.KYBall.AreaResponseMemberData
import Bolza.KYBall.MassFields

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace Bolza.KYBall.JoinMassWeights

open GluedCurve MeasureTheory WPNativeBolzaEvaluation
open AreaResponseVariancePointwise
open scoped BigOperators

variable {G : Geometry} {A : ThinPartAmbientL2.Cover G.group G.disjoint}

local notation "μ" => BolzaSpectralInput.nativeVolume G

theorem harmonic_mass (G : Geometry) (x y : Budgets.Triple) {t : ℝ}
    (hrad : TraceQuadSlot.sq x + TraceQuadSlot.sq y = t ^ 2) :
    MassFields.HarmonicMass G x y t := by
  unfold MassFields.HarmonicMass
  rw [AreaResponseMemberData.w_integral, NativeFamilyDirection.split_sum]
  exact hrad

private theorem pure_half_sum (G : Geometry) (x y : Budgets.Triple) (p : Space) :
    (Surface.w G x y p + Surface.w G (-x) y p) / 2 = EnergySymmetry.wPlus G x y p := by
  have hzero : combine (fun i => Inputs.mu G i p) 0 = 0 := by simp [combine]
  have hneg : combine (fun i => Inputs.mu G i p) (-x) =
      -combine (fun i => Inputs.mu G i p) x := by
    simp only [combine, Pi.neg_apply, Complex.ofReal_neg, neg_mul, Finset.sum_neg_distrib]
  simp only [Surface.w, EnergySymmetry.wPlus, EnergySymmetry.ν, AreaResponseDirections.native_expansion,
    hzero, hneg, mul_zero, add_zero, zero_add, norm_mul, Complex.norm_I, one_mul,
    ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
    Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.neg_re,
    Complex.neg_im, Complex.I_re, Complex.I_im]
  ring

/-- Match the literal antipodal half sum to the
even weight in the K5 estimate before using the same quadratic cap. -/
theorem even_density_cap (P : Inputs.Frame G A) (inp : Inputs.Bounds P)
    (x y : Budgets.Triple) {t : ℝ}
    (hrad : TraceQuadSlot.sq x + TraceQuadSlot.sq y = t ^ 2) :
    MassFields.EvenDensityCap G x y t := by
  obtain ⟨_, ch, _, _, _, hMap, _, _, hu, hv⟩ := AntipodalChange.antipodal_change G A
  have hSwap := NativeMixedCancellation.nativeMu_norm_swap G ch hu hv x y
  filter_upwards [hSwap, (EnergyDirection.direction P inp x y t hrad).cap_bound] with p hw hb
  have hMap' : ch.map p = Antipodal.antipodal p :=
    hMap p
  change Surface.w G x y (ch.map p) = Surface.w G (-x) y p at hw
  change MassFields.wPlus G x y p ≤ EnergySymmetry.cap G t p
  rw [MassFields.wPlus, ← hMap', hw, pure_half_sum]
  exact hb

end Bolza.KYBall.JoinMassWeights
