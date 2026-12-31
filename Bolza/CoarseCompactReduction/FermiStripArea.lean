/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThinPartFermiVolume
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Ring

public section
noncomputable section
set_option autoImplicit false

namespace Bolza.CoarseCompactReduction.FermiStripArea

open MeasureTheory Set Real ThinPartFermi
open scoped ENNReal

/-- The open radial strip across both banks, with one angular period. -/
@[expose] def strip (r : ℝ) : Set Plane := Ioo (-r) r ×ˢ Ioc 0 1

theorem strip_measurable (r : ℝ) : MeasurableSet (strip r) :=
  measurableSet_Ioo.prod measurableSet_Ioc

/-- The exact Fermi area of the two half collars together. -/
theorem strip_area {s r : ℝ} (hs : 0 ≤ s) (hr : 0 ≤ r) :
    ThinPartFermiVolume.area s (strip r) = ENNReal.ofReal (2 * s * sinh r) := by
  have ha : -r ≤ r := (neg_nonpos.mpr hr).trans hr
  have hcont : Continuous (fun t : ℝ => s * cosh t) := continuous_const.mul continuous_cosh
  have hpos : ∀ t : ℝ, 0 ≤ s * cosh t := fun t => mul_nonneg hs (cosh_pos t).le
  have hint : IntegrableOn (fun t : ℝ => s * cosh t) (Ioo (-r) r) :=
    hcont.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  rw [strip, ThinPartFermiVolume.area_product, Measure.prod_prod, Real.volume_Ioc,
    sub_zero, ENNReal.ofReal_one, mul_one, ThinPartFermiVolume.radialArea,
    withDensity_apply _ measurableSet_Ioo, ← ofReal_integral_eq_lintegral_ofReal
      hint (ae_of_all _ hpos),
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ha]
  have hi : (∫ t in -r..r, s * cosh t) = s * sinh r - s * sinh (-r) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => (hasDerivAt_sinh t).const_mul s)
      (hcont.intervalIntegrable (-r) r)
  rw [hi, sinh_neg]
  congr 1
  ring

end Bolza.CoarseCompactReduction.FermiStripArea
