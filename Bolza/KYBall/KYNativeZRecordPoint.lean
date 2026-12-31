/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.KYNativeZPlanarAlignment
import Bolza.NativeConeWPRecordMetric

/-! Locate the forward square point in the existing graph chart for the
first-sheet Gram density. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.KYBall.KYNativeZRecordPoint

open Set
open ThinPartGnomonicChamber (rectangle polar chamberPoint chamberPoint_eq)
open KYNativeZChart (branch)
open ThinPartRealModel (coordinates)
open TrialCertificate.SquareChart (point point_eq)

def recordPoint (q t : ℝ) : ThinPartFermi.Plane := (q ^ 2, Real.arctan t)

theorem recordPoint_mem {q t : ℝ} (hq : q ∈ Ioo (0 : ℝ) 1) (ht : t ∈ Ioo (0 : ℝ) 1) :
    recordPoint q t ∈ rectangle := by
  have hq₁ : q ^ 2 < 1 := by simpa only [one_pow] using
    (sq_lt_sq₀ hq.1.le zero_le_one).mpr hq.2
  have ht₁ : Real.arctan t < Real.pi / 4 := by
    rw [← Real.arctan_one, Real.arctan_lt_arctan_iff]
    exact ht.2
  exact ⟨⟨sq_pos_of_pos hq.1, hq₁⟩, ⟨Real.arctan_pos.mpr ht.1, ht₁⟩⟩

theorem recordPoint_readout {q t : ℝ} (hq : q ∈ Ioo (0 : ℝ) 1)
    (ht : t ∈ Ioo (0 : ℝ) 1) : chamberPoint (recordPoint q t) = branch q t := by
  apply coordinates.injective
  rw [chamberPoint_eq _ (recordPoint_mem hq ht), ← KYNativeZPlanarAlignment.point_eq_branch,
    point_eq]
  unfold polar recordPoint
  simp only [Real.tan_arctan]

theorem recordPoint_gram (G : WPNativeBolzaEvaluation.Geometry) {q t : ℝ}
    (hq : q ∈ Ioo (0 : ℝ) 1) (ht : t ∈ Ioo (0 : ℝ) 1) :
    NativeChamberRecordDensity.gramDensity G (coordinates (branch q t)) =
      NativeConeWPRecordPoint.metricCoefficient G (recordPoint q t) (recordPoint_mem hq ht) := by
  rw [← recordPoint_readout hq ht]
  exact (NativeConeWPRecordMetric.coefficient_eq_gram G _ (recordPoint_mem hq ht)).symm

end Bolza.KYBall.KYNativeZRecordPoint

#print axioms Bolza.KYBall.KYNativeZRecordPoint.recordPoint_mem
#print axioms Bolza.KYBall.KYNativeZRecordPoint.recordPoint_readout
#print axioms Bolza.KYBall.KYNativeZRecordPoint.recordPoint_gram
