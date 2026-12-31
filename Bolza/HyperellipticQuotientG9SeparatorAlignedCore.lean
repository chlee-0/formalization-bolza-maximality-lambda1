/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PeakMarkedChart.OverlapBands
import all Bolza.HyperellipticQuotientG9SeparatorGeneratorMarks
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.HyperellipticQuotientG9SeparatorAlignedCore

open Set Topology Bolza.PaperSkeleton.Model Bolza.PaperSkeleton.Geodesics
open Bolza.HyperellipticQuotientG9SeparatorCenteredCylinder
open Bolza.HyperellipticQuotientG9SeparatorCollarBands
open Bolza.HyperellipticQuotientG9SeparatorGeneratorMarks
open Bolza.PeakMarkedChart.OverlapBands
open scoped UpperHalfPlane

/-- The band can be aligned to the patch with the middle fibre on
the actual geodesic core. -/
theorem exists_aligned_core {X : Surface} {c : SimpleGeodesic X} {z : ℍ}
    (C : CenteredCylinder c z) {r : ℝ} (hr : 0 < r) (hrw : r < C.width)
    (q : C(unitInterval × unitInterval, X.carrier)) (hi : ∀ w, q w ∈ band C r)
    (hc : ∀ w p, C.map p = q w → (C.width / 2) * p.1.val = (radial r hr w.1).val) :
    ∃ D : AlignedBand (band C r) q,
      ∀ θ : UnitAddCircle,
        (D.chart (⟨1 / 2, by constructor <;> norm_num⟩, θ)).val ∈ range c.path := by
  obtain ⟨E, hE⟩ := exists_band_parametrization C hrw
  let B := ((radial r hr).prodCongr (Homeomorph.refl UnitAddCircle)).trans E
  have hB (w : unitInterval × unitInterval) : (B.symm ⟨q w, hi w⟩).1 = w.1 := by
    let p := B.symm ⟨q w, hi w⟩
    obtain ⟨v, hv, _, he⟩ := hE (radial r hr p.1, p.2)
    have he' : C.map v = q w := he.symm.trans
      (congrArg Subtype.val (B.apply_symm_apply ⟨q w, hi w⟩))
    exact (radial r hr).injective (Subtype.ext (hv.symm.trans (hc w v he')))
  refine ⟨⟨B, hi, hB⟩, fun θ => ?_⟩
  change (E (radial r hr mid, θ)).val ∈ range c.path
  obtain ⟨v, hv, _, he⟩ := hE (radial r hr mid, θ)
  have hprod : (C.width / 2) * v.1.val = 0 := hv.trans (mid_radial r hr)
  have hz : v.1.val = 0 := (mul_eq_zero.mp hprod).resolve_left (half_pos C.positive).ne'
  have hcen : v.1 = PaperSkeleton.BersDraft.CutTopologyCuffCylinder.center := Subtype.ext hz
  rw [he, ← C.core]
  exact ⟨v.2, congrArg C.map (Prod.ext hcen.symm rfl)⟩

end Bolza.HyperellipticQuotientG9SeparatorAlignedCore
