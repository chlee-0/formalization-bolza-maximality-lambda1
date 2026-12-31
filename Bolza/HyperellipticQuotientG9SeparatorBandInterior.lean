/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.HyperellipticQuotientG9SeparatorCollarBands
public import Bolza.PeakMarkedChart.HandleQuotient

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.HyperellipticQuotientG9SeparatorBandInterior

open Set Topology Bolza.PaperSkeleton.Model Bolza.PaperSkeleton.Geodesics
open Bolza.PaperSkeleton.BersDraft.CutTopologyCuffCylinder
open HyperellipticQuotientG9SeparatorCenteredCylinder HyperellipticQuotientG9SeparatorCollarBands
open HyperellipticQuotientG9SeparatorMarkedOverlap HyperellipticQuotientG9SeparatorCrossingPair
open Bolza.PeakMarkedChart.HandleQuotient (region)
open scoped UpperHalfPlane

variable {X : Surface} {γ : SimpleGeodesic X} {z : ℍ}

def openBand (C : CenteredCylinder γ z) (r : ℝ) : Set X.carrier :=
  C.map '' {p | |(C.width / 2) * p.1.val| < r}

theorem openBand_open (C : CenteredCylinder γ z) (r : ℝ) : IsOpen (openBand C r) :=
  C.embedded.isOpenMap _ (isOpen_lt
    (continuous_const.mul (continuous_subtypeVal.comp continuous_fst)).abs continuous_const)

theorem openBand_subset (C : CenteredCylinder γ z) (r : ℝ) : openBand C r ⊆ band C r := by
  apply image_mono
  intro p hp
  exact (show |(C.width / 2) * p.1.val| < r from hp).le

theorem trace_subset_openBand (C : CenteredCylinder γ z) {r : ℝ} (hr : 0 < r) :
    range γ.path ⊆ openBand C r := by
  rw [← C.core]
  rintro _ ⟨t, rfl⟩
  refine ⟨(Bolza.PaperSkeleton.BersDraft.CutTopologyCuffCylinder.center, t), ?_, rfl⟩
  change |(C.width / 2) * 0| < r
  simpa only [mul_zero, abs_zero] using hr

theorem isCompact_band (C : CenteredCylinder γ z) {r : ℝ} (hr : r < C.width) :
    IsCompact (band C r) := by
  obtain ⟨E, _⟩ := exists_band_parametrization C hr
  letI positivePeriod : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  letI compactRadial : CompactSpace (Icc (-r) r) := isCompact_iff_compactSpace.mp isCompact_Icc
  have h : range (Subtype.val ∘ E) = band C r := by
    rw [range_comp, E.surjective.range_eq, image_univ, Subtype.range_coe]
  rw [← h]
  exact isCompact_range (continuous_subtypeVal.comp E.continuous)

/-- The strict band is dense in the actual closed band. -/
theorem closure_openBand (C : CenteredCylinder γ z) {r : ℝ}
    (hr : 0 < r) (hw : r < C.width) : closure (openBand C r) = band C r := by
  let l := C.width / 2
  let k := r / l
  have hl : 0 < l := half_pos C.positive
  have hk : 0 < k := div_pos hr hl
  let e : Radial → ℝ := Subtype.val
  let V := e ⁻¹' Ioo (-k) k
  let K := e ⁻¹' Icc (-k) k
  have hOpen : openBand C r = C.map '' (V ×ˢ (univ : Set UnitAddCircle)) := by
    apply congrArg (fun B : Set (Radial × UnitAddCircle) => C.map '' B)
    ext p
    change |l * p.1.val| < r ↔ p.1.val ∈ Ioo (-k) k ∧ True
    rw [and_true, abs_mul, abs_of_pos hl, mul_comm l, ← lt_div_iff₀ hl]
    exact abs_lt
  have hClosed : band C r = C.map '' (K ×ˢ (univ : Set UnitAddCircle)) := by
    apply congrArg (fun B : Set (Radial × UnitAddCircle) => C.map '' B)
    ext p
    change |l * p.1.val| ≤ r ↔ p.1.val ∈ Icc (-k) k ∧ True
    rw [and_true, abs_mul, abs_of_pos hl, mul_comm l, ← le_div_iff₀ hl]
    exact abs_le
  have he : IsOpenMap e := isOpen_Ioo.isOpenMap_subtypeVal
  have hcl : closure V = K := by
    change closure (e ⁻¹' Ioo (-k) k) = e ⁻¹' Icc (-k) k
    rw [← he.preimage_closure_eq_closure_preimage continuous_subtypeVal,
      closure_Ioo ((neg_lt_zero.mpr hk).trans hk).ne]
  apply Subset.antisymm
  · exact closure_minimal (openBand_subset C r) (isCompact_band C hw).isClosed
  · rw [hClosed, hOpen]
    have hp : closure (V ×ˢ (univ : Set UnitAddCircle)) = K ×ˢ univ := by
      rw [closure_prod_eq, hcl, closure_univ]
    rw [← hp]
    exact image_closure_subset_closure_image C.embedded.continuous

variable {Y : GenusTwo} {P : CrossingPair Y} {U : Set Y.val.carrier}

/-- The sewn region is compact, is the closure of its interior, and
contains the two geodesic traces in that interior. -/
theorem region_regular (M : MarkedOverlap P U) :
    IsCompact (region M) ∧ closure (interior (region M)) = region M ∧ P.trace ⊆ interior (region M) := by
  have hK : IsCompact (region M) :=
    (isCompact_band M.first M.narrow_r).union (isCompact_band M.second M.narrow_s)
  have ha : openBand M.first M.r ⊆ interior (region M) :=
    interior_maximal ((openBand_subset M.first M.r).trans subset_union_left)
      (openBand_open M.first M.r)
  have hb : openBand M.second M.s ⊆ interior (region M) :=
    interior_maximal ((openBand_subset M.second M.s).trans subset_union_right)
      (openBand_open M.second M.s)
  refine ⟨hK, Subset.antisymm (closure_minimal interior_subset hK.isClosed) ?_, ?_⟩
  · apply union_subset
    · rw [← closure_openBand M.first M.positive_r M.narrow_r]
      exact closure_mono ha
    · rw [← closure_openBand M.second M.positive_s M.narrow_s]
      exact closure_mono hb
  · exact union_subset ((trace_subset_openBand M.first M.positive_r).trans ha)
      ((trace_subset_openBand M.second M.positive_s).trans hb)

end Bolza.HyperellipticQuotientG9SeparatorBandInterior
