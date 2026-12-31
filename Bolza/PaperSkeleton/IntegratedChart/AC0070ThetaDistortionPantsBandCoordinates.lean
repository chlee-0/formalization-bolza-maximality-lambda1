/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.IntegratedChart.AC0070ThetaDistortionPantsTwistArea
import Bolza.PaperSkeleton.SurfaceTheta.DoubleTrial.NextStep.TransferCuffRescale
import Bolza.ThetaFamily.DoubleDecomposition.SideArea
import Mathlib.Topology.Order.ProjIcc
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! Relate the normalized angular, physical radial Fermi coordinates
to the closed pants-band coordinates used by the sewn twist. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.IntegratedChart.AC0070ThetaDistortionPantsBandCoordinates

open MeasureTheory Set
open HyperbolicPolygons.Hexagon (RightAngledHexagon)
open HyperbolicPants.Gluing (Pants)
open HyperbolicPants.Area (pantsArea)
open ThetaFamily.CuffCircle (period period_pos cuffParam)
open ThetaFamily.DoubleDecomposition.PantsInterior (pantsCuffs)
open ThetaFamily.DoubleDecomposition.SideArea (pantsCuffs_null)
open PaperSkeleton.SurfaceTheta.DoubleTrial.NextStep.TransferCuffRescale (rescale rescale_coe)
open AC0070ThetaDistortionHalfFermi (openHalfStrip outwardShear)
open ThinPartCollarCylinder (Cylinder)
open scoped unitInterval

/-- Convert one angular period and physical outward radius to the
coordinates of a closed pants band. The clamping only extends the
definition beyond the band. -/
def bandCoordinates {ell : ℝ} (hell : 0 < ell) (w : ℝ)
    (q : Cylinder) : AddCircle ell × unitInterval :=
  (rescale (by norm_num : (0 : ℝ) < 1) hell q.2,
    projIcc 0 1 zero_le_one (q.1 / w))

theorem bandCoordinates_continuous {ell : ℝ} (hell : 0 < ell) (w : ℝ) :
    Continuous (bandCoordinates hell w) :=
  ((rescale (by norm_num : (0 : ℝ) < 1) hell).continuous.comp continuous_snd).prodMk
    (continuous_projIcc.comp (continuous_fst.div_const w))

private theorem width_mul_radius {ell w : ℝ} (hell : 0 < ell) (hw : 0 < w)
    {q : Cylinder} (hq : q ∈ openHalfStrip w) :
    w * ((bandCoordinates hell w q).2 : ℝ) = q.1 := by
  have hr : q.1 / w ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg hq.1.1.le hw.le, (div_le_iff₀ hw).mpr (by simpa only [one_mul] using hq.1.2.le)⟩
  change w * ((projIcc 0 1 zero_le_one (q.1 / w) : unitInterval) : ℝ) = _
  have hVal := congrArg Subtype.val (projIcc_val zero_le_one (⟨q.1 / w, hr⟩ : unitInterval))
  change ((projIcc 0 1 zero_le_one (q.1 / w) : unitInterval) : ℝ) = q.1 / w at hVal
  rw [hVal, mul_div_cancel₀ _ hw.ne']

/-- The Fermi half-shear is precisely the closed-band shear used in
the pants gluing, in normalized angle and physical radius. -/
theorem bandCoordinates_outwardShear {ell w : ℝ} (hell : 0 < ell) (hw : 0 < w)
    (a : ℝ) (q : Cylinder) (hq : q ∈ openHalfStrip w) :
    bandCoordinates hell w (outwardShear ell w a q) =
      TwistHalfBand.shear ell w a (bandCoordinates hell w q) := by
  have hr := width_mul_radius hell hw hq
  refine Prod.ext ?_ (show (bandCoordinates hell w (outwardShear ell w a q)).2 =
    (TwistHalfBand.shear ell w a (bandCoordinates hell w q)).2 from rfl)
  change rescale (by norm_num : (0 : ℝ) < 1) hell
        (q.2 + ((TwistHalfBand.halfShift w a q.1 / ell : ℝ) : UnitAddCircle)) =
    (bandCoordinates hell w q).1 +
      ((TwistHalfBand.halfShift w a (w * ((bandCoordinates hell w q).2 : ℝ)) : ℝ) : AddCircle ell)
  rw [hr]
  change rescale (by norm_num : (0 : ℝ) < 1) hell
        (q.2 + ((TwistHalfBand.halfShift w a q.1 / ell : ℝ) : UnitAddCircle)) =
    rescale (by norm_num : (0 : ℝ) < 1) hell q.2 +
      (TwistHalfBand.halfShift w a q.1 : AddCircle ell)
  obtain ⟨s, hs⟩ := QuotientAddGroup.mk_surjective q.2
  rw [← hs, ← AddCircle.coe_add, rescale_coe, rescale_coe, ← AddCircle.coe_add]
  congr 1
  field_simp [hell.ne'] <;> ring

/-- The image of the interior of a closed band in one pant. -/
def openPantsBand {H : RightAngledHexagon} {ell : ℝ}
    (E : AddCircle ell × unitInterval → Pants H) : Set (Pants H) :=
  E '' {q | 0 < (q.2 : ℝ) ∧ (q.2 : ℝ) < 1}

/-- The closed-band twist fixes the complement of the three open
pants bands almost everywhere. The outer boundaries are fixed
pointwise and the cuffs have zero pants area. -/
theorem ae_fixed_off_openPantsBands {H : RightAngledHexagon}
    (P : Pants H ≃ₜ Pants H) (E : ∀ i, AddCircle (period H i) × unitInterval → Pants H)
    {w : ℝ} (hPhase : ThinPartEdgePrimitive.phase w ≠ 0) (a : Fin 3 → ℝ)
    (hCuff : ∀ i s, E i (s, 0) = cuffParam H i s)
    (hOn : ∀ i q, P (E i q) = E i (TwistHalfBand.shear (period H i) w (a i) q))
    (hOff : ∀ x, (∀ i, x ∉ range (E i)) → P x = x)
    (hMeas : ∀ i, MeasurableSet (openPantsBand (E i))) :
    ∀ᵐ x ∂(pantsArea H).restrict (⋃ i, openPantsBand (E i))ᶜ, P x = x := by
  have hNoCuff : ∀ᵐ x ∂pantsArea H, x ∉ pantsCuffs H := by
    rw [ae_iff]
    have he : {x | ¬ x ∉ pantsCuffs H} = pantsCuffs H := Set.ext fun _ => not_not
    rw [he]
    exact pantsCuffs_null H
  filter_upwards [ae_restrict_of_ae hNoCuff,
    ae_restrict_mem (MeasurableSet.iUnion hMeas).compl] with x hx hxOff
  by_cases h : ∃ i, x ∈ range (E i)
  · obtain ⟨i, ⟨s, r⟩, rfl⟩ := h
    have hr₀ : r ≠ 0 := by
      intro hr
      subst r
      apply hx
      change E i (s, 0) ∈ pantsCuffs H
      rw [hCuff]
      exact mem_iUnion.mpr ⟨i, mem_range_self s⟩
    have hr₁ : r = 1 := by
      by_contra hn
      have hPos : 0 < (r : ℝ) := lt_of_le_of_ne r.property.1
        (fun he => hr₀ (Subtype.ext he.symm))
      have hLt : (r : ℝ) < 1 := lt_of_le_of_ne r.property.2
        (fun he => hn (Subtype.ext he))
      exact hxOff (mem_iUnion.mpr ⟨i, (s, r), ⟨hPos, hLt⟩, rfl⟩)
    subst r
    rw [hOn, TwistHalfBand.shear_boundary _ _ _ hPhase]
  · exact hOff x (fun i hi => h ⟨i, hi⟩)

end Bolza.PaperSkeleton.IntegratedChart.AC0070ThetaDistortionPantsBandCoordinates
