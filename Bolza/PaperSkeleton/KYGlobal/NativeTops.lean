/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.FamilyPorts.KYCoefficientAdmission
import Bolza.FamilyPorts.NativeMemberOrientation437
import Bolza.LocalMaxFamilyMarkingActualCore
import Bolza.LocalMaxTopComposeChart
import Bolza.PaperSkeleton.KYGlobal.LocalQualitative
import Bolza.PaperSkeleton.KYGlobal.MarkedLocal
import Bolza.PaperSkeleton.KYGlobal.ShortestMatchingReduction
import Bolza.PaperSkeleton.ThetaChart.ClassicalMarkedReadout
import Bolza.PaperSkeleton.ThetaChart.Native
import Bolza.PaperSkeleton.LocalChartProjection
import Bolza.PaperSkeleton.NativeHarmonicChart
import Bolza.SpectralTrace.FirstEnclosureJoin

/-! The native member and its cover marking for harmonic parameters
of norm at most 0.30. The global comparisons and the local image theorem
use the same representative. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.KYGlobal.ShortestMatching

open Model Reference HarmonicModel
open WPNativeBolzaEvaluation (normedGroup)

theorem theta_of_globalChart (B : BolzaWitness) (chart : HarmonicChart B)
    (globalChart : GlobalChart B chart) (ball : Ball30 B chart)
    (center : letI := normedGroup B.systoleInput B.geometry
      Isometric (chart.member 0).val (surface B)) :
    ∀ Y : GenusTwo, lambda1 Y.val ≤ lambda1 (surface B) ∧
      (lambda1 Y.val = lambda1 (surface B) ↔ Isometric Y.val (surface B)) := by
  letI := normedGroup B.systoleInput B.geometry
  have hlevel : level < lambda1 (surface B) := by
    rw [lambda_eq B]
    exact (show level < BolzaSpectralInput.lower by norm_num [level, BolzaSpectralInput.lower]).trans_le
      (SpectralTrace.FirstEnclosureJoin.first_enclosure B.geometry B.cover).1
  intro Y
  have rigidity (hy : lambda1 (surface B) ≤ lambda1 Y.val) : Isometric Y.val (surface B) := by
    obtain ⟨F, hi, hn⟩ := globalChart Y (hlevel.le.trans hy)
    by_cases hz : F = 0
    · rw [hz] at hi
      exact hi.trans center
    · have hp : 0 < wpNorm B F := norm_pos_iff.mpr hz
      have hlt := ball F hp hn.le
      rw [← _root_.Bolza.PaperSkeleton.IsometricSpectrum.isometricSpectrum _ _ hi] at hlt
      exact False.elim ((not_lt_of_ge hy) hlt)
  exact ⟨le_of_not_gt (fun h =>
    (ne_of_gt h) ((_root_.Bolza.PaperSkeleton.IsometricSpectrum.isometricSpectrum _ _ (rigidity h.le)))),
    ⟨fun h => rigidity h.ge, fun h => _root_.Bolza.PaperSkeleton.IsometricSpectrum.isometricSpectrum _ _ h⟩⟩

end Bolza.PaperSkeleton.KYGlobal.ShortestMatching

#print axioms Bolza.PaperSkeleton.KYGlobal.ShortestMatching.theta_of_globalChart

namespace Bolza.PaperSkeleton.KYGlobal.NativeTops

open Model Reference HarmonicModel Local LocalMaxTopComponents Theta
open WPNativeBolzaEvaluation (Geometry S_B normedGroup)
open KYGlobal.MarkedWitness (witness)
open KYGlobal.LocalQualitative (bolza_genus)
open KYBall.MarkedFrameTypes (markedGeometry)
open LocalMaxFamilyMarking (MarkedBeltramiLift)
open KYBall.Inputs (KYInputs)
open FamilyPorts.NativeMemberOrientation437 (member_orientation)
open ThetaChart.NativeMarkedReadout (CoverMarking coverMarking_of_realized moduliPoint_eq)
open scoped Topology UpperHalfPlane

local notation "Field" => WPNativeBeltramiComplex.fields witness.geometry.rho

/-- The realized family on the full KY ball, for each geometry: the premise `realization` of the tops at 0.30 and at 0.2483. -/
theorem family_realization (G : Geometry) (hS : S_B) : FamilyRealization G hS (3 / 10) :=
  FamilyPorts.KYCoefficientAdmission.ky_family_of_admitted_members G hS
    fun x y hs => ⟨NativeMemberActualCover.selected_cover G x y hS hs⟩

theorem wpNorm_pos {F : Field} (h : F ≠ 0) : 0 < wpNorm witness F := by
  letI := normedGroup witness.systoleInput witness.geometry
  exact norm_pos_iff.mpr h

/-- Each nonzero field in the closed ball of radius 0.30 has a realized member with a marked lift. -/
theorem exists_marked_member {F : Field} (h0 : 0 < wpNorm witness F) (hF : wpNorm witness F ≤ 3 / 10) :
    ∃ (M : RealizedMember witness.geometry witness.systoleInput F) (U : ℍ ≃ₜ ℍ), MarkedBeltramiLift witness.geometry M.cover U := by
  letI := normedGroup witness.systoleInput witness.geometry
  obtain ⟨x, y, hu, he⟩ := LocalMaxTop.production_coordinates witness.geometry witness.systoleInput
    (LocalMaxTopComposeChart.chart_identification witness.geometry) F h0
  have hs := (FamilyPorts.KYCoefficientAdmission.ky_bound ‖F‖ (le_of_lt h0) hF x y hu).trans_lt (by norm_num : (9 / 50 : ℝ) < 1)
  exact ⟨⟨‖F‖, x, y, h0, hu, he, hs, NativeMemberActualCover.selected_cover _ _ _ _ hs⟩, _,
    LocalMaxFamilyMarkingActual.marked_beltrami_lift witness.geometry _ _ witness.systoleInput hs⟩

abbrev bolzaPoint : GenusTwo := ⟨surface witness, bolza_genus⟩

def point {F : Field} (M : RealizedMember witness.geometry witness.systoleInput F) : GenusTwo :=
  let o := member_orientation witness M
  ⟨memberSurface witness M o, NativeHarmonicChart.member_has_genus witness bolza_genus M o⟩

/-- The native harmonic chart on the ball of radius 0.30. -/
def chart : HarmonicChart witness := by
  classical
  exact ⟨fun F => if h : 0 < wpNorm witness F ∧ wpNorm witness F ≤ 3 / 10 then
    point (exists_marked_member h.1 h.2).choose else bolzaPoint⟩

theorem member_zero : chart.member 0 = bolzaPoint := by
  classical
  have h : ¬ (0 < wpNorm witness (0 : Field) ∧ wpNorm witness (0 : Field) ≤ 3 / 10) := by
    rw [ThetaChart.Native.wpNorm_zero]
    simp
  simp only [chart, dite_eq_right h]

theorem member_eq {F : Field} (h0 : 0 < wpNorm witness F) (hF : wpNorm witness F ≤ 3 / 10) :
    ∃ (M : RealizedMember witness.geometry witness.systoleInput F) (U : ℍ ≃ₜ ℍ),
      MarkedBeltramiLift witness.geometry M.cover U ∧ chart.member F = point M := by
  classical
  obtain ⟨U, hU⟩ := (exists_marked_member h0 hF).choose_spec
  refine ⟨_, U, hU, ?_⟩
  simp only [chart, dite_eq_left (And.intro h0 hF)]

/-- **Agreement of the chart with each marked surface.** A surface with a cover marking at the coefficient of `F` is the moduli point of the chart at `F`. -/
theorem moduliPoint_of_marking {F : Field} (hF : wpNorm witness F ≤ 3 / 10) {Y : GenusTwo} {V : ℍ ≃ₜ ℍ} (hV : CoverMarking witness F Y V) :
    moduliPoint Y = moduliPoint (chart.member F) := by
  by_cases h : F = 0
  · subst h
    rw [member_zero]
    exact ThetaChart.ClassicalMarkedReadout.moduliPoint_eq_at_zero witness bolza_genus hV
  · obtain ⟨M, U, hU, he⟩ := member_eq (wpNorm_pos h) hF
    rw [he]
    let o := member_orientation witness M
    exact moduliPoint_eq witness hV (coverMarking_of_realized witness M o
      (NativeHarmonicChart.member_has_genus witness bolza_genus M o) U hU)

theorem member_of_marking {F : Field} (hF : wpNorm witness F ≤ 3 / 10) {Y : GenusTwo} {V : ℍ ≃ₜ ℍ} (hV : CoverMarking witness F Y V) :
    OrientedIsometric Y.val (chart.member F).val :=
  member_of_same_moduli_point (moduliPoint_of_marking hF hV)

/-- An open marked chart and open physical projection supply the
neighborhood image of the native chart at each positive radius. -/
theorem image_of_classical_markings {T : Type*} [TopologicalSpace T]
    [TopologicalSpace ModuliPoint] {r : ℝ} (hr : 0 < r) :
    letI := normedGroup witness.systoleInput witness.geometry
    ∀ (e : OpenPartialHomeomorph Field T) (q : T → ModuliPoint),
      IsOpenMap q → 0 ∈ e.source →
      (∀ F ∈ e.source, wpNorm witness F < 3 / 10 →
        ∃ (Y : GenusTwo) (V : ℍ ≃ₜ ℍ), moduliPoint Y = q (e F) ∧ CoverMarking witness F Y V) →
      (moduliPoint ∘ chart.member) '' {F | wpNorm witness F < r} ∈ 𝓝 (moduliPoint bolzaPoint) := by
  letI := normedGroup witness.systoleInput witness.geometry
  intro e q hOpen hZero hMark
  let ball : Set Field := {F | wpNorm witness F < 3 / 10}
  have hBallOpen : IsOpen ball := isOpen_lt continuous_norm continuous_const
  let e' := e.restrOpen ball hBallOpen
  have hSource : e'.source = e.source ∩ ball := e.restrOpen_source ball hBallOpen
  have hZero' : 0 ∈ e'.source := by
    rw [hSource]
    refine ⟨hZero, ?_⟩
    change wpNorm witness (0 : Field) < 3 / 10
    rw [ThetaChart.Native.wpNorm_zero]
    norm_num
  have hAgree : ∀ F ∈ e'.source, q (e' F) = moduliPoint (chart.member F) := by
    intro F hF
    have hFs : F ∈ e.source ∩ ball := hSource ▸ hF
    obtain ⟨Y, V, hY, hV⟩ := hMark F hFs.1 hFs.2
    simp only [e', OpenPartialHomeomorph.coe_restrOpen, ← hY]
    exact moduliPoint_of_marking (show wpNorm witness F < 3 / 10 from hFs.2).le hV
  have hCenter : q (e' 0) = moduliPoint bolzaPoint := by
    simpa only [member_zero] using hAgree 0 hZero'
  exact LocalChartProjection.chart_image_mem_nhds_of_open_projection
    witness chart bolzaPoint hr e' q hOpen hZero' hCenter hAgree

variable (inputs : KYInputs markedGeometry witness.cover)

include inputs

/-- The marked KY bounds give decrease on the closed ball of radius 0.30. -/
theorem ball30 : ShortestMatching.Ball30 witness chart := by
  intro F h0 hF
  obtain ⟨M, _, _, he⟩ := member_eq h0 hF
  rw [he, lambda_eq witness]
  exact (member_lambda_eq witness M _).trans_lt (MarkedLocal.member_lt inputs M hF)

theorem ball : BolzaBall witness chart := fun F h0 hF => ball30 inputs F h0 (hF.trans (by norm_num [radius]))

/-- **A marked surface at a nonzero field with norm at most 0.30 has a smaller first eigenvalue than the Bolza surface.** -/
theorem marked_lt {F : Field} (h : F ≠ 0) (hF : wpNorm witness F ≤ 3 / 10) {Y : GenusTwo} {V : ℍ ≃ₜ ℍ}
    (hV : CoverMarking witness F Y V) : lambda1 Y.val < lambda1 (surface witness) :=
  (_root_.Bolza.PaperSkeleton.IsometricSpectrum.isometricSpectrum _ _ (oriented_to_isometric (member_of_marking hF hV))).trans_lt
    (ball30 inputs F (wpNorm_pos h) hF)

/-- **Strict local maximality at Bolza.** The image of one ball supplies the neighborhood. -/
theorem strict_local [TopologicalSpace ModuliPoint] {r : ℝ} (hr : r ≤ 3 / 10)
    (image : (moduliPoint ∘ chart.member) '' {F | wpNorm witness F < r} ∈ 𝓝 (moduliPoint bolzaPoint)) : StrictLocal bolzaPoint := by
  refine MarkedLocal.strict_local inputs bolza_genus chart hr (fun F h0 hF => ?_) image
  obtain ⟨M, _, _, he⟩ := member_eq h0 (hF.le.trans hr)
  exact ⟨M, member_orientation witness M, member_of_same_moduli_point (X := chart.member F) (Y := point M) (congrArg moduliPoint he)⟩

/-- Strict local maximality from cover markings on one neighbourhood: each surface near Bolza has a marking at a field with norm below 0.30. -/
theorem strict_local_of_markings [TopologicalSpace ModuliPoint] {N : Set ModuliPoint} (hN : N ∈ 𝓝 (moduliPoint bolzaPoint))
    (markings : ∀ Y : GenusTwo, moduliPoint Y ∈ N → ∃ (F : Field) (V : ℍ ≃ₜ ℍ), wpNorm witness F < 3 / 10 ∧ CoverMarking witness F Y V) :
    StrictLocal bolzaPoint := by
  refine strict_local inputs le_rfl (Filter.mem_of_superset hN ?_)
  rintro ⟨s, Y, rfl⟩ hp
  obtain ⟨F, V, hF, hV⟩ := markings Y hp
  exact ⟨F, hF, (moduliPoint_of_marking hF.le hV).symm⟩

/-- **The shortest-matching top.** Not in this file: the compact reduction, the finite comparison and the chart reduction at the native chart. -/
theorem theta_of_matching {T : ThetaFamily} {tests : ShortestMatching.TestFunctions} (compact : ShortestMatching.CompactReduction T)
    (finite : ShortestMatching.FiniteComparison T tests) (chartReduction : ShortestMatching.ChartReduction witness chart T tests) :
    ∀ Y : GenusTwo, lambda1 Y.val ≤ lambda1 (surface witness) ∧
      (lambda1 Y.val = lambda1 (surface witness) ↔ Isometric Y.val (surface witness)) := by
  refine ShortestMatching.theta_of_globalChart witness chart (ShortestMatching.globalChart_of_parts compact finite chartReduction) (ball30 inputs) ?_
  rw [member_zero]
  exact oriented_to_isometric (member_of_same_moduli_point (X := bolzaPoint) rfl)

omit inputs in
/-- The chart reduction from a marking of a surface isometric to each theta surface that passes the distortion test. -/
theorem chartReduction_of_markings {T : ThetaFamily} {tests : ShortestMatching.TestFunctions}
    (markings : ∀ p, ShortestMatching.Admissible p → ShortestMatching.distortionTest tests p < 0 →
      ∃ (F : Field) (Y : GenusTwo) (V : ℍ ≃ₜ ℍ), Isometric (atPoint T p).val Y.val ∧ wpNorm witness F < 3 / 10 ∧ CoverMarking witness F Y V) :
    ShortestMatching.ChartReduction witness chart T tests := by
  intro p hp ht
  obtain ⟨F, Y, V, hi, hF, hV⟩ := markings p hp ht
  exact ⟨F, hi.trans (oriented_to_isometric (member_of_marking hF.le hV)), hF⟩

end Bolza.PaperSkeleton.KYGlobal.NativeTops

#print axioms Bolza.PaperSkeleton.KYGlobal.NativeTops.family_realization
#print axioms Bolza.PaperSkeleton.KYGlobal.NativeTops.exists_marked_member
#print axioms Bolza.PaperSkeleton.KYGlobal.NativeTops.moduliPoint_of_marking
#print axioms Bolza.PaperSkeleton.KYGlobal.NativeTops.member_of_marking
#print axioms Bolza.PaperSkeleton.KYGlobal.NativeTops.ball30
#print axioms Bolza.PaperSkeleton.KYGlobal.NativeTops.marked_lt
#print axioms Bolza.PaperSkeleton.KYGlobal.NativeTops.strict_local
#print axioms Bolza.PaperSkeleton.KYGlobal.NativeTops.strict_local_of_markings
#print axioms Bolza.PaperSkeleton.KYGlobal.NativeTops.theta_of_matching
#print axioms Bolza.PaperSkeleton.KYGlobal.NativeTops.chartReduction_of_markings
#print axioms Bolza.PaperSkeleton.KYGlobal.NativeTops.image_of_classical_markings
