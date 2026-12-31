/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PeakTriple.SpokeIsometry
public import Bolza.PeakTriple.SeparatorSideConvex
public import Bolza.PaperSkeleton.MetricPants.FermiStrips
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PeakTriple.CutAxisIncidence

open Set Topology Filter
open scoped UpperHalfPlane
open Bolza.ThinPartNativeHalfspaces
open Bolza.ThinPartFermi (lift scale x y)
open Bolza.ThinPartFanMeasure (spoke)
open Bolza.ThinPartFanTriangles (coordinates_spoke)
open Bolza.PeakTriple.SpokeIsometry (image_spoke)
open Bolza.PeakTriple.SeparatorSideConvex (closed_separator_piece_spoke)
open Bolza.ThinPartUniformizingAction (nativeSL2)
open Bolza.PaperSkeleton.Model Bolza.PaperSkeleton.Geodesics Bolza.PaperSkeleton.ClosedGeodesics
open Bolza.PaperSkeleton.MetricPants.FermiStrips (chart chart_add_int chart_carrier)
open Bolza.PaperSkeleton.MetricPants.LiftedSides
open Bolza.PaperSkeleton.Straightening.Carriers (carrier)

private theorem coordinates_shift (ell r t s : ℝ) :
    coordinates (lift ell (r, t + s)) =
      (Real.exp (ell * s) * (coordinates (lift ell (r, t))).1,
       Real.exp (ell * s) ^ 2 * (coordinates (lift ell (r, t))).2) := by
  simp only [coordinates, Bolza.ThinPartFermi.lift_re, Bolza.ThinPartFermi.lift_im,
    x, y, scale, mul_add, Real.exp_add]
  apply Prod.ext <;> dsimp <;> ring

private theorem chord_coordinate (ell r t s : ℝ) :
    let u := Real.exp (- (ell * s))
    let p := coordinates (lift ell (r, t))
    (2 * u * p.1 / (1 + u ^ 2), p.2) ∈
      segment ℝ (coordinates (lift ell (r, t + (-s)))) (coordinates (lift ell (r, t + s))) := by
  let u := Real.exp (-(ell * s))
  let p := coordinates (lift ell (r, t))
  have hu : 0 < u := Real.exp_pos _
  have hv : 0 < 1 + u ^ 2 := by positivity
  have hsmall : coordinates (lift ell (r, t + (-s))) = (u * p.1, u ^ 2 * p.2) := by
    rw [coordinates_shift, mul_neg]
  have hlarge : coordinates (lift ell (r, t + s)) = (u⁻¹ * p.1, u⁻¹ ^ 2 * p.2) := by
    rw [coordinates_shift, show Real.exp (ell * s) = u⁻¹ by
      simp only [u, Real.exp_neg, inv_inv]]
  change (2 * u * p.1 / (1 + u ^ 2), p.2) ∈
    segment ℝ (coordinates (lift ell (r, t + (-s)))) (coordinates (lift ell (r, t + s)))
  rw [hsmall, hlarge, segment_eq_image]
  refine ⟨u ^ 2 / (1 + u ^ 2), ⟨by positivity, (div_le_one hv).mpr (by linarith)⟩, ?_⟩
  apply Prod.ext
  · change (1 - u ^ 2 / (1 + u ^ 2)) * (u * p.1) +
        u ^ 2 / (1 + u ^ 2) * (u⁻¹ * p.1) = 2 * u * p.1 / (1 + u ^ 2)
    field_simp [hu.ne', hv.ne'] <;> ring
  · change (1 - u ^ 2 / (1 + u ^ 2)) * (u ^ 2 * p.2) +
        u ^ 2 / (1 + u ^ 2) * (u⁻¹ ^ 2 * p.2) = p.2
    field_simp [hu.ne', hv.ne'] <;> ring

private theorem tendsto_chord_coordinate {ell : ℝ} (hell : 0 < ell) (p : ℝ × ℝ) :
    Tendsto (fun n : ℕ =>
      let u := Real.exp (-(ell * (n : ℝ)))
      (2 * u * p.1 / (1 + u ^ 2), p.2)) atTop (𝓝 (0, p.2)) := by
  have hm : Tendsto (fun n : ℕ => ell * (n : ℝ)) atTop atTop :=
    ((tendsto_const_mul_atTop_of_pos hell).mpr tendsto_id).comp tendsto_natCast_atTop_atTop
  have he := Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hm)
  have hc₁ : Continuous (fun u : ℝ => 2 * u * p.1 / (1 + u ^ 2)) :=
    ((continuous_const.mul continuous_id).mul continuous_const).div
      (continuous_const.add (continuous_id.pow 2)) (fun _ => by positivity)
  have hc := hc₁.prodMk (continuous_const : Continuous (fun _ : ℝ => p.2))
  simpa [Function.comp_def] using (hc.continuousAt (x := 0)).tendsto.comp he

/-- A motion preserving the native separator chamber has its axis
incident to the chamber closure. The chords between opposite translates
approach the vertical axis in the native Fermi normalization. -/
theorem axis_incident_of_stabilizer {X : Surface} (η : SimpleGeodesic X)
    {z : ℍ} (hz : X.projection z ∉ range η.path) {g : X.group} (a : AxisData X g)
    (hg : g ∈ stabilizer X (piece X (range η.path)ᶜ z)) :
    (carrier g ∩ closure (piece X (range η.path)ᶜ z)).Nonempty := by
  let C := piece X (range η.path)ᶜ z
  let ell := translationLength X g
  let e := nativeSL2 a.matrix
  obtain ⟨⟨r, t⟩, ht⟩ := (chart a).surjective z
  have hmem (n : ℤ) : chart a (r, t + (n : ℝ)) ∈ C := by
    rw [chart_add_int a, ht]
    have hn := (mem_stabilizer (g ^ n) C).mp ((stabilizer X C).zpow_mem hg n)
    rw [← hn]
    exact mem_image_of_mem _ (mem_connectedComponentIn hz)
  let p := coordinates (lift ell (r, t))
  let U := e.symm '' closure C
  have hU : IsClosed U := by
    change IsClosed (e.symm.toHomeomorph '' closure C)
    exact e.symm.toHomeomorph.isClosedMap _ isClosed_closure
  have hchord (n : ℕ) :
      spoke (lift ell (r, t + (-(n : ℝ)))) (lift ell (r, t + (n : ℝ))) ⊆ U := by
    have hp : e (lift ell (r, t + (-(n : ℝ)))) ∈ closure C := subset_closure (by
      change chart a (r, t + (-(n : ℝ))) ∈ C
      simpa only [Int.cast_neg, Int.cast_natCast] using hmem (-(n : ℤ)))
    have hq : e (lift ell (r, t + (n : ℝ))) ∈ closure C := subset_closure (by
      change chart a (r, t + (n : ℝ)) ∈ C
      simpa only [Int.cast_natCast] using hmem (n : ℤ))
    intro w hw
    refine ⟨e w, closed_separator_piece_spoke η z hp hq ?_, e.symm_apply_apply w⟩
    rw [← image_spoke]
    exact mem_image_of_mem _ hw
  have hlim : (0, p.2) ∈ closure (coordinates '' U) := by
    apply mem_closure_of_tendsto (tendsto_chord_coordinate a.positive p)
    exact Eventually.of_forall fun n => by
      apply image_mono (hchord n)
      rw [coordinates_spoke]
      exact chord_coordinate ell r t (n : ℝ)
  have hpos : (0 : ℝ) ^ 2 < p.2 := by
    have hp := coordinates_domain (lift ell (r, t))
    simpa only [zero_pow (by norm_num : (2 : ℕ) ≠ 0)] using
      (sq_nonneg p.1).trans_lt hp
  let w := fromCoordinates (0, p.2) hpos
  have hw : coordinates w = (0, p.2) := coordinates_from _ _
  have hemb : IsEmbedding coordinates :=
    IsEmbedding.subtypeVal.comp Bolza.ThinPartCellRadial.coordinateHomeomorph.isEmbedding
  have hwU : w ∈ U := by
    rw [← hU.closure_eq, hemb.closure_eq_preimage_closure_image]
    change coordinates w ∈ closure (coordinates '' U)
    rwa [hw]
  have hwC : e w ∈ closure C := by
    obtain ⟨v, hv, hvw⟩ := hwU
    rw [← hvw, e.apply_symm_apply]
    exact hv
  obtain ⟨q, hq⟩ := (chart a).surjective (e w)
  have hqw : lift ell q = w := e.injective hq
  have hzero : q.1 = 0 := by
    have hre : w.re = 0 := congrArg Prod.fst hw
    rw [← Bolza.ThinPartFermi.radius_lift ell q, hqw]
    simp [Bolza.ThinPartFermi.radius, hre]
  exact ⟨e w, hq ▸ (chart_carrier a q).mpr hzero, hwC⟩

end Bolza.PeakTriple.CutAxisIncidence
