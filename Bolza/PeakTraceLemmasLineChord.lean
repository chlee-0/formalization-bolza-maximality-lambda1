/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.HyperbolicPolygons.Hexagon
import Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientLineContinuation
import Bolza.PaperSkeleton.ClosedGeodesicsVertical
import Bolza.PaperSkeleton.MetricPants.IncidentSeamChords
import Bolza.PaperSkeleton.MetricPants.LorentzCuffLine
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PeakTraceLemmasLineChord

open Set ThinPartNativeHalfspaces ThinPartBisectorGeodesics
open ThinPartFermi (lift axis_distance)
open HyperbolicPolygons.Lines
open PaperSkeleton.ClosedGeodesicsVertical
open PaperSkeleton.BersDraft.HyperellipticQuotientLineContinuation
open PaperSkeleton.BersDraft.HyperellipticQuotientBranchAngle
open PaperSkeleton.MetricPants.LorentzCuffLine
open PaperSkeleton.MetricPants.IncidentSeamChords (pathPoint_mem_line)
open scoped UpperHalfPlane

theorem lorentz_line_of_isometry (G : ℝ → ℍ) (hG : Isometry G) :
    ∃ L : GeodesicLine, L.carrier = range G := by
  have hd : dist (G 0) (G 1) = (1 : ℝ) * 1 := by
    rw [hG.dist_eq, Real.dist_eq, zero_sub, abs_neg, abs_one, mul_one]
  obtain ⟨e, he₀, he₁⟩ := pair_normalization 1 1 one_pos one_pos (G 0) (G 1) hd
  let V (t : ℝ) := lift 1 (0, t)
  let H := e ∘ V
  have hV : Isometry V := Isometry.of_dist_eq fun s t => by
    change dist (lift 1 (0, s)) (lift 1 (0, t)) = dist s t
    rw [axis_distance, one_mul, Real.dist_eq]
  have hH : Isometry H := e.isometry.comp hV
  have h₀ : G 0 = H 0 := he₀.symm
  have h₁ : G 1 = H 1 := he₁.symm
  have heq : G = H := line_eq_of_radialDirection hG hH h₀
    (congrArg (radialDirection (G 0)) h₁)
  obtain ⟨L, hL⟩ := lorentz_image_vertical e
  have hvr : range V = {z : ℍ | z.re = 0} := by
    have he : V = verticalLine 0 := by
      funext t
      simp [V, verticalLine]
    exact he ▸ verticalLine_range 0
  refine ⟨L, ?_⟩
  rw [heq, hL]
  exact (congrArg (fun K => e '' K) hvr.symm).trans (range_comp e V).symm

private theorem pathPoint_injective {p q : ℍ} (hpq : p ≠ q) :
    Function.Injective (pathPoint p q) := by
  intro s t he
  have hd := congrArg ThinPartNativeHalfspaces.coordinates he
  rw [coordinates_pathPoint, coordinates_pathPoint] at hd
  have h₁ := congrArg Prod.fst hd
  have h₂ := congrArg Prod.snd hd
  change (1 - (s : ℝ)) * p.re + (s : ℝ) * q.re =
    (1 - (t : ℝ)) * p.re + (t : ℝ) * q.re at h₁
  let u := (ThinPartNativeHalfspaces.coordinates p).2
  let v := (ThinPartNativeHalfspaces.coordinates q).2
  change (1 - (s : ℝ)) * u + (s : ℝ) * v =
    (1 - (t : ℝ)) * u + (t : ℝ) * v at h₂
  by_contra hst
  have hn : (s : ℝ) - (t : ℝ) ≠ 0 := fun e => hst (Subtype.ext (sub_eq_zero.mp e))
  have h₁' : ((s : ℝ) - (t : ℝ)) * (p.re - q.re) = 0 := by nlinarith only [h₁]
  have h₂' : ((s : ℝ) - (t : ℝ)) * (u - v) = 0 := by nlinarith only [h₂]
  exact hpq (ThinPartNativeHalfspaces.coordinates_injective (Prod.ext
    (sub_eq_zero.mp ((mul_eq_zero.mp h₁').resolve_left hn))
    (sub_eq_zero.mp ((mul_eq_zero.mp h₂').resolve_left hn))))

/-- The straight segment in the affine upper-half-plane coordinates is
exactly the segment of the unit-speed line between the two parameters. -/
theorem chord_eq_line_segment (G : ℝ → ℍ) (hG : Isometry G) {s t : ℝ} (hst : s ≤ t) :
    range (pathPoint (G s) (G t)) = G '' Icc s t := by
  by_cases heq : s = t
  · subst t
    ext z
    constructor
    · rintro ⟨u, rfl⟩
      refine ⟨s, ⟨le_rfl, le_rfl⟩, ?_⟩
      apply ThinPartNativeHalfspaces.coordinates_injective
      rw [coordinates_pathPoint, ← add_smul, sub_add_cancel, one_smul]
    · rintro ⟨u, hu, rfl⟩
      have he : u = s := le_antisymm hu.2 hu.1
      exact ⟨0, (pathPoint_start _ _).trans (congrArg G he.symm)⟩
  have hlt : s < t := lt_of_le_of_ne hst heq
  obtain ⟨L, hL⟩ := lorentz_line_of_isometry G hG
  have hmem (u : unitInterval) : pathPoint (G s) (G t) u ∈ range G := by
    rw [← hL]
    exact pathPoint_mem_line L (hL.symm ▸ mem_range_self s) (hL.symm ▸ mem_range_self t) u
  let f (u : unitInterval) : ℝ := (hmem u).choose
  have hf (u : unitInterval) : G (f u) = pathPoint (G s) (G t) u := (hmem u).choose_spec
  have hf₀ : f 0 = s := hG.injective ((hf 0).trans (pathPoint_start _ _))
  have hf₁ : f 1 = t := hG.injective ((hf 1).trans (pathPoint_end _ _))
  have hfc : Continuous f := hG.isEmbedding.continuous_iff.mpr
    ((pathPoint_continuous _ _).congr (fun u => (hf u).symm))
  have hfi : Function.Injective f := fun u v e => pathPoint_injective
    (fun e' => heq (hG.injective e')) ((hf u).symm.trans ((congrArg G e).trans (hf v)))
  have hfm : StrictMono f := hfc.strictMono_of_inj_boundedOrder
    (show f 0 ≤ f 1 by rw [hf₀, hf₁]; exact hst) hfi
  ext z
  constructor
  · rintro ⟨u, rfl⟩
    refine ⟨f u, ⟨?_, ?_⟩, hf u⟩
    · exact hf₀ ▸ hfm.monotone (show (0 : unitInterval) ≤ u from u.property.1)
    · exact hf₁ ▸ hfm.monotone (show u ≤ (1 : unitInterval) from u.property.2)
  · rintro ⟨u, hu, rfl⟩
    have hu' : u ∈ Icc (f 0) (f 1) := by rwa [hf₀, hf₁]
    obtain ⟨v, hv⟩ := intermediate_value_univ (0 : unitInterval) (1 : unitInterval) hfc hu'
    exact ⟨v, (hf v).symm.trans (congrArg G hv)⟩

end Bolza.PeakTraceLemmasLineChord
