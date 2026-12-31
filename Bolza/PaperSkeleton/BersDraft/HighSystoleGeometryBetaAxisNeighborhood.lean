/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.HighSystoleGeometryBetaAffineSigns
public import Bolza.PaperSkeleton.MetricPants.AxisSeparation
import Bolza.PaperSkeleton.MetricPants.LorentzCuffLine
import Bolza.PaperSkeleton.MetricPants.PiecePathLift
import Mathlib.Tactic.Group

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.HighSystoleGeometryBetaAxisNeighborhood

open Set Metric Model Geodesics ClosedGeodesics ClosedGeodesicsLoops
open Straightening.Carriers Straightening.Simplicity
open MetricPants.AxisSeparation MetricPants.LorentzCuffLine MetricPants.LorentzLineMotion
open ThinPartUniformizingAction HyperbolicPolygons.Lines
open HighSystoleGeometryBetaWallReadout
open scoped UpperHalfPlane

theorem exists_axis_walls {X : Surface} {g : X.group} (A : AxisData X g) :
    ∃ L : X.group → GeodesicLine, ∀ k,
      (L k).carrier = (k : ℍ ≃ᵢ ℍ) '' carrier g := by
  let E := nativeSL2 A.matrix
  obtain ⟨M, hM⟩ := lorentz_image_vertical E
  have hEg : E '' {z : ℍ | z.re = 0} = carrier g := by
    ext z
    rw [← axisCarrier_eq_carrier A, mem_axisCarrier_iff A z]
    exact ⟨fun ⟨u, hu, he⟩ => by rw [← he, E.symm_apply_apply]; exact hu,
      fun hz => ⟨E.symm z, hz, E.apply_symm_apply z⟩⟩
  let L (k : X.group) := transportLine (k : ℍ ≃ᵢ ℍ) M
  refine ⟨L, fun k => ?_⟩
  change (transportLine (k : ℍ ≃ᵢ ℍ) M).carrier = _
  rw [transportLine_carrier, hM, hEg]

theorem cuff_preimage_of_axis {X : Surface} {g : X.group} (β : SimpleGeodesic X)
    (hβ : X.projection '' carrier g = range β.path) :
    (⋃ k : X.group, (k : ℍ ≃ᵢ ℍ) '' carrier g) = X.projection ⁻¹' range β.path := by
  ext z
  constructor
  · intro hz
    obtain ⟨k, w, hw, rfl⟩ := mem_iUnion.mp hz
    change X.projection ((k : ℍ ≃ᵢ ℍ) w) ∈ range β.path
    rw [projection_invariant, ← hβ]
    exact mem_image_of_mem _ hw
  · intro hz
    have he : X.projection z ∈ X.projection '' carrier g := by
      rw [hβ]
      exact hz
    obtain ⟨w, hw, he⟩ := he
    obtain ⟨k, hk⟩ := (projection_eq_iff_deck X w z).mp he
    exact mem_iUnion.mpr ⟨k, w, hw, hk⟩

theorem wallRe_continuous {X : Surface} {g : X.group} (A : AxisData X g) (k : X.group) :
    Continuous (wallRe A k) :=
  UpperHalfPlane.continuous_re.comp
    ((nativeSL2 A.matrix).symm.continuous.comp (k : ℍ ≃ᵢ ℍ).symm.continuous)

theorem exists_isolated_axis_neighborhood {X : Surface} {g : X.group} (A : AxisData X g)
    (hg : g ≠ 1) (hnc : ∀ k : X.group, ¬ Crosses g (k * g * k⁻¹))
    {w : ℍ} (hw : w ∈ carrier g) :
    ∃ U : Set ℍ, IsOpen U ∧ IsPreconnected U ∧ w ∈ U ∧
      ∀ k : X.group, (k : ℍ ≃ᵢ ℍ) '' carrier g ≠ carrier g →
        Disjoint U ((k : ℍ ≃ᵢ ℍ) '' carrier g) := by
  obtain ⟨r, hr, hdist⟩ := separated_translates (h := g) A
  letI localPlane : LocallyPathConnectedSpace ℍ :=
    (ThinPartFermi.homeomorph 1 one_ne_zero).locallyPathConnectedSpace
  let U := pathComponentIn (ball w r) w
  have hwB : w ∈ Metric.ball w r := mem_ball_self hr
  refine ⟨U, isOpen_ball.pathComponentIn w, (isPathConnected_pathComponentIn hwB).isConnected.isPreconnected,
    mem_pathComponentIn_self hwB, ?_⟩
  intro k hk
  have hk' : k * g * k⁻¹ ≠ 1 := by
    intro he
    apply hg
    calc
      g = k⁻¹ * (k * g * k⁻¹) * k := by group
      _ = 1 := by simp [he]
  have hdis : Disjoint (carrier g) (carrier (k * g * k⁻¹)) := by
    apply Set.disjoint_left.mpr
    intro z hz hzk
    exact hnc k ⟨hg, hk', fun he => hk ((carrier_conj k g).symm.trans he.symm), z, hz, hzk⟩
  apply Set.disjoint_left.mpr
  intro v hv hvk
  have hvB : dist v w < r := mem_ball.mp (pathComponentIn_subset hv)
  rw [dist_comm] at hvB
  exact hvB.not_ge (hdist k hdis w hw v ((carrier_conj k g).symm ▸ hvk))

/-- A point on the axis is approached from both strict native sides. -/
theorem axis_mem_strict_side_closures {X : Surface} {g : X.group} (A : AxisData X g)
    {w : ℍ} (hw : w ∈ carrier g) :
    w ∈ closure {u | 0 < wallRe A 1 u} ∧ w ∈ closure {u | wallRe A 1 u < 0} := by
  let E := nativeSL2 A.matrix
  let y := E.symm w
  have hy : y.re = 0 := (mem_axisCarrier_iff A w).mp ((axisCarrier_eq_carrier A).symm ▸ hw)
  let line (r : ℝ) : ℍ := E ⟨⟨r, y.im⟩, y.im_pos⟩
  have hc : Continuous line := by
    apply E.continuous.comp
    apply UpperHalfPlane.isEmbedding_coe.continuous_iff.mpr
    have h : Continuous (fun r : ℝ => (r : ℂ) + (y.im : ℂ) * Complex.I) :=
      Complex.continuous_ofReal.add continuous_const
    exact h.congr (fun r => by apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im])
  have hline (r : ℝ) : wallRe A 1 (line r) = r := by
    change (E.symm (E (⟨⟨r, y.im⟩, y.im_pos⟩ : ℍ))).re = r
    rw [E.symm_apply_apply] <;> rfl
  have h₀ : line 0 = w := by
    have he : (⟨⟨0, y.im⟩, y.im_pos⟩ : ℍ) = y := by
      apply UpperHalfPlane.ext
      exact Complex.ext hy.symm rfl
    exact (congrArg E he).trans (E.apply_symm_apply w)
  constructor
  · have h : (0 : ℝ) ∈ closure (Ioi 0) := by rw [closure_Ioi] <;> exact le_rfl
    rw [← h₀]
    apply (closure_mono ?_) ((image_closure_subset_closure_image hc) (mem_image_of_mem line h))
    rintro _ ⟨r, hr, rfl⟩
    change 0 < wallRe A 1 (line r)
    rwa [hline]
  · have h : (0 : ℝ) ∈ closure (Iio 0) := by rw [closure_Iio] <;> exact le_rfl
    rw [← h₀]
    apply (closure_mono ?_) ((image_closure_subset_closure_image hc) (mem_image_of_mem line h))
    rintro _ ⟨r, hr, rfl⟩
    change wallRe A 1 (line r) < 0
    rwa [hline]

end Bolza.PaperSkeleton.BersDraft.HighSystoleGeometryBetaAxisNeighborhood
