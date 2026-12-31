/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.NativeKleinMetric
import Bolza.T3NativeWPCover

/-! Actual local marked Klein charts from the native Bolza projection. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Bolza.KYBall.NativeKleinPatch

open Filter Set GluedCurve Topology
open scoped ContDiff Manifold UpperHalfPlane
open WPNativeBolzaEvaluation (Geometry)
open ThinPartFermi (Plane)
open KleinTrialCoordinateSwap (swap octagon_coordinates)
open NativeKleinMetric (upperPoint coordinates_upperPoint point)
open PaperSkeleton.SurfaceTheta.DoubleTrial
open KleinDensity (d project)
open Integrals.KleinFermiChart (toFermi toFermi_eq differentiableAt_toFermi)

attribute [local instance] T3AxialBaseline.sourcePseudoMetric
  T3AxialBaseline.sourceCharts T3AxialBaseline.sourceManifold

def disk : Set Plane := {p | 0 < d p}

theorem disk_open : IsOpen disk :=
  isOpen_lt continuous_const
    ((continuous_const.sub (continuous_fst.mul continuous_fst)).sub
      (continuous_snd.mul continuous_snd))

private theorem swap_defect (p : Plane) : d (swap p) = d p := by
  change 1 - p.2 * p.2 - p.1 * p.1 = 1 - p.1 * p.1 - p.2 * p.2
  ring

private theorem swap_swap (p : Plane) : swap (swap p) = p := by
  exact Prod.ext rfl rfl

theorem coordinates_mem_disk (z : ℍ) : KleinOctagonMirrors.coordinates z ∈ disk := by
  change 0 < d (KleinOctagonMirrors.coordinates z)
  rw [octagon_coordinates, swap_defect]
  exact KleinDensity.project_d_pos z

theorem upperPoint_coordinates (z : ℍ) :
    upperPoint (KleinOctagonMirrors.coordinates z) = z := by
  have hz : 0 < d (project z) := KleinDensity.project_d_pos z
  change ThinPartFermi.lift 1 (toFermi (swap (KleinOctagonMirrors.coordinates z))) = z
  rw [octagon_coordinates, swap_swap, toFermi_eq _ hz,
    ThinPartFermi.inverse_right 1 one_ne_zero, KleinDensity.lift_project]

theorem coordinates_continuous : Continuous KleinOctagonMirrors.coordinates := by
  have hN : Continuous (fun z : ℍ => Complex.normSq (z : ℂ)) :=
    Complex.continuous_normSq.comp UpperHalfPlane.continuous_coe
  have hden : Continuous (fun z : ℍ => Complex.normSq (z : ℂ) + 1) :=
    hN.add continuous_const
  have hne (z : ℍ) : Complex.normSq (z : ℂ) + 1 ≠ 0 :=
    (add_pos_of_nonneg_of_pos (Complex.normSq_nonneg (z : ℂ)) zero_lt_one).ne'
  have he := funext KleinOctagonMirrors.coordinates_eq
  rw [he]
  exact ((hN.sub continuous_const).div hden hne).prodMk
    ((continuous_const.mul UpperHalfPlane.continuous_re).div hden hne)

private theorem upperPoint_continuousOn : ContinuousOn upperPoint disk := by
  intro p hp
  have hd : 0 < d (swap p) := by
    rw [swap_defect]
    exact hp
  have hT := (differentiableAt_toFermi _ hd).continuousAt.comp swap.continuous.continuousAt
  exact ((ThinPartFermiCovering.lift_analytic 1).continuous.continuousAt.comp hT).continuousWithinAt

/-- The actual marked upper-half-plane coordinates, with exactly the Klein disk as target. -/
def upperChart : OpenPartialHomeomorph ℍ Plane where
  toPartialEquiv :=
    { toFun := KleinOctagonMirrors.coordinates
      invFun := upperPoint
      source := univ
      target := disk
      map_source' := fun z _ => coordinates_mem_disk z
      map_target' := fun _ _ => mem_univ _
      left_inv' := fun z _ => upperPoint_coordinates z
      right_inv' := fun _ hp => coordinates_upperPoint hp }
  open_source := isOpen_univ
  open_target := disk_open
  continuousOn_toFun := coordinates_continuous.continuousOn
  continuousOn_invFun := upperPoint_continuousOn

/-- Restrict the marked Klein coordinates to the exact native cover inverse at
the chosen lifted point. -/
def chart (G : Geometry) (I : ℍ ≃ᵢ ℍ) (z : ℍ) : OpenPartialHomeomorph Space Plane :=
  (G.localDiffeo (I z)).localInverse.toOpenPartialHomeomorph.trans
    (I.symm.toHomeomorph.toOpenPartialHomeomorph.trans upperChart)

theorem center_mem_source (G : Geometry) (I : ℍ ≃ᵢ ℍ) (z : ℍ) :
    G.projection (I z) ∈ (chart G I z).source := by
  change G.projection (I z) ∈ (G.localDiffeo (I z)).localInverse.source ∧
    (G.localDiffeo (I z)).localInverse (G.projection (I z)) ∈
      (I.symm.toHomeomorph.toOpenPartialHomeomorph.trans upperChart).source
  exact ⟨(G.localDiffeo (I z)).localInverse_mem_source, ⟨mem_univ _, mem_univ _⟩⟩

/-- The chart sources cover the same actual surface for any fixed marking isometry. -/
theorem covers (G : Geometry) (I : ℍ ≃ᵢ ℍ) :
    (⋃ z : ℍ, (chart G I z).source) = Set.univ := by
  apply eq_univ_of_forall
  intro x
  obtain ⟨y, hy⟩ := T3NativeWPCover.surjective G x
  obtain ⟨z, hz⟩ := I.surjective y
  have he : G.projection (I z) = x := (congrArg G.projection hz).trans hy
  have hm := center_mem_source G I z
  rw [he] at hm
  exact mem_iUnion.mpr ⟨z, hm⟩

theorem chart_target_subset (G : Geometry) (I : ℍ ≃ᵢ ℍ) (z : ℍ) :
    (chart G I z).target ⊆ disk := by
  intro p hp
  exact hp.1.1

/-- The actual inverse chart agrees with the same point map used for the
native metric and area theorem. -/
theorem inverse_eq (G : Geometry) (I : ℍ ≃ᵢ ℍ) (z : ℍ) {p : Plane}
    (hp : p ∈ (chart G I z).target) :
    (chart G I z).symm p = point G I p := by
  change (G.localDiffeo (I z)).localInverse.symm (I (upperPoint p)) =
    G.projection (I (upperPoint p))
  have hq : I (upperPoint p) ∈ (G.localDiffeo (I z)).localInverse.target := hp.2
  let L := (G.localDiffeo (I z)).localInverse.toOpenPartialHomeomorph
  have hy : L.symm (I (upperPoint p)) ∈ L.source := L.map_target hq
  have he := (G.localDiffeo (I z)).localInverse_right_inv hy
  change G.projection (L (L.symm (I (upperPoint p)))) =
    L.symm (I (upperPoint p)) at he
  rw [L.right_inv hq] at he
  exact he.symm

theorem inverse_germ (G : Geometry) (I : ℍ ≃ᵢ ℍ) (z : ℍ) {p : Plane}
    (hp : p ∈ (chart G I z).target) :
    ((chart G I z).symm : Plane → Space) =ᶠ[𝓝 p] point G I := by
  filter_upwards [(chart G I z).open_target.mem_nhds hp] with q hq
  exact inverse_eq G I z hq

end Bolza.KYBall.NativeKleinPatch

#print axioms Bolza.KYBall.NativeKleinPatch.upperChart
#print axioms Bolza.KYBall.NativeKleinPatch.center_mem_source
#print axioms Bolza.KYBall.NativeKleinPatch.covers
#print axioms Bolza.KYBall.NativeKleinPatch.inverse_germ
