/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.KYNativeZMassSeed

/-! The graph value and inverse germ at each point of the marked forward square. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.KYBall.KYNativeZGraphGerm

open Filter Set Topology GluedCurve CurveAtlas
open scoped UpperHalfPlane
open WPNativeBolzaEvaluation (Geometry)
open R2EOctagonBelyiSide.NormalizedMap (Normalization octagonQuotient)
open R2FMetricTransport.Base (BiholomorphicComparison)
open OctagonMarkedInterior (point)
open OctagonTriangleInteriors (reflectedRegion)
open NativeMarkedInverseContinuation (chamber coordinate)
open NativeMarkedDiskCoframe (diskMap)
open ThinPartCayleySchwarz (toDisk toDisk_lt)
open NativeChamberFirstSheet (firstInclusion firstInclusion_openEmbedding)
open KYNativeZChart (disk branch)
open KYNativeZRecordPoint (recordPoint recordPoint_mem recordPoint_readout)
open KYInverseSchwarzRows (squareInverse)

local notation "sheet" =>
  ThinPartPromotedSheets.charts firstInclusion firstInclusion_openEmbedding 0
local notation "coords" => ThinPartRealModel.coordinates

/-- The selected graph at the actual disk point carries the signed Euler inverse germ. -/
theorem disk_graph_germ (G : Geometry) {N : Normalization}
    (F : BiholomorphicComparison (octagonQuotient N)) (e : ℍ ≃ᵢ ℍ)
    (H : reflectedRegion ≃ₜ (sheet).source)
    (hH : ∀ z : reflectedRegion, (H z : Space) = point G F (e z)) {c q t : ℝ} (hc : 0 < c)
    (hq : q ∈ Ioo (0 : ℝ) 1) (ht : t ∈ Ioo (0 : ℝ) 1)
    (he : e = 1 ∨ e = R2EOctagonBelyiSide.Action.rotation ^ 4)
    {ζ₀ : ℂ} (hζ₀ : ζ₀ ∈ chamber)
    (hStart : squareInverse c ∘ coordinate G F e =ᶠ[𝓝 ζ₀] fun w : ℂ => w ^ 2) :
    let a := NativeConeWPRecordPoint.center (recordPoint q t) (recordPoint_mem hq ht)
    let k : Kind := .graph a.1 a.2
    let ζ := disk c q t
    let y := diskMap G F e ζ
    let g := (chart false k : Space → ℂ) ∘ diskMap G F e
    ∃ m : ℂ, ‖ζ‖ < 1 ∧ y = (sheet).symm (coords (branch q t)) ∧
      y ∈ (chart false k).source ∧ g ζ = branch q t ∧ HasDerivAt g m ζ ∧
      squareInverse c ∘ g =ᶠ[𝓝 ζ] fun u : ℂ => u ^ 2 := by
  let p := recordPoint q t
  let hp := recordPoint_mem hq ht
  let a := NativeConeWPRecordPoint.center p hp
  let k : Kind := .graph a.1 a.2
  obtain ⟨z, m, hpnt, hm, hLocal⟩ :=
    KYNativeZInverseSquare.on_square_on_chamber G F e c he H hH hζ₀ hStart q t hq ht
  let ζ := toDisk UpperHalfPlane.I z
  have hAt : (chart false k : Space → ℂ) (diskMap G F e ζ) = branch q t := by
    rw [hpnt]
    have hLocus : a.1 ∈ locus k := (UnbranchedChart.center_mem _ _ a.1.property a.2).2
    rw [chart_apply, affine_at k ⟨a.1, hLocus⟩]
    have hv : a.1.val.1 = ThinPartGnomonicChamber.chamberPoint p :=
      congrArg Prod.fst (ThinPartChamberSheets.parameter_val false _
        (ThinPartGnomonicChamber.chamberPoint_bijOn.1 hp))
    exact hv.trans (recordPoint_readout hq ht)
  have hSquare := hLocal.eq_of_nhds
  change squareInverse c ((chart false k : Space → ℂ) (diskMap G F e ζ)) = ζ ^ 2 at hSquare
  rw [hAt] at hSquare
  obtain ⟨hDisk, _⟩ := KYNativeZDiskPhase.klein_readout hc hq
    (Ioo_subset_Icc_self ht) z.property hSquare
  have hSheet : (sheet).symm (coords (branch q t)) = (inclusion false a.1 : Space) := by
    rw [← recordPoint_readout hq ht]
    change (sheet).symm (ThinPartGnomonicJacobian.point p) = _
    rw [ThinPartPromotedSheets.charts_inverse, ThinPartGnomonicJacobian.point,
      ContinuousLinearEquiv.symm_apply_apply] <;> rfl
  refine ⟨m, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hDisk]
    exact toDisk_lt _ _
  · rw [hDisk, hpnt, hSheet]
  · rw [hDisk, hpnt]
    exact NativeConeWPRecordPoint.center_mem p hp
  · rwa [hDisk]
  · rwa [hDisk]
  · rwa [hDisk]

end Bolza.KYBall.KYNativeZGraphGerm

#print axioms Bolza.KYBall.KYNativeZGraphGerm.disk_graph_germ
