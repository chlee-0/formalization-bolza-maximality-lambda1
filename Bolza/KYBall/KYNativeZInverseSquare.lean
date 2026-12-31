/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.NativeMarkedInverseContinuation
import Bolza.KYBall.KYNativeZIntegral

/-! Transport the continued inverse to the open forward square using the
marked first-sheet homeomorphism. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.KYBall.KYNativeZInverseSquare

open Set Filter Topology GluedCurve CurveAtlas
open scoped UpperHalfPlane ContDiff Manifold
open WPNativeBolzaEvaluation (Geometry)
open R2EOctagonBelyiSide.NormalizedMap (Normalization octagonQuotient)
open R2FMetricTransport.Base (BiholomorphicComparison)
open OctagonMarkedInterior (point)
open OctagonTriangleInteriors (reflectedRegion)
open KYInverseSchwarzRows (squareInverse)
open NativeMarkedDiskCoframe (diskMap)
open ThinPartCayleySchwarz (toDisk fromDisk_toDisk toDisk_lt)
open NativeChamberFirstSheet (firstInclusion firstInclusion_openEmbedding)
open NativeMarkedInverseContinuation (chamber coordinate diskMap_complex graph_coordinate_germ
  coordinate_analytic inverse_germ_on_chamber)
open KYNativeZRecordPoint (recordPoint recordPoint_mem)

local notation "sheet" =>
  ThinPartPromotedSheets.charts firstInclusion firstInclusion_openEmbedding 0

/-- A marked inverse law on the disk chamber gives all the local graph
germs required for the forward square integral. -/
theorem on_square_on_chamber (G : Geometry) {N : Normalization}
    (F : BiholomorphicComparison (octagonQuotient N)) (e : ℍ ≃ᵢ ℍ) (C : ℝ)
    (he : e = 1 ∨ e = R2EOctagonBelyiSide.Action.rotation ^ 4)
    (H : reflectedRegion ≃ₜ (sheet).source)
    (hH : ∀ z : reflectedRegion, (H z : Space) = point G F (e z))
    {ζ₀ : ℂ} (hζ₀ : ζ₀ ∈ chamber)
    (hStart : squareInverse C ∘ coordinate G F e =ᶠ[𝓝 ζ₀] fun w : ℂ => w ^ 2) :
    ∀ q t : ℝ, ∀ (hq : q ∈ Ioo (0 : ℝ) 1) (ht : t ∈ Ioo (0 : ℝ) 1),
      let p := recordPoint q t
      let a := NativeConeWPRecordPoint.center p (recordPoint_mem hq ht)
      let k : Kind := .graph a.1 a.2
      let readout := (chart false k : Space → ℂ) ∘ diskMap G F e
      ∃ z : reflectedRegion, ∃ m : ℂ,
        let ζ := toDisk UpperHalfPlane.I z
        diskMap G F e ζ = inclusion false a.1 ∧ HasDerivAt readout m ζ ∧
          squareInverse C ∘ readout =ᶠ[𝓝 ζ] fun u : ℂ => u ^ 2 := by
  intro q t hq ht
  let p := recordPoint q t
  let hp := recordPoint_mem hq ht
  let a := NativeConeWPRecordPoint.center p hp
  let k : Kind := .graph a.1 a.2
  let readout := (chart false k : Space → ℂ) ∘ diskMap G F e
  have hT : ThinPartGnomonicJacobian.point p ∈ (sheet).target := by
    rw [ThinPartPromotedSheets.charts_target]
    exact mem_image_of_mem _ (ThinPartGnomonicChamber.chamberPoint_bijOn.1 hp)
  have hfirst : (sheet).symm (ThinPartGnomonicJacobian.point p) = inclusion false a.1 := by
    rw [ThinPartPromotedSheets.charts_inverse, ThinPartGnomonicJacobian.point,
      ContinuousLinearEquiv.symm_apply_apply] <;> rfl
  let y : (sheet).source := ⟨inclusion false a.1, hfirst ▸ (sheet).map_target hT⟩
  let z : reflectedRegion := H.symm y
  let ζ := toDisk UpperHalfPlane.I z
  have hζ : ‖ζ‖ < 1 := toDisk_lt _ _
  have hζmem : ζ ∈ chamber := ⟨z, z.property, rfl⟩
  have hpnt : diskMap G F e ζ = inclusion false a.1 := by
    rw [diskMap, fromDisk_toDisk, ← hH z]
    exact congrArg Subtype.val (H.apply_symm_apply y)
  have hsrc : diskMap G F e ζ ∈ (chart false k).source := by
    rw [hpnt]
    exact NativeConeWPRecordPoint.center_mem p hp
  have hMap : MapsTo (point G F ∘ e) reflectedRegion (sheet).source := by
    intro w hw
    change point G F (e w) ∈ (sheet).source
    have hEq : (H ⟨w, hw⟩ : Space) = point G F (e w) := hH ⟨w, hw⟩
    rw [← hEq]
    exact (H ⟨w, hw⟩).property
  have hRead : readout =ᶠ[𝓝 ζ] coordinate G F e :=
    graph_coordinate_germ G F e he hζ hsrc
  have hD := ((coordinate_analytic G F e he hMap) ζ hζmem).differentiableAt.hasDerivAt
  have hComp : squareInverse C ∘ readout =ᶠ[𝓝 ζ] squareInverse C ∘ coordinate G F e :=
    hRead.mono fun _ hw => congrArg (squareInverse C) hw
  exact ⟨z, deriv (coordinate G F e) ζ, hpnt, hD.congr_of_eventuallyEq hRead, hComp.trans
    (inverse_germ_on_chamber G F e C he hMap hζ₀ hStart ζ hζmem)⟩

theorem on_square (G : Geometry) {N : Normalization}
    (F : BiholomorphicComparison (octagonQuotient N)) (e : ℍ ≃ᵢ ℍ) (C : ℝ)
    (he : e = 1 ∨ e = R2EOctagonBelyiSide.Action.rotation ^ 4)
    (H : reflectedRegion ≃ₜ (sheet).source)
    (hH : ∀ z : reflectedRegion, (H z : Space) = point G F (e z))
    {ζ₀ : ℂ} (hζ₀ : ζ₀ ∈ chamber)
    (hStart : squareInverse C ∘ coordinate G F e =ᶠ[𝓝 ζ₀] fun w : ℂ => w ^ 2) :
    KYNativeZIntegral.MarkedInverseOnSquare G F e C := by
  intro q t hq ht
  obtain ⟨z, m, hp, hd, hInv⟩ := on_square_on_chamber G F e C he H hH hζ₀ hStart q t hq ht
  exact ⟨toDisk UpperHalfPlane.I z, m, toDisk_lt _ _, hp, hd, hInv⟩

end Bolza.KYBall.KYNativeZInverseSquare

#print axioms Bolza.KYBall.KYNativeZInverseSquare.on_square
#print axioms Bolza.KYBall.KYNativeZInverseSquare.on_square_on_chamber
