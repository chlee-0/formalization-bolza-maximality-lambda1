/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.R2TriangleMap.Descent
public import Bolza.R2TriangleMap.PlanarInput
public import Bolza.R2EOctagonBelyiSide.NormalizedChart
import Mathlib.Analysis.Calculus.Deriv.Star

/-! The two open triangle germs of the descended map in the finite and reciprocal charts. -/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace Bolza.R2TriangleMap.SectorInterior

open Filter Metric Set Topology
open scoped ComplexConjugate ContDiff Manifold UpperHalfPlane
open Bolza.R2EOctagonBelyiSide.Action (TriangleQuotient pTriangle)
open Bolza.R2EOctagonBelyiSide.NormalizedChart (finiteChart_atlas finiteChart_mem)
open Bolza.R2EOctagonBelyiSide.SectorDisk (toDisk toDisk_eq_iff)
open Bolza.R2EOctagonBelyiSide.SectorMirrorGluing (boundary)
open Bolza.R2EOctagonBelyiSide.SectorReflection
open Bolza.R2EOctagonBelyiSide.SphereComplex
open Bolza.R2EOctagonBelyiSide.SphereReciprocal (reciprocal)
open Bolza.R2EOctagonBelyiSide.TriangleSector (doubledSector)
open Bolza.R2TriangleMap.Descent
open Bolza.R2TriangleMap.DiscReflection (circleReflection)
open Bolza.R2TriangleMap.HalfSector
open Bolza.R2TriangleMap.PlanarDomain

local notation "IC" => 𝓘(ℂ)

def triangleCoordinate (e : positiveHalf ≃ₜ ClosedDisk)
    (he : ∀ z : positiveHalf, (e z : ℂ) ∈ sphere (0 : ℂ) 1 ↔
      (z : ℍ).re = 0 ∨ boundary (z : ℍ)) : C(TriangleQuotient, OnePoint ℂ) :=
  quotientDiscMap (positiveDiskHomeomorph.symm.trans e) (fun w => by
    change (e (positiveDiskHomeomorph.symm w) : ℂ) ∈ sphere (0 : ℂ) 1 ↔ _
    rw [he, ← positiveDiskHomeomorph_circle_iff, positiveDiskHomeomorph.apply_symm_apply])

theorem triangleCoordinate_injective (e : positiveHalf ≃ₜ ClosedDisk)
    (he : ∀ z : positiveHalf, (e z : ℂ) ∈ sphere (0 : ℂ) 1 ↔
      (z : ℍ).re = 0 ∨ boundary (z : ℍ)) : Function.Injective (triangleCoordinate e he) :=
  quotientDiscMap_injective _ _

theorem triangleCoordinate_positive (e : positiveHalf ≃ₜ ClosedDisk)
    (he : ∀ z : positiveHalf, (e z : ℂ) ∈ sphere (0 : ℂ) 1 ↔
      (z : ℍ).re = 0 ∨ boundary (z : ℍ)) (z : positiveHalf) :
    triangleCoordinate e he (pTriangle z) = ((e z : ℂ) : OnePoint ℂ) := by
  have hside : 0 ≤ (inSector z : ℍ).re := z.property.2
  unfold triangleCoordinate
  change quotientDiscMap _ _ (R2EOctagonBelyiSide.SectorQuotient.sectorProjection (inSector z)) = _
  rw [quotientDiscMap_projection, sectorValue, if_pos hside]
  change ((e (positiveDiskHomeomorph.symm (toDisk (inSector z))) : ℂ) : OnePoint ℂ) = _
  rw [← positiveDiskHomeomorph_apply, positiveDiskHomeomorph.symm_apply_apply]

theorem triangleCoordinate_negative (e : positiveHalf ≃ₜ ClosedDisk)
    (he : ∀ z : positiveHalf, (e z : ℂ) ∈ sphere (0 : ℂ) 1 ↔
      (z : ℍ).re = 0 ∨ boundary (z : ℍ)) {z : ℍ} (hz : z.re < 0)
    (hm : mirror z ∈ positiveHalf) :
    triangleCoordinate e he (pTriangle z) =
      circleReflection ((e ⟨mirror z, hm⟩ : ℂ) : OnePoint ℂ) := by
  let w : positiveHalf := ⟨mirror z, hm⟩
  have hs : z ∈ doubledSector := by simpa only [mirror_mirror] using mirror_mem_sector hm.1
  let v : doubledSector := ⟨z, hs⟩
  have hside : ¬ 0 ≤ (v : ℍ).re := not_le.mpr hz
  have hd : toDisk v = toDisk (inSector w) := (toDisk_eq_iff v _).mpr (Or.inr rfl)
  unfold triangleCoordinate
  change quotientDiscMap _ _ (R2EOctagonBelyiSide.SectorQuotient.sectorProjection v) = _
  rw [quotientDiscMap_projection, sectorValue, if_neg hside, hd]
  change circleReflection ((e (positiveDiskHomeomorph.symm (toDisk (inSector w))) : ℂ) :
    OnePoint ℂ) = _
  rw [← positiveDiskHomeomorph_apply, positiveDiskHomeomorph.symm_apply_apply]

private theorem finite_inclusion_mdifferentiable (w : ℂ) :
    MDifferentiableAt IC IC (fun a : ℂ => (a : OnePoint ℂ)) w := by
  have hw : w ∈ finiteChart.target := by
    simpa only [finiteChart_coe] using finiteChart.map_source (finiteChart_mem w)
  have hh : ContMDiffAt IC IC ω finiteChart.symm w :=
    contMDiffAt_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas finiteChart_atlas) hw
  have hcoe : (finiteChart.symm : ℂ → OnePoint ℂ) = fun a : ℂ => (a : OnePoint ℂ) :=
    funext finiteChart_symm_apply
  rw [← hcoe]
  exact hh.mdifferentiableAt (by simp)

private theorem infinity_inclusion_mdifferentiable (w : ℂ) :
    MDifferentiableAt IC IC infinityChart.symm w := by
  have ha : infinityChart ∈ atlas ℂ (OnePoint ℂ) := by
    change infinityChart ∈ ({finiteChart, infinityChart} : Set _)
    simp
  have hw : w ∈ infinityChart.target := by
    have hall : ∀ v : ℂ, v ∈ finiteChart.target := fun v => by
      simpa only [finiteChart_coe] using finiteChart.map_source (finiteChart_mem v)
    rw [infinityChart, OpenPartialHomeomorph.trans_target, Homeomorph.toOpenPartialHomeomorph_target]
    exact ⟨hall w, Set.mem_univ _⟩
  exact (contMDiffAt_symm_of_mem_maximalAtlas
    (IsManifold.subset_maximalAtlas (I := IC) (n := ω) ha) hw).mdifferentiableAt (by simp)

private theorem coe_mirror (z : ℍ) : (mirror z : ℂ) = conj (-(z : ℂ)) := by
  apply Complex.ext <;> simp

theorem pullback_mdifferentiableAt_positive (e : positiveHalf ≃ₜ ClosedDisk)
    (he : ∀ z : positiveHalf, (e z : ℂ) ∈ sphere (0 : ℂ) 1 ↔
      (z : ℍ).re = 0 ∨ boundary (z : ℍ))
    {f : ℂ → ℂ} (hval : ∀ z : positiveHalf, f ((z : ℍ) : ℂ) = (e z : ℂ))
    (hf : DifferentiableOn ℂ f openTriangle) {z : ℍ} (hz : (z : ℂ) ∈ openTriangle) :
    MDifferentiableAt IC IC (triangleCoordinate e he ∘ pTriangle) z := by
  have hdf := (hf _ hz).differentiableAt (isOpen_openTriangle.mem_nhds hz)
  have hmf := hdf.mdifferentiableAt.comp z (UpperHalfPlane.mdifferentiable_coe z)
  apply ((finite_inclusion_mdifferentiable (f z)).comp z hmf).congr_of_eventuallyEq
  filter_upwards [UpperHalfPlane.continuous_coe.continuousAt.preimage_mem_nhds
    (isOpen_openTriangle.mem_nhds hz)] with w hw
  let v : positiveHalf := ⟨w, mem_positiveHalf_of_openTriangle hw⟩
  change triangleCoordinate e he (pTriangle v) = ((f ((v : ℍ) : ℂ) : ℂ) : OnePoint ℂ)
  rw [triangleCoordinate_positive, hval]

theorem pullback_mdifferentiableAt_negative (e : positiveHalf ≃ₜ ClosedDisk)
    (he : ∀ z : positiveHalf, (e z : ℂ) ∈ sphere (0 : ℂ) 1 ↔
      (z : ℍ).re = 0 ∨ boundary (z : ℍ))
    {f : ℂ → ℂ} (hval : ∀ z : positiveHalf, f ((z : ℍ) : ℂ) = (e z : ℂ))
    (hf : DifferentiableOn ℂ f openTriangle) {z : ℍ} (hz : (mirror z : ℂ) ∈ openTriangle) :
    MDifferentiableAt IC IC (triangleCoordinate e he ∘ pTriangle) z := by
  let g : ℂ → ℂ := fun w => conj (f (conj (-w)))
  have hd := (hf _ hz).differentiableAt (isOpen_openTriangle.mem_nhds hz)
  rw [coe_mirror] at hd
  have hdf : DifferentiableAt ℂ g (z : ℂ) := by
    have hh := (differentiableAt_conj_conj_iff (x := -(z : ℂ))).mpr hd
    exact hh.comp (z : ℂ) differentiableAt_id.neg
  have hmf := hdf.mdifferentiableAt.comp z (UpperHalfPlane.mdifferentiable_coe z)
  have hc : Continuous (fun w : ℍ => (mirror w : ℂ)) := by
    simp only [coe_mirror]
    exact Complex.continuous_conj.comp UpperHalfPlane.continuous_coe.neg
  apply ((infinity_inclusion_mdifferentiable (g z)).comp z hmf).congr_of_eventuallyEq
  filter_upwards [hc.continuousAt.preimage_mem_nhds (isOpen_openTriangle.mem_nhds hz)] with w hw
  change (mirror w : ℂ) ∈ openTriangle at hw
  have hwR : 0 < (mirror w).re := hw.2.1
  rw [mirror_re] at hwR
  have hneg : w.re < 0 := neg_pos.mp hwR
  let v : positiveHalf := ⟨mirror w, mem_positiveHalf_of_openTriangle hw⟩
  change triangleCoordinate e he (pTriangle w) = infinityChart.symm (g (w : ℂ))
  rw [triangleCoordinate_negative e he hneg v.property, infinityChart_symm_apply]
  change reciprocal ((conj (e v : ℂ) : ℂ) : OnePoint ℂ) = reciprocal (g (w : ℂ) : OnePoint ℂ)
  have hh : g (w : ℂ) = conj (e v : ℂ) := by
    change conj (f (conj (-(w : ℂ)))) = _
    rw [← coe_mirror]
    exact congrArg (starRingEnd ℂ) (hval v)
  rw [hh]

end Bolza.R2TriangleMap.SectorInterior
