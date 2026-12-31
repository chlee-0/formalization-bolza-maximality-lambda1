/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.R2TriangleMap.TauCetiDiscEmbedding
public import TauCeti.Topology.JordanCurve.Basic

/-! The actual triangle is a Jordan domain for the Carathéodory construction. -/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace Bolza.R2TriangleMap.TauCetiJordanDomain

open Metric Set Topology
open scoped UpperHalfPlane
open Bolza.R2TriangleMap.HalfSector
open Bolza.R2TriangleMap.TauCetiDiscEmbedding
open Bolza.R2TriangleMap.PlanarDomain

theorem isConnected_openTriangle : IsConnected openTriangle :=
  isSimplyConnected_openTriangle.isPathConnected.isConnected

theorem isBounded_openTriangle : Bornology.IsBounded openTriangle := by
  apply isCompact_range_discEmbedding.isBounded.subset
  rw [← closure_openTriangle_eq_range_discEmbedding]
  exact subset_closure

/-- The boundary parametrization uses only the topological closed-disc model. -/
def boundaryParam (w : sphere (0 : ℂ) 1) : ℂ :=
  discEmbedding ⟨(w : ℂ), sphere_subset_closedBall w.property⟩

theorem continuous_boundaryParam : Continuous boundaryParam := by
  have hc : Continuous (fun w : sphere (0 : ℂ) 1 =>
      (⟨(w : ℂ), sphere_subset_closedBall w.property⟩ : ClosedDisk)) :=
    continuous_subtypeVal.subtype_mk fun w => sphere_subset_closedBall w.property
  exact continuous_discEmbedding.comp hc

theorem injective_boundaryParam : Function.Injective boundaryParam := by
  intro x y h
  change discEmbedding ⟨(x : ℂ), sphere_subset_closedBall x.property⟩ =
    discEmbedding ⟨(y : ℂ), sphere_subset_closedBall y.property⟩ at h
  apply Subtype.ext
  exact congrArg (fun w : ClosedDisk => (w : ℂ)) (injective_discEmbedding h)

/-- R2TC-J1. The disc embedding identifies the boundary circle with the
closure of the triangle minus its open interior. -/
theorem range_boundaryParam : range boundaryParam = frontier openTriangle := by
  rw [frontier, isOpen_openTriangle.interior_eq]
  ext z
  constructor
  · rintro ⟨w, rfl⟩
    let v : ClosedDisk := ⟨(w : ℂ), sphere_subset_closedBall w.property⟩
    change discEmbedding v ∈ closure openTriangle \ openTriangle
    refine ⟨?_, ?_⟩
    · rw [closure_openTriangle_eq_range_discEmbedding]
      exact mem_range_self v
    · exact fun hz => (closedDisk_sphere_iff_not_ball v).mp w.property
        ((mem_openTriangle_discEmbedding_iff v).mp hz)
  · intro hz
    have hcl := hz.1
    rw [closure_openTriangle_eq_range_discEmbedding] at hcl
    obtain ⟨w, hw⟩ := hcl
    have hball : (w : ℂ) ∉ ball (0 : ℂ) 1 := fun h =>
      hz.2 (hw ▸ (mem_openTriangle_discEmbedding_iff w).mpr h)
    have hsphere := (closedDisk_sphere_iff_not_ball w).mpr hball
    refine ⟨⟨(w : ℂ), hsphere⟩, ?_⟩
    change discEmbedding ⟨(w : ℂ), sphere_subset_closedBall hsphere⟩ = z
    have he : (⟨(w : ℂ), sphere_subset_closedBall hsphere⟩ : ClosedDisk) = w :=
      Subtype.ext rfl
    rw [he, hw]

theorem isJordanCurve_frontier_openTriangle :
    TauCeti.IsJordanCurve (frontier openTriangle) := by
  rw [← range_boundaryParam]
  exact (TauCeti.sphereCircleHomeomorph (0 : ℂ) one_pos).isJordanCurve_range
    continuous_boundaryParam injective_boundaryParam

/-- Identify the closed triangle with its image in the original complex coordinate. -/
def closureHomeomorph : positiveHalf ≃ₜ closure openTriangle :=
  isEmbedding_ambient.toHomeomorph.trans
    (Homeomorph.setCongr closure_openTriangle_eq_range_ambient.symm)

@[simp] theorem coe_closureHomeomorph (p : positiveHalf) :
    (closureHomeomorph p : ℂ) = ((p : ℍ) : ℂ) := rfl

end Bolza.R2TriangleMap.TauCetiJordanDomain
