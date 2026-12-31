/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.R2TriangleMap.TauCetiJordanDomain
public import Bolza.R2TriangleMap.TauCetiDiscInverse
public import Bolza.R2TriangleMap.PlanarInput
import TauCeti.Analysis.Complex.Conformal.Jordan.Approach

/-! Apply the Carathéodory construction to the actual Bolza triangle. -/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace Bolza.R2TriangleMap.TauCetiClosedDisc

open Metric Set
open scoped UpperHalfPlane
open Bolza.R2EOctagonBelyiSide.SectorMirrorGluing (boundary)
open Bolza.R2TriangleMap.HalfSector
open Bolza.R2TriangleMap.TauCetiDiscEmbedding (closedDisk_sphere_iff_not_ball)
open Bolza.R2TriangleMap.TauCetiDiscInverse
open Bolza.R2TriangleMap.PlanarDomain (openTriangle)

/-- Invert TauCeti's closure homeomorphism and compose with the ambient triangle
identification supplied by the topology companion. -/
def coordinate (h : ClosedDisk ≃ₜ closure openTriangle) :
    positiveHalf ≃ₜ ClosedDisk :=
  TauCetiJordanDomain.closureHomeomorph.trans h.symm

theorem closedDiscInverse_ambient_eq_coordinate {g : ℂ → ℂ}
    (h : ClosedDisk ≃ₜ closure openTriangle)
    (hval : ∀ z : ClosedDisk, (h z : ℂ) = g z)
    (p : positiveHalf) :
    closedDiscInverse g ((p : ℍ) : ℂ) = (coordinate h p : ℂ) := by
  change closedDiscInverse g ((p : ℍ) : ℂ) =
    (h.symm (TauCetiJordanDomain.closureHomeomorph p) : ℂ)
  simpa only [TauCetiJordanDomain.coe_closureHomeomorph] using
    closedDiscInverse_eq_homeomorph_symm h hval
      (TauCetiJordanDomain.closureHomeomorph p)

theorem coordinate_mem_ball_iff {g : ℂ → ℂ}
    (hgbij : BijOn g (ball (0 : ℂ) 1) openTriangle)
    (h : ClosedDisk ≃ₜ closure openTriangle)
    (hval : ∀ z : ClosedDisk, (h z : ℂ) = g z)
    (p : positiveHalf) :
    (coordinate h p : ℂ) ∈ ball (0 : ℂ) 1 ↔ ((p : ℍ) : ℂ) ∈ openTriangle := by
  change (h.symm (TauCetiJordanDomain.closureHomeomorph p) : ℂ) ∈
    ball (0 : ℂ) 1 ↔ ((p : ℍ) : ℂ) ∈ openTriangle
  simpa only [TauCetiJordanDomain.coe_closureHomeomorph] using
    homeomorph_symm_mem_ball_iff hgbij h hval
      (TauCetiJordanDomain.closureHomeomorph p)

/-- Compare interior membership with the existing topological disc coordinate.
This preserves exactly the boundary predicate required by PlanarInput. -/
theorem coordinate_circle_iff {g : ℂ → ℂ}
    (hgbij : BijOn g (ball (0 : ℂ) 1) openTriangle)
    (h : ClosedDisk ≃ₜ closure openTriangle)
    (hval : ∀ z : ClosedDisk, (h z : ℂ) = g z)
    (p : positiveHalf) :
    (coordinate h p : ℂ) ∈ sphere (0 : ℂ) 1 ↔
      (p : ℍ).re = 0 ∨ boundary (p : ℍ) := by
  calc
    (coordinate h p : ℂ) ∈ sphere (0 : ℂ) 1 ↔
        ¬ ((p : ℍ) : ℂ) ∈ openTriangle := by
      rw [closedDisk_sphere_iff_not_ball, coordinate_mem_ball_iff hgbij h hval]
    _ ↔ (positiveDiskHomeomorph p : ℂ) ∈ sphere (0 : ℂ) 1 := by
      rw [PlanarDomain.mem_openTriangle_iff, closedDisk_sphere_iff_not_ball]
    _ ↔ (p : ℍ).re = 0 ∨ boundary (p : ℍ) :=
      positiveDiskHomeomorph_circle_iff p

/-- The closed triangle coordinate from the Jordan-domain Riemann map. -/
theorem hasClosedDiscCoordinate : PlanarInput.HasClosedDiscCoordinate := by
  obtain ⟨g, _hgc, hgd, hgbij, h, hval⟩ :=
    TauCeti.exists_homeomorph_closedBall_closure_of_isJordanCurve_frontier
      PlanarDomain.isOpen_openTriangle
      TauCetiJordanDomain.isConnected_openTriangle
      TauCetiJordanDomain.isBounded_openTriangle
      TauCetiJordanDomain.isJordanCurve_frontier_openTriangle
  refine ⟨coordinate h, closedDiscInverse g, ?_, ?_, ?_⟩
  · exact closedDiscInverse_ambient_eq_coordinate h hval
  · exact coordinate_circle_iff hgbij h hval
  · exact differentiableOn_closedDiscInverse hgd hgbij
      (injOn_closedBall_of_homeomorph h hval)

end Bolza.R2TriangleMap.TauCetiClosedDisc
