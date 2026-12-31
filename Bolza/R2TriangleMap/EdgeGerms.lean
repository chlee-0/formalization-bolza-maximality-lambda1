/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.R2TriangleMap.EdgeChart
public import Bolza.R2TriangleMap.CircleSides
public import Bolza.R2TriangleMap.PairedEdges
public import Bolza.R2TriangleMap.SeamFlattening
public import Bolza.R2TriangleMap.SectorCases
import Bolza.R2EOctagonBelyiSide.OctagonComplex

/-! Morera gluing of the reflected germs across each of the three open edges. -/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace Bolza.R2TriangleMap.EdgeGerms

open Filter Metric Set Topology
open scoped ContDiff Manifold UpperHalfPlane
open Bolza.R2AOctagonGenerators.MatrixBase (R H u)
open Bolza.R2EOctagonBelyiSide.Action (pTriangle r h triangleGroup)
open Bolza.R2EOctagonBelyiSide.CompactBisectors (u_pos)
open Bolza.R2EOctagonBelyiSide.OctagonComplex (matrix_action_analytic)
open Bolza.R2EOctagonBelyiSide.SectorMirrorGluing (boundary)
open Bolza.R2EOctagonBelyiSide.SectorReflection (mirror)
open Bolza.R2TriangleMap.CircleSides
open Bolza.R2TriangleMap.EdgeChart
open Bolza.R2TriangleMap.HalfSector (positiveHalf ClosedDisk)
open Bolza.R2TriangleMap.PairedEdges
open Bolza.R2TriangleMap.PlanarDomain (openTriangle)
open Bolza.R2TriangleMap.SeamFlattening
open Bolza.R2TriangleMap.SectorCases (OnAxis OnRadial OnOuter)
open Bolza.R2TriangleMap.SectorInterior
open Bolza.ThinPartEmbeddedCollar (ambientProjection_eq_iff)

local notation "IC" => 𝓘(ℂ)

variable {e : positiveHalf ≃ₜ ClosedDisk}
  {he : ∀ z : positiveHalf, (e z : ℂ) ∈ sphere (0 : ℂ) 1 ↔
    (z : ℍ).re = 0 ∨ boundary (z : ℍ)}
  {f : ℂ → ℂ}

private theorem pullback_of_pairing (g : triangleGroup)
    (hg : MDifferentiable IC IC (g : ℍ ≃ᵢ ℍ)) {w : ℍ}
    (hd : MDifferentiableAt IC IC (pullback e he) ((g : ℍ ≃ᵢ ℍ) w)) :
    MDifferentiableAt IC IC (pullback e he) w := by
  apply (hd.comp w (hg w)).congr_of_eventuallyEq
  refine Eventually.of_forall fun v => ?_
  have heq : pTriangle v = pTriangle ((g : ℍ ≃ᵢ ℍ) v) :=
    (ambientProjection_eq_iff triangleGroup _ _).mpr ⟨g, rfl⟩
  exact congrArg (triangleCoordinate e he) heq

private theorem complex_ne_real (w : ℍ) (l : ℝ) : (w : ℂ) ≠ (l : ℂ) := by
  intro he
  have hi : w.im = 0 := by
    simpa only [UpperHalfPlane.coe_im, Complex.ofReal_im] using congrArg Complex.im he
  exact w.im_pos.ne' hi

theorem pullback_axis (z : positiveHalf) (hz : OnAxis z)
    (hval : ∀ w : positiveHalf, f ((w : ℍ) : ℂ) = (e w : ℂ))
    (hf : DifferentiableOn ℂ f openTriangle) :
    MDifferentiableAt IC IC (pullback e he) z := by
  apply pullback_of_finitePullback (e := e) (he := he) z
  apply differentiableAt_across_vertical
  apply finitePullback_germ (e := e) (he := he) (seam := fun v => v.re = 0) z
  filter_upwards [eventually_axis hz.1 hz.2.1 hz.2.2] with w hw hn
  rcases hw hn with hp | hm
  · exact pullback_mdifferentiableAt_positive e he hval hf hp
  · exact pullback_mdifferentiableAt_negative e he hval hf hm

theorem pullback_radial (z : positiveHalf) (hz : OnRadial z)
    (hval : ∀ w : positiveHalf, f ((w : ℍ) : ℂ) = (e w : ℂ))
    (hf : DifferentiableOn ℂ f openTriangle) :
    MDifferentiableAt IC IC (pullback e he) z := by
  have hr : MDifferentiable IC IC (r : ℍ ≃ᵢ ℍ) :=
    (matrix_action_analytic R).mdifferentiable (by simp)
  apply pullback_of_finitePullback (e := e) (he := he) z
  apply differentiableAt_across_circle (complex_ne_real (z : ℍ) radialEndpoint) radialRadius_pos.ne'
  apply finitePullback_germ (e := e) (he := he) (seam := fun v =>
    Complex.normSq (v - (radialEndpoint : ℂ)) = (2 * radialRadius) * (v.re - radialEndpoint)) z
  filter_upwards [eventually_radial hz.1 hz.2.1 hz.2.2] with w hw hn
  rcases hw (fun he => hn (radial_circle he)) with hp | hm
  · exact pullback_mdifferentiableAt_positive e he hval hf hp
  · exact pullback_of_pairing (he := he) r hr (pullback_mdifferentiableAt_negative e he hval hf hm)

theorem pullback_outer (z : positiveHalf) (hz : OnOuter z)
    (hval : ∀ w : positiveHalf, f ((w : ℍ) : ℂ) = (e w : ℂ))
    (hf : DifferentiableOn ℂ f openTriangle) :
    MDifferentiableAt IC IC (pullback e he) z := by
  have hh : MDifferentiable IC IC (h : ℍ ≃ᵢ ℍ) :=
    (matrix_action_analytic H).mdifferentiable (by simp)
  apply pullback_of_finitePullback (e := e) (he := he) z
  apply differentiableAt_across_circle (complex_ne_real (z : ℍ) (-u)) u_pos.ne'
  apply finitePullback_germ (e := e) (he := he) (seam := fun v =>
    Complex.normSq (v - ((-u : ℝ) : ℂ)) = (2 * u) * (v.re - (-u))) z
  filter_upwards [eventually_outer hz.1 hz.2.1 hz.2.2] with w hw hn
  rcases hw (fun he => hn (outer_circle he)) with hp | hm
  · exact pullback_mdifferentiableAt_positive e he hval hf hp
  · exact pullback_of_pairing (he := he) h hh (pullback_mdifferentiableAt_negative e he hval hf hm)

end Bolza.R2TriangleMap.EdgeGerms
