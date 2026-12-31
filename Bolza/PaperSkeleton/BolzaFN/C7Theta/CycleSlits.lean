/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BolzaFN.C7Theta.AxisTrace
public import Bolza.PaperSkeleton.BolzaFN.C7Theta.CycleEdges
import Bolza.SpectralTrace.NativeDeckLift
import Mathlib.Tactic.FinCases

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BolzaFN.C7Theta.CycleSlits

open Set
open scoped UpperHalfPlane
open Reference (surface)
open Geodesics (SimpleGeodesic)
open R2TriangleMap.TauCetiBolzaWitness (bolzaWitness)
open GeneratorTransport (Generator)
open SpectralTrace.BolzaTriangleGeometryNormalizer (orientedGroup)
open SpectralTrace.BolzaTriangleGeometryQuotient (deckProjection octagonDeck)
open SpectralTrace.BolzaTriangleGeometryDeckAction (curveDeckAction)
open SpectralTrace.NativeDeckLift (exists_native_lifts)
open BranchMarks (quotientMap)
open Octagon (comparison project project_move)
open AxisSymmetry (axisPath)
open WPNativeBolzaEvaluation (systole)
open Matching (edge)
open CycleEdges (cycle cycle_edge)

private theorem exists_cycle_lift :
    ∃ k : orientedGroup, ∀ z : ℍ,
      project ((k : ℍ ≃ᵢ ℍ) z) = Generator.cycle.homeomorph (project z) := by
  obtain ⟨lift, _, hlift, _, _⟩ := exists_native_lifts comparison
  obtain ⟨k, hk⟩ := QuotientGroup.mk'_surjective octagonDeck (lift .cycle)
  refine ⟨k, fun z => (project_move k z).trans ?_⟩
  have he : deckProjection k = lift .cycle := hk
  exact congrArg (fun F : GluedCurve.Space ≃ₜ GluedCurve.Space => F (project z))
    ((congrArg (curveDeckAction comparison) he).trans (hlift .cycle))

def slit (g : orientedGroup) : Set SphereMarking.Sphere :=
  (quotientMap ∘ axisPath g) '' Icc 0 (systole / 2)

private theorem slit_cycle (g k : orientedGroup)
    (hk : ∀ z : ℍ, project ((k : ℍ ≃ᵢ ℍ) z) = Generator.cycle.homeomorph (project z)) :
    slit (k * g) = cycle '' slit g := by
  unfold slit
  rw [image_image]
  refine image_congr fun t _ => ?_
  have hm : axisPath (k * g) t = Generator.cycle.homeomorph (axisPath g t) :=
    hk ((g : ℍ ≃ᵢ ℍ) (AxisGeometry.axisLine t))
  exact (congrArg quotientMap hm).trans (SphereGeneratorAction.actual_action .cycle (axisPath g t))

/-- Once one half-axis has been identified with edge 01, the explicit
three-cycle gives all three required traces on the same fixed model. -/
theorem matching_of_base_slit (g : orientedGroup) (hg : slit g = edge 0) :
    ∃ G : Fin 3 → orientedGroup, ∀ i, slit (G i) = edge i := by
  obtain ⟨k, hk⟩ := exists_cycle_lift
  have h1 : slit (k * g) = edge 1 :=
    (slit_cycle g k hk).trans ((congrArg (fun S => cycle '' S) hg).trans (cycle_edge 0))
  have h2 : slit (k * (k * g)) = edge 2 :=
    (slit_cycle (k * g) k hk).trans ((congrArg (fun S => cycle '' S) h1).trans (cycle_edge 1))
  refine ⟨![g, k * g, k * (k * g)], fun i => ?_⟩
  fin_cases i
  · exact hg
  · exact h1
  · exact h2

theorem cuffs_of_base_slit (g : orientedGroup) (hg : slit g = edge 0) :
    ∃ c : Fin 3 → SimpleGeodesic (surface bolzaWitness),
      (∀ i, (c i).length = systole) ∧
      ∀ i, range (c i).path = quotientMap ⁻¹' edge i := by
  obtain ⟨G, hG⟩ := matching_of_base_slit g hg
  let C (i : Fin 3) := Classical.choose (AxisTrace.exists_axis_slit_cuff (G i))
  have hc (i : Fin 3) := Classical.choose_spec (AxisTrace.exists_axis_slit_cuff (G i))
  exact ⟨C, fun i => (hc i).1, fun i =>
    (hc i).2.trans (congrArg (fun S => quotientMap ⁻¹' S) (hG i))⟩

end Bolza.PaperSkeleton.BolzaFN.C7Theta.CycleSlits
