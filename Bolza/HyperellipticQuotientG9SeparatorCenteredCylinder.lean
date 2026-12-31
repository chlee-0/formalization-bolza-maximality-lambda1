/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.HyperellipticQuotientG9SeparatorSingleCylinder
public import Bolza.HyperellipticQuotientG9SeparatorSignedCayley
import all Bolza.HyperellipticQuotientG9SeparatorSingleCylinder
import all Bolza.PaperSkeleton.BersDraft.CutTopologyCuffCollars
import all Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientSingleCuff
import Bolza.PaperSkeleton.BersDraft.FiniteTraces.Realization
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.HyperellipticQuotientG9SeparatorCenteredCylinder

open Set Topology Bolza.PaperSkeleton
open Model Geodesics ClosedGeodesics ClosedGeodesicsAxis ClosedGeodesicsLoops
open Straightening.Carriers Straightening.SimpleGeodesics Straightening.Simplicity
open MetricPants.FermiStrips MetricPants.AxisSeparation ThinPartUniformizingAction
open Bolza.PaperSkeleton.BersDraft.CutTopologyCuffCylinder
open Bolza.PaperSkeleton.BersDraft.CutTopologyCuffCollars (scale)
open Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientSingleCuff (disjoint_self_translate)
open Bolza.PaperSkeleton.BersDraft.FiniteTraces.Realization (path_range_eq_periodic_range)
open HyperellipticQuotientG9SeparatorSignedCayley
open HyperellipticQuotientG9SeparatorSingleCylinder (cylinder_of_axis cylinder_core)
open scoped UpperHalfPlane MatrixGroups

variable {X : Surface}

/-- An embedded surface collar and the particular lift through a
specified point of its core. The radial coordinate is recorded on that lift. -/
structure CenteredCylinder (c : SimpleGeodesic X) (z : ℍ) where
  frame : SL(2, ℝ)
  width : ℝ
  positive : 0 < width
  map : Radial × UnitAddCircle → X.carrier
  embedded : IsOpenEmbedding map
  core : range (fun θ : UnitAddCircle =>
    map (Bolza.PaperSkeleton.BersDraft.CutTopologyCuffCylinder.center, θ)) = range c.path
  axis : z ∈ nativeSL2 frame '' vertical
  axis_trace : X.projection '' (nativeSL2 frame '' vertical) = range c.path
  lift : ∀ w : ℍ, |ThinPartFermi.radius ((nativeSL2 frame).symm w)| < width →
    ∃ p : Radial × UnitAddCircle, map p = X.projection w ∧
      (width / 2) * p.1.val = ThinPartFermi.radius ((nativeSL2 frame).symm w)

private theorem frame_image_eq {g : X.group} (a : AxisData X g) :
    nativeSL2 a.matrix '' vertical = carrier g := by
  ext w
  rw [← axisCarrier_eq_carrier a, mem_axisCarrier_iff]
  constructor
  · rintro ⟨p, hp, rfl⟩
    rw [(nativeSL2 a.matrix).symm_apply_apply]
    exact hp
  · intro h
    exact ⟨(nativeSL2 a.matrix).symm w, h, (nativeSL2 a.matrix).apply_symm_apply w⟩

private theorem collar_chart_lift {g : X.group} (a : AxisData X g) (j : X.group)
    (J : SL(2, ℝ)) (hJ : nativeSL2 J = (j : ℍ ≃ᵢ ℍ)) {δ : ℝ} (hδ : 0 < δ)
    (F : Radial × UnitAddCircle → X.carrier)
    (hF : ∀ u : Radial × ℝ, F (angularQuotient u) = X.projection (chart a (scale δ u)))
    (w : ℍ) (hw : |ThinPartFermi.radius ((nativeSL2 (J * a.matrix)).symm w)| < δ) :
    ∃ p : Radial × UnitAddCircle, F p = X.projection w ∧
      (δ / 2) * p.1.val = ThinPartFermi.radius ((nativeSL2 (J * a.matrix)).symm w) := by
  let e : ℍ ≃ᵢ ℍ := j
  let q := (chart a).symm (e.symm w)
  have hr : q.1 = ThinPartFermi.radius ((nativeSL2 (J * a.matrix)).symm w) := by
    change ThinPartFermi.radius ((nativeSL2 a.matrix).symm (e.symm w)) = _
    rw [map_mul, hJ] <;> rfl
  have hs : |q.1 / (δ / 2)| < 2 := by
    rw [abs_div, abs_of_pos (half_pos hδ), div_lt_iff₀ (half_pos hδ), hr]
    linarith only [hw]
  let p : Radial × ℝ := (⟨q.1 / (δ / 2), abs_lt.mp hs⟩, q.2)
  have hscale : scale δ p = q := by
    apply Prod.ext
    · change (δ / 2) * (q.1 / (δ / 2)) = q.1
      field_simp [(half_pos hδ).ne']
    · rfl
  refine ⟨angularQuotient p, ?_, ?_⟩
  · rw [hF, hscale, (chart a).apply_symm_apply]
    have he : X.projection (e (e.symm w)) = X.projection (e.symm w) :=
      projection_invariant X j (e.symm w)
    rw [e.apply_symm_apply] at he
    exact he.symm
  · exact (congrArg Prod.fst hscale).trans hr

/-- Choose the collar and then lift its whole radial coordinate at the
specified lift of a point on the geodesic. -/
theorem exists_centered_cylinder (c : SimpleGeodesic X) (z : ℍ)
    (hz : X.projection z ∈ range c.path) : Nonempty (CenteredCylinder c z) := by
  obtain ⟨g, hg, hcross, hrep, hlen⟩ := simpleGeodesic_class X c
  obtain ⟨a⟩ := axisData_nonempty X g hg.1
  obtain ⟨ε, hε, hsep⟩ := @separated_translates X g g a
  let δ := ε / 2
  have hδ : 0 < δ := half_pos hε
  have hsep' : ∀ k : X.group, carrier g ≠ carrier (k * g * k⁻¹) →
      ∀ x ∈ carrier g, ∀ y ∈ carrier (k * g * k⁻¹), 2 * δ ≤ dist x y := by
    intro k hk x hx y hy
    have h := hsep k (disjoint_self_translate hg.1 hcross k hk) x hx y hy
    change 2 * (ε / 2) ≤ dist x y
    linarith only [h]
  have hcore : X.projection '' carrier g = range c.path := by
    rw [path_range_eq_periodic_range]
    exact (simpleGeodesic_range_eq_projected_carrier c a hrep hlen).symm
  have hm : X.projection z ∈ X.projection '' carrier g := hcore.symm ▸ hz
  obtain ⟨w, hw, he⟩ := hm
  obtain ⟨j, hj⟩ := (projection_eq_iff_deck X w z).mp he
  obtain ⟨J, hJ⟩ := X.orientation j
  let e : ℍ ≃ᵢ ℍ := j
  have hf : nativeSL2 (J * a.matrix) '' vertical = e '' carrier g := by
    rw [map_mul, hJ, ← frame_image_eq a, Set.image_image] <;> rfl
  have hz' : z ∈ nativeSL2 (J * a.matrix) '' vertical := by
    rw [hf]
    exact ⟨w, hw, hj⟩
  have hproj : X.projection '' (nativeSL2 (J * a.matrix) '' vertical) = range c.path := by
    rw [hf, Set.image_image, ← hcore]
    exact congrArg (fun f : ℍ → X.carrier => f '' carrier g)
      (funext (projection_invariant X j))
  obtain ⟨F, hF, hraw⟩ := cylinder_of_axis a hg hδ hsep'
  exact ⟨⟨J * a.matrix, δ, hδ, F, hF, (cylinder_core a δ F hraw).trans hcore,
    hz', hproj, collar_chart_lift a j J hJ hδ F hraw⟩⟩

end Bolza.HyperellipticQuotientG9SeparatorCenteredCylinder
