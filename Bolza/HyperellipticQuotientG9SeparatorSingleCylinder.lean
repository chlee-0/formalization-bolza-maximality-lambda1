/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.CutTopologyCuffCylinder
import all Bolza.PaperSkeleton.BersDraft.CutTopologyCuffCollars
import all Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientSingleCuff
import Bolza.PaperSkeleton.BersDraft.FiniteTraces.Realization
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.HyperellipticQuotientG9SeparatorSingleCylinder

open Set Topology Bolza.PaperSkeleton
open Model Geodesics ClosedGeodesics ClosedGeodesicsAxis ClosedGeodesicsLoops
open Straightening.Carriers Straightening.SimpleGeodesics Straightening.AxisTranslations
open Straightening.Simplicity MetricPants.FermiStrips MetricPants.AxisSeparation
open MetricPants.LiftedSides (projection_open)
open Bolza.PaperSkeleton.BersDraft
open BersDraft.CutTopologyCuffCylinder
open BersDraft.CutTopologyCuffCollars (scale scale_open scale_bound)
open BersDraft.HyperellipticQuotientSingleCuff (disjoint_self_translate)
open BersDraft.FiniteTraces.Realization (path_range_eq_periodic_range)
open Bolza.ThinPartFermi (Plane)
open scoped UpperHalfPlane

variable {X : Surface} {g : X.group}

private theorem single_projected_fibres (a : AxisData X g) (hprim : Primitive g)
    {δ : ℝ} (hsep : ∀ k : X.group, carrier g ≠ carrier (k * g * k⁻¹) →
      ∀ x ∈ carrier g, ∀ y ∈ carrier (k * g * k⁻¹), 2 * δ ≤ dist x y)
    {u v : Plane} (hu : |u.1| < δ) (hv : |v.1| < δ) :
    X.projection (chart a u) = X.projection (chart a v) ↔
      ∃ n : ℤ, v = (u.1, u.2 + (n : ℝ)) := by
  constructor
  · intro h
    obtain ⟨k, hk⟩ := (projection_eq_iff_deck X _ _).mp h
    let f : ℍ ≃ᵢ ℍ := k
    let x := chart a (0, v.2)
    let y := f (chart a (0, u.2))
    have hcar : carrier g = carrier (k * g * k⁻¹) := by
      by_contra hne
      have hx : x ∈ carrier g := (chart_carrier a (0, v.2)).mpr rfl
      have hy : y ∈ carrier (k * g * k⁻¹) := by
        rw [carrier_conj]
        exact mem_image_of_mem f ((chart_carrier a (0, u.2)).mpr rfl)
      have h := hsep k hne x hx y hy
      have hleft : dist x (chart a v) = |v.1| := by
        rw [dist_comm]
        exact radial_distance a v.1 v.2
      have hright : dist (chart a v) y = |u.1| := by
        rw [← hk]
        change dist (f (chart a u)) (f (chart a (0, u.2))) = _
        rw [f.dist_eq]
        exact radial_distance a u.1 u.2
      have htriangle := dist_triangle x (chart a v) y
      rw [hleft, hright] at htriangle
      linarith only [h, htriangle, hu, hv]
    rw [carrier_conj] at hcar
    obtain ⟨n, rfl⟩ := hprim.2 k hcar.symm
    exact ⟨n, (chart a).injective (by rw [chart_add_int]; exact hk.symm)⟩
  · rintro ⟨n, rfl⟩
    rw [chart_add_int, projection_invariant]

private theorem cylinder_of_axis (a : AxisData X g) (hprim : Primitive g) {δ : ℝ} (hδ : 0 < δ)
    (hsep : ∀ k : X.group, carrier g ≠ carrier (k * g * k⁻¹) →
      ∀ x ∈ carrier g, ∀ y ∈ carrier (k * g * k⁻¹), 2 * δ ≤ dist x y) :
    ∃ F : Radial × UnitAddCircle → X.carrier, IsOpenEmbedding F ∧
      ∀ p : Radial × ℝ, F (angularQuotient p) = X.projection (chart a (scale δ p)) := by
  let raw := X.projection ∘ chart a ∘ scale δ
  have hc : Continuous raw :=
    ((projection_continuous X).comp (chart a).continuous).comp
      ((continuous_const.mul (continuous_subtypeVal.comp continuous_fst)).prodMk continuous_snd)
  have ho : IsOpenMap raw :=
    ((projection_open X).comp (chart a).isOpenMap).comp (scale_open hδ)
  apply exists_cylinder_embedding raw hc ho
  intro u v
  change X.projection (chart a (scale δ u)) = X.projection (chart a (scale δ v)) ↔ _
  rw [single_projected_fibres a hprim hsep (scale_bound hδ u) (scale_bound hδ v),
    angularQuotient_eq_iff]
  constructor
  · rintro ⟨n, hn⟩
    have hf : (δ / 2) * v.1.val = (δ / 2) * u.1.val := congrArg Prod.fst hn
    exact ⟨Subtype.ext (mul_left_cancel₀ (half_pos hδ).ne' hf.symm), n, congrArg Prod.snd hn⟩
  · rintro ⟨hu, n, hv⟩
    exact ⟨n, Prod.ext (congrArg (fun t : Radial => (δ / 2) * t.val) hu.symm) hv⟩

private theorem cylinder_core (a : AxisData X g) (δ : ℝ)
    (F : Radial × UnitAddCircle → X.carrier)
    (hF : ∀ p : Radial × ℝ, F (angularQuotient p) = X.projection (chart a (scale δ p))) :
    range (fun θ : UnitAddCircle => F (CutTopologyCuffCylinder.center, θ)) = X.projection '' carrier g := by
  have hc (t : ℝ) : F (CutTopologyCuffCylinder.center, (t : UnitAddCircle)) = X.projection (axisLift a t) := by
    rw [← chart_axis]
    change F (angularQuotient (CutTopologyCuffCylinder.center, t)) = _
    rw [hF]
    change X.projection (chart a (δ / 2 * 0, t)) = X.projection (chart a (0, t))
    rw [mul_zero]
  rw [← axisCarrier_eq_carrier a, axisCarrier]
  apply Subset.antisymm
  · rintro _ ⟨θ, rfl⟩
    obtain ⟨⟨s, t⟩, he⟩ := angularQuotient_surjective (CutTopologyCuffCylinder.center, θ)
    have hs : s = CutTopologyCuffCylinder.center := congrArg Prod.fst he
    subst s
    exact ⟨axisLift a t, mem_range_self t, (hc t).symm.trans (congrArg F he)⟩
  · rintro _ ⟨_, ⟨t, rfl⟩, rfl⟩
    exact ⟨(t : UnitAddCircle), hc t⟩

/-- An actual two-sided Fermi collar for one simple geodesic. Its
existence does not require a disjoint cuff system. -/
theorem exists_single_cuff_cylinder (c : SimpleGeodesic X) :
    ∃ F : Radial × UnitAddCircle → X.carrier, IsOpenEmbedding F ∧
      range (fun θ : UnitAddCircle => F (CutTopologyCuffCylinder.center, θ)) = range c.path := by
  obtain ⟨g, hg, hcross, hrep, hlen⟩ := simpleGeodesic_class X c
  obtain ⟨a⟩ := axisData_nonempty X g hg.1
  obtain ⟨ε, hε, hsep⟩ := @separated_translates X g g a
  let δ := ε / 2
  have hδ : 0 < δ := half_pos hε
  have hseparated : ∀ k : X.group, carrier g ≠ carrier (k * g * k⁻¹) →
      ∀ x ∈ carrier g, ∀ y ∈ carrier (k * g * k⁻¹), 2 * δ ≤ dist x y := by
    intro k hk x hx y hy
    have h := hsep k (disjoint_self_translate hg.1 hcross k hk) x hx y hy
    change 2 * (ε / 2) ≤ dist x y
    linarith only [h]
  obtain ⟨F, hF, hraw⟩ := cylinder_of_axis a hg hδ hseparated
  refine ⟨F, hF, (cylinder_core a δ F hraw).trans ?_⟩
  rw [path_range_eq_periodic_range]
  exact (simpleGeodesic_range_eq_projected_carrier c a hrep hlen).symm

end Bolza.HyperellipticQuotientG9SeparatorSingleCylinder
