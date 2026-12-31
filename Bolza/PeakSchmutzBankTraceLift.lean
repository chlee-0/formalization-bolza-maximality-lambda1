/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PeakDuplicate.SeparatorWall
import Bolza.PeakTraceLemmasExitWalls
import Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientWindingSlideRay
import Mathlib.Tactic.Group

noncomputable section
set_option autoImplicit false

namespace Bolza.PeakSchmutzBankTraceLift

open Set Bolza.HyperbolicPolygons.Lines
open Bolza.PaperSkeleton.Model Bolza.PaperSkeleton.Geodesics Bolza.PaperSkeleton.ClosedGeodesics
open Bolza.PaperSkeleton.Straightening.Carriers Bolza.PaperSkeleton.Straightening.SimpleGeodesics
open Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientWindingSlideRay (axis_is_lorentz_line)
open Bolza.PeakDuplicate.SeparatorWall (projection_mem_iff_translate carrier_eq_of_subset)
open Bolza.PeakTraceLemmasExitWalls (separator_lift_of_connected_line)
open scoped UpperHalfPlane

private theorem conjugate_ne_one {X : Surface} (g k : X.group) (hg : g ≠ 1) :
    k * g * k⁻¹ ≠ 1 := by
  intro he
  apply hg
  calc
    g = k⁻¹ * (k * g * k⁻¹) * k := by group
    _ = 1 := by rw [he]; group

/-- A path in the cuff preimage that starts on the marked bank remains
on that bank. The bank may have arbitrary Lorentz normal orientation. -/
theorem stays_on_bank {X : GenusTwo} (c : SimpleGeodesic X.val)
    (L : GeodesicLine) (hL : ∀ z ∈ L.carrier, X.val.projection z ∈ range c.path)
    (G : ℝ → ℍ) (hG : Continuous G)
    (hπ : ∀ t, X.val.projection (G t) ∈ range c.path)
    {t₀ : ℝ} (hstart : G t₀ ∈ L.carrier) :
    ∀ t, G t ∈ L.carrier := by
  obtain ⟨g, hg, _, hrep, hlen⟩ := simpleGeodesic_class X.val c
  obtain ⟨A⟩ := axisData_nonempty X.val g hg.1
  obtain ⟨k, hk⟩ :=
    (projection_mem_iff_translate c A hrep hlen (G t₀)).mp (hπ t₀)
  obtain ⟨D⟩ := axisData_nonempty X.val _ (conjugate_ne_one g k hg.1)
  obtain ⟨M, hM⟩ := axis_is_lorentz_line D
  have hsub : L.carrier ⊆ M.carrier := by
    obtain ⟨F, hF, _, hFtrace, _⟩ := geodesicLine_parametrization L
    have hx : G t₀ ∈ range F := hFtrace.symm ▸ hstart
    obtain ⟨a, ha⟩ := hx
    have hFa : F a ∈ carrier (k * g * k⁻¹) := ha.symm ▸ hk
    have hproj (u : ℝ) : X.val.projection (F u) ∈ range c.path :=
      hL _ (hFtrace ▸ mem_range_self u)
    have hall := separator_lift_of_connected_line c hrep hlen k F hF.continuous hproj hFa
    intro z hz
    obtain ⟨u, rfl⟩ := (show z ∈ range F from hFtrace.symm ▸ hz)
    exact hM.symm ▸ hall u
  have he := carrier_eq_of_subset L M hsub
  intro t
  rw [he, hM]
  exact separator_lift_of_connected_line c hrep hlen k G hG hπ hk t

end Bolza.PeakSchmutzBankTraceLift
