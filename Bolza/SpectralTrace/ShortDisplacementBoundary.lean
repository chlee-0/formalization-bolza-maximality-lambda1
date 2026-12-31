/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.SpectralTrace.OrientedTriangleDomainAction
public import Bolza.ThinPartCompactDisplacement
import Bolza.SpectralTrace.OrientedTriangleDomainPolygon
import Bolza.SpectralTrace.BolzaTriangleGeometrySignature
import Bolza.SpectralTrace.TwistedKernel
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.SpectralTrace.ShortDisplacementBoundary

open Set
open scoped UpperHalfPlane MatrixGroups Pointwise
open BolzaTriangleGeometry (orientedFundamentalPolygon)
open BolzaTriangleGeometryNormalizer (orientedGroup)
open BolzaTriangleGeometryMirrors (polygon)
open BolzaTriangleGeometrySignature (double_covers)
open BolzaTriangleGeometryStabilizers (native)
open OrientedTriangleDomainAction OrientedTriangleDomainPolygon
open ThinPartAmbientCharts (action)
open ThinPartUniformizingAction (nativeSL2)
open ThinPartHyperbolicNormalForm (trace)

local instance orientedAction : MulAction orientedGroup ℍ := action orientedGroup
local instance orientedIsometric : IsIsometricSMul orientedGroup ℍ := oriented_isometricSMul
local instance orientedProper : ProperlyDiscontinuousSMul orientedGroup ℍ :=
  oriented_properlyDiscontinuous

private theorem orbit_cover (z : ℍ) :
    ∃ k : orientedGroup, ∃ u ∈ orientedFundamentalPolygon, k • u = z := by
  have hz := mem_univ z
  rw [← double_covers] at hz
  obtain ⟨g, hg⟩ := mem_iUnion.mp hz
  change z ∈ (fun u : ℍ => (g : PSL(2, ℝ)) • u) '' orientedFundamentalPolygon at hg
  obtain ⟨u, hu, he⟩ := hg
  exact ⟨native g, u, hu, (native_smul g u).trans he⟩

private theorem bounded_motions :
    {γ : orientedGroup | ∃ z ∈ orientedFundamentalPolygon, dist z (γ • z) ≤ 1}.Finite := by
  obtain ⟨B, hB⟩ := oriented_bounded UpperHalfPlane.I
  apply (TwistedKernel.finite_motions (Γ := orientedGroup)
    UpperHalfPlane.I UpperHalfPlane.I (B + 1 + B)).subset
  rintro γ ⟨z, hz, hd⟩
  have hmove : dist (γ • z) (γ • UpperHalfPlane.I) ≤ B := by
    rw [dist_smul, dist_comm]
    exact hB z hz
  exact (dist_triangle UpperHalfPlane.I z (γ • UpperHalfPlane.I)).trans
    (by linarith only [dist_triangle z (γ • z) (γ • UpperHalfPlane.I), hd, hmove, hB z hz])

private theorem motion_lower_bound (γ : orientedGroup) (hγ : ∀ z : ℍ, γ • z ≠ z) :
    ∃ ε > 0, ∀ z ∈ orientedFundamentalPolygon, ε ≤ dist z (γ • z) := by
  obtain ⟨_, u, hu, _⟩ := orbit_cover UpperHalfPlane.I
  have hcont : Continuous (fun z : ℍ => dist z (γ • z)) :=
    continuous_id.dist ((γ : ℍ ≃ᵢ ℍ).continuous)
  obtain ⟨v, _, hv⟩ := oriented_isCompact.exists_isMinOn ⟨u, hu⟩ hcont.continuousOn
  refine ⟨dist v (γ • v), dist_pos.mpr (Ne.symm (hγ v)), ?_⟩
  intro z hz
  exact hv hz

private theorem finite_lower_bound (S : Finset orientedGroup) :
    ∃ ε > 0, ∀ γ ∈ S, (∀ z : ℍ, γ • z ≠ z) →
      ∀ z ∈ orientedFundamentalPolygon, ε ≤ dist z (γ • z) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨1, zero_lt_one, by simp⟩
  | @insert γ S hγ ih =>
    obtain ⟨ε, hε, hS⟩ := ih
    by_cases hfix : ∀ z : ℍ, γ • z ≠ z
    · obtain ⟨η, hη, hlocal⟩ := motion_lower_bound γ hfix
      refine ⟨min ε η, lt_min hε hη, ?_⟩
      intro g hg hfree z hz
      rcases Finset.mem_insert.mp hg with rfl | hg
      · exact (min_le_right _ _).trans (hlocal z hz)
      · exact (min_le_left _ _).trans (hS g hg hfree z hz)
    · refine ⟨ε, hε, ?_⟩
      intro g hg hfree z hz
      rcases Finset.mem_insert.mp hg with rfl | hg
      · exact (hfix hfree).elim
      · exact hS g hg hfree z hz

private theorem conjugate_displacement (γ k : orientedGroup) (u : ℍ) :
    dist u ((k⁻¹ * γ * k) • u) = dist (k • u) (γ • (k • u)) := by
  rw [← dist_smul k u ((k⁻¹ * γ * k) • u), ← mul_smul]
  have h : k * (k⁻¹ * γ * k) = γ * k := by group
  rw [h, mul_smul]

private theorem conjugate_no_fixed (γ k : orientedGroup) (hγ : ∀ z : ℍ, γ • z ≠ z) :
    ∀ z : ℍ, (k⁻¹ * γ * k) • z ≠ z := by
  intro z he
  apply hγ (k • z)
  have hd := conjugate_displacement γ k z
  rw [he, dist_self] at hd
  exact (dist_eq_zero.mp hd.symm).symm

/-- The compact chamber and proper discontinuity exclude arbitrarily small motions
among elements without an interior fixed point, even in the presence of elliptic stabilizers. -/
theorem boundary_fixed (g : SL(2, ℝ)) (γ : orientedGroup)
    (hγ : nativeSL2 g = (γ : ℍ ≃ᵢ ℍ)) (htrace : |trace g| = 2) :
    letI := action orientedGroup
    ∃ z : ℍ, γ • z = z := by
  classical
  letI := action orientedGroup
  change ∃ z : ℍ, γ • z = z
  by_contra! hn
  obtain ⟨ε, hε, hmin⟩ := finite_lower_bound bounded_motions.toFinset
  obtain ⟨z, hz⟩ := ThinPartCompactDisplacement.boundary_small g htrace
    (min ε 1) (lt_min hε zero_lt_one)
  rw [hγ] at hz
  change dist z (γ • z) < min ε 1 at hz
  obtain ⟨k, u, hu, rfl⟩ := orbit_cover z
  have hd := conjugate_displacement γ k u
  rw [← hd] at hz
  have hm : k⁻¹ * γ * k ∈ bounded_motions.toFinset :=
    bounded_motions.mem_toFinset.mpr ⟨u, hu, hz.le.trans (min_le_right _ _)⟩
  exact (not_lt_of_ge (hmin _ hm (conjugate_no_fixed γ k hn) u hu))
    (hz.trans_le (min_le_left _ _))

end Bolza.SpectralTrace.ShortDisplacementBoundary
