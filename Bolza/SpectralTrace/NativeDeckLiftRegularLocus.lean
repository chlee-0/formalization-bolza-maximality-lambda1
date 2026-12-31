/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.SpectralTrace.BolzaTriangleGeometryInvariantDegree
public import Bolza.ThinPartNativeMinimum
public import Bolza.R2FMetricTransport
public import Bolza.R2EOctagonBelyiSide.NormalizedMap
import Mathlib.Topology.Algebra.Module.Cardinality
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.NormNum

/-! Density and connectedness of the ordinary locus of the actual invariant. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.SpectralTrace.NativeDeckLiftRegularLocus

open Set Topology Polynomial GluedCurve
open scoped UpperHalfPlane
open BranchProjection (branch branch_first)
open R2EOctagonBelyiSide.NormalizedMap (Normalization octagonQuotient branchValues)
open R2FMetricTransport (geometry)
open R2FMetricTransport.Base (BiholomorphicComparison projection_complex projection_surjective)
open BolzaTriangleGeometryInvariant
open BolzaTriangleGeometryInvariantDegree
open BolzaTriangleGeometryInvariantRoots (fiberPolynomial fiberPolynomial_degree denominator)
open ThinPartOctahedralRamification (D)
open ThinPartVertexDensityFactor (E)

def ordinaryLocus : Set Space := curveInvariant ⁻¹' branchValuesᶜ

theorem exceptional_branch_coordinates_countable :
    {z : ℂ | sphereInvariant (z : OnePoint ℂ) ∈ branchValues}.Countable := by
  have hpoly (t : ℂ) : fiberPolynomial t ≠ 0 := by
    intro h
    have hd := fiberPolynomial_degree t
    rw [h, natDegree_zero] at hd
    norm_num at hd
  have hp (t : ℂ) : {z : ℂ | sphereInvariant (z : OnePoint ℂ) = (t : OnePoint ℂ)}.Finite :=
    (finite_setOfPred_isRoot (hpoly t)).subset fun z hz => (sphereInvariant_fiber_iff t z).mp hz
  have hden : denominator ≠ 0 := by
    intro h
    have he := congrArg (fun p : ℂ[X] => p.eval 2) h
    norm_num [denominator] at he
  have hi : {z : ℂ | sphereInvariant (z : OnePoint ℂ) = OnePoint.infty}.Finite := by
    apply (finite_setOfPred_isRoot hden).subset
    intro z hz
    have hD : D z = 0 := by
      by_contra hn
      exact OnePoint.coe_ne_infty _ ((sphereInvariant_at_finite hn).symm.trans hz)
    change denominator.eval z = 0
    simpa [denominator, D, E] using hD
  exact ((hp 0).union ((hp 1).union hi)).countable

theorem exceptional_points_countable : ordinaryLocusᶜ.Countable := by
  let S : Set ℂ := {z | sphereInvariant (z : OnePoint ℂ) ∈ branchValues}
  letI : Countable S := exceptional_branch_coordinates_countable.to_subtype
  apply ((countable_singleton infinity).union
    (countable_range (fun zb : S × Bool => selectPoint zb.1.val zb.2))).mono
  intro p hp
  rcases point_cases p with ⟨a, rfl⟩ | rfl
  · apply Or.inr
    have ha : curveInvariant (inclusion false a) ∈ branchValues := by
      simpa only [ordinaryLocus, mem_compl_iff, mem_preimage, not_not] using hp
    have hx : a.val.1 ∈ S := by
      change sphereInvariant (a.val.1 : OnePoint ℂ) ∈ branchValues
      rwa [curveInvariant_finite] at ha
    have he : branch (selectPoint a.val.1 false) = branch (inclusion false a) :=
      (selectPoint_branch a.val.1 false).trans (branch_first a).symm
    rcases (branch_eq_iff_orbit _ _).mp he with h | h
    · exact ⟨⟨⟨a.val.1, hx⟩, false⟩, h.symm⟩
    · exact ⟨⟨⟨a.val.1, hx⟩, true⟩, by simpa [selectPoint] using h.symm⟩
  · exact Or.inl rfl

theorem projection_fiber_countable {N : Normalization}
    (B : BiholomorphicComparison (octagonQuotient N)) (p : Space) :
    ((geometry B).projection ⁻¹' {p}).Countable := by
  let G := geometry B
  obtain ⟨z, rfl⟩ := projection_surjective B p
  let S (n : ℕ) : Set G.group := {g | dist z ((g : ℍ ≃ᵢ ℍ) z) ≤ n}
  have hS (n : ℕ) : (S n).Finite := ThinPartNativeMinimum.orbit_finite G.group G.disjoint z n
  apply (countable_iUnion fun n =>
    ((hS n).image (fun g : G.group => (g : ℍ ≃ᵢ ℍ) z)).countable).mono
  intro w hw
  have h : G.projection z = G.projection w := (mem_singleton_iff.mp hw).symm
  have he : ThinPartEmbeddedCollar.ambientProjection G.group z =
      ThinPartEmbeddedCollar.ambientProjection G.group w :=
    G.quotient.injective ((G.projection_eq z).trans (h.trans (G.projection_eq w).symm))
  obtain ⟨g, hg⟩ := (ThinPartEmbeddedCollar.ambientProjection_eq_iff G.group z w).mp he
  obtain ⟨n, hn⟩ := exists_nat_ge (dist z ((g : ℍ ≃ᵢ ℍ) z))
  exact mem_iUnion.mpr ⟨n, g, hn, hg⟩

theorem ordinaryLocus_preconnected_dense {N : Normalization}
    (B : BiholomorphicComparison (octagonQuotient N)) :
    IsPreconnected ordinaryLocus ∧ Dense ordinaryLocus := by
  let F := (geometry B).projection ∘ ThinPartFermi.homeomorph 1 one_ne_zero
  have hF : Continuous F :=
    (projection_complex B).contMDiff.continuous.comp (ThinPartFermi.homeomorph 1 one_ne_zero).continuous
  have hs : Function.Surjective F :=
    (projection_surjective B).comp (ThinPartFermi.homeomorph 1 one_ne_zero).surjective
  let T := F ⁻¹' ordinaryLocus
  have hc : Tᶜ.Countable := by
    have hU : Tᶜ = ⋃ p ∈ ordinaryLocusᶜ, F ⁻¹' {p} := by
      ext x
      constructor
      · intro hx
        exact mem_iUnion.mpr ⟨F x, mem_iUnion.mpr ⟨hx, rfl⟩⟩
      · intro hx
        obtain ⟨p, hp⟩ := mem_iUnion.mp hx
        obtain ⟨hp', hx'⟩ := mem_iUnion.mp hp
        change F x ∉ ordinaryLocus
        change F x = p at hx'
        exact hx'.symm ▸ hp'
    rw [hU]
    apply exceptional_points_countable.biUnion_iff.mpr
    intro p _
    exact (projection_fiber_countable B p).preimage (ThinPartFermi.homeomorph 1 one_ne_zero).injective
  have hrank : 1 < Module.rank ℝ ThinPartFermi.Plane := by
    apply Module.one_lt_rank_of_one_lt_finrank
    change 1 < Module.finrank ℝ (ℝ × ℝ)
    rw [Module.finrank_prod]
    simp
  have hconn : IsPreconnected T := by
    simpa only [compl_compl] using (hc.isConnected_compl_of_one_lt_rank hrank).isPreconnected
  have hd : Dense T := by
    simpa only [compl_compl] using hc.dense_compl ℝ
  have himage : F '' T = ordinaryLocus := image_preimage_eq ordinaryLocus hs
  refine ⟨himage ▸ hconn.image F hF.continuousOn, ?_⟩
  have hdr : DenseRange (F ∘ ((↑) : T → ThinPartFermi.Plane)) :=
    hs.denseRange.comp hd.denseRange_val hF
  change Dense (range (F ∘ ((↑) : T → ThinPartFermi.Plane))) at hdr
  rwa [range_comp, Subtype.range_coe, himage] at hdr

end Bolza.SpectralTrace.NativeDeckLiftRegularLocus
