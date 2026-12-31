/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.R2EOctagonBelyiSide.Deck
public import Bolza.ThinPartNativeMinimum

/-! Proper discontinuity on the upper half-plane, allowing finite stabilizers. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.R2EOctagonBelyiSide.TriangleProper

open Topology Set Metric
open scoped UpperHalfPlane
open Bolza.R2EOctagonBelyiSide.Action
open Bolza.R2EOctagonBelyiSide.Character
open Bolza.R2EOctagonBelyiSide.Deck
open Bolza.R2EOctagonBelyiSide.OctagonTopology (localDisjoint)
open ThinPartEmbeddedCollar ThinPartAmbientCharts
open ThinPartNativeMinimum (orbit_finite)

/-- The same normalized motions, as an action on the upper half-plane. -/
instance triangleActionOnHalfPlane : MulAction triangleGroup ℍ := action triangleGroup

instance triangleActionContinuous : ContinuousConstSMul triangleGroup ℍ :=
  ⟨fun g => (g : ℍ ≃ᵢ ℍ).continuous⟩

private theorem coset_dist_le (x : ℍ) (g k : triangleGroup) (R : ℝ)
    (hg : dist x ((g : ℍ ≃ᵢ ℍ) x) ≤ R) :
    dist x ((↑(k⁻¹ * g) : ℍ ≃ᵢ ℍ) x) ≤ R + dist ((k : ℍ ≃ᵢ ℍ) x) x := by
  have he := (k : ℍ ≃ᵢ ℍ).dist_eq x ((↑(k⁻¹ * g) : ℍ ≃ᵢ ℍ) x)
  have hk : (k : ℍ ≃ᵢ ℍ) ((↑(k⁻¹ * g) : ℍ ≃ᵢ ℍ) x) = (g : ℍ ≃ᵢ ℍ) x := by
    change (k : ℍ ≃ᵢ ℍ) (((k : ℍ ≃ᵢ ℍ)⁻¹ * (g : ℍ ≃ᵢ ℍ)) x) = _
    rw [IsometryEquiv.mul_apply, IsometryEquiv.apply_inv_self]
  rw [hk] at he
  calc
    _ = dist ((k : ℍ ≃ᵢ ℍ) x) ((g : ℍ ≃ᵢ ℍ) x) := he.symm
    _ ≤ dist ((k : ℍ ≃ᵢ ℍ) x) x + dist x ((g : ℍ ≃ᵢ ℍ) x) := dist_triangle _ _ _
    _ ≤ _ := by linarith only [hg]

/-- A bounded orbit has only finitely many contributing triangle motions. -/
theorem bounded_triangle_motions (x : ℍ) (R : ℝ) :
    {g : triangleGroup | dist x ((g : ℍ ≃ᵢ ℍ) x) ≤ R}.Finite := by
  let rep := Function.surjInv (QuotientGroup.mk'_surjective cyclicSides)
  have hrep (d : DeckGroup) : q (rep d) = d :=
    Function.rightInverse_surjInv (QuotientGroup.mk'_surjective cyclicSides) d
  let embed (k : octagonGroup) : triangleGroup := ⟨_, octagon_le_triangle k.property⟩
  let B (d : DeckGroup) := {k : octagonGroup |
    dist x ((k : ℍ ≃ᵢ ℍ) x) ≤ R + dist (((rep d : triangleGroup) : ℍ ≃ᵢ ℍ) x) x}
  have hB (d : DeckGroup) : (B d).Finite := orbit_finite octagonGroup localDisjoint x _
  apply (Set.finite_iUnion fun d => (hB d).image (fun k => rep d * embed k)).subset
  intro g hg
  have hq : q ((rep (q g))⁻¹ * g) = 1 := by rw [map_mul, map_inv, hrep, inv_mul_cancel]
  have hn : (rep (q g))⁻¹ * g ∈ cyclicSides :=
    (QuotientGroup.eq_one_iff (N := cyclicSides) _).mp hq
  let k : octagonGroup := ⟨_, (mem_sides_iff _).mp hn⟩
  have hk : embed k = (rep (q g))⁻¹ * g := Subtype.ext rfl
  apply mem_iUnion.mpr
  refine ⟨q g, k, coset_dist_le x g (rep (q g)) R hg, ?_⟩
  change rep (q g) * embed k = g
  rw [hk, mul_inv_cancel_left]

instance triangleProperlyDiscontinuous : ProperlyDiscontinuousSMul triangleGroup ℍ where
  finite_disjoint_inter_image {K L} hK hL := by
    let x := UpperHalfPlane.I
    obtain ⟨RK, _, hKball⟩ := hK.isBounded.subset_closedBall_lt 0 x
    obtain ⟨RL, _, hLball⟩ := hL.isBounded.subset_closedBall_lt 0 x
    apply (bounded_triangle_motions x (RL + RK)).subset
    rintro g ⟨_, ⟨z, hz, rfl⟩, hg⟩
    have hzg : dist ((g : ℍ ≃ᵢ ℍ) z) x ≤ RL := hLball hg
    have hzx : dist z x ≤ RK := hKball hz
    have hb := dist_triangle x ((g : ℍ ≃ᵢ ℍ) z) ((g : ℍ ≃ᵢ ℍ) x)
    rw [(g : ℍ ≃ᵢ ℍ).dist_eq, dist_comm x ((g : ℍ ≃ᵢ ℍ) z)] at hb
    exact hb.trans (add_le_add hzg hzx)

theorem triangle_neighborhood (z : ℍ) :
    ∃ U ∈ nhds z, ∀ g : triangleGroup, ((g • ·) '' U ∩ U).Nonempty → g • z = z :=
  ProperlyDiscontinuousSMul.exists_nhds_image_smul_eq_self triangleGroup z

/-- A point stabilizer embeds into the cyclic quotient since arithmetic motions act freely. -/
theorem stabilizer_injects (z : ℍ) :
    Set.InjOn q (MulAction.stabilizer triangleGroup z : Set triangleGroup) := by
  intro g hg k hk he
  exact q_inj_fixed z g k (MulAction.mem_stabilizer_iff.mp hg)
    (MulAction.mem_stabilizer_iff.mp hk) he

private theorem orbitRel_eq : MulAction.orbitRel triangleGroup ℍ = ambientOrbit triangleGroup := by
  refine Setoid.ext fun z w => ?_
  change (z ∈ MulAction.orbit triangleGroup w) ↔ ∃ g : triangleGroup, (g : ℍ ≃ᵢ ℍ) z = w
  rw [MulAction.mem_orbit_iff]
  exact ⟨fun ⟨g, hg⟩ => ⟨g⁻¹, by
    change (g : ℍ ≃ᵢ ℍ)⁻¹ z = w
    rw [← hg]
    exact IsometryEquiv.inv_apply_self _ _⟩, fun ⟨g, hg⟩ => ⟨g⁻¹, by
    change (g : ℍ ≃ᵢ ℍ)⁻¹ w = z
    rw [← hg]
    exact IsometryEquiv.inv_apply_self _ _⟩⟩

instance triangleHausdorff : T2Space TriangleQuotient := by
  have h : T2Space (Quotient (MulAction.orbitRel triangleGroup ℍ)) := inferInstance
  rw [orbitRel_eq] at h
  exact h

instance triangleConnected : ConnectedSpace TriangleQuotient :=
  triangleMap_surjective.connectedSpace triangleMap_continuous

end Bolza.R2EOctagonBelyiSide.TriangleProper
