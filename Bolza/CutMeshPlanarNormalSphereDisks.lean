/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientSphereTwoCells
public import Bolza.CutMeshPlanarNormalSphereCapInversion
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.CutMeshPlanarNormalSphereDisks

open Set Metric Topology
open scoped ComplexConjugate
open PaperSkeleton.BersDraft.HyperellipticQuotientSphereTwoCells
open Bolza.R2EOctagonBelyiSide.SphereReciprocal
open CutMeshPlanarNormalSphereCapInversion

/-- The complementary disk uses the finite chart, preserving convex caps. -/
def roundSphereFront (x : Disk) : OnePoint ℂ := includeComplex x.val

/-- The original disk uses conjugation followed by reciprocal inversion.
This parametrizes the closed exterior with the same rim coordinate. -/
def roundSphereBack (x : Disk) : OnePoint ℂ := reciprocal (includeComplex (conj x.val))

theorem roundSphereFront_range : range roundSphereFront = includeComplex '' closedBall (0 : ℂ) 1 := by
  change range (includeComplex ∘ (Subtype.val : Disk → ℂ)) = _
  rw [range_comp, Subtype.range_val]

private theorem conjugate_unitDisk :
    (conj : ℂ → ℂ) '' closedBall (0 : ℂ) 1 = closedBall (0 : ℂ) 1 := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    rw [mem_closedBall_zero_iff, Complex.norm_conj]
    exact mem_closedBall_zero_iff.mp hy
  · intro hx
    refine ⟨conj x, ?_, by simp⟩
    rw [mem_closedBall_zero_iff, Complex.norm_conj]
    exact mem_closedBall_zero_iff.mp hx

theorem roundSphereBack_range : range roundSphereBack = (includeComplex '' ball (0 : ℂ) 1)ᶜ := by
  change range ((reciprocal : OnePoint ℂ → OnePoint ℂ) ∘ includeComplex ∘
    (conj : ℂ → ℂ) ∘ (Subtype.val : Disk → ℂ)) = _
  rw [range_comp, range_comp, range_comp, Subtype.range_val, conjugate_unitDisk,
    reciprocal_centered_cap 1 zero_lt_one, inv_one]

theorem roundSphereBack_eq_front_on_rim (x : Disk) (hx : x.val ∈ sphere (0 : ℂ) 1) :
    roundSphereBack x = roundSphereFront x := by
  have hn : ‖x.val‖ = 1 := mem_sphere_zero_iff_norm.mp hx
  have hne : conj x.val ≠ 0 := by
    intro h
    have hn' := Complex.norm_conj x.val
    rw [h, norm_zero, hn] at hn'
    exact zero_ne_one hn'
  change reciprocal (includeComplex (conj x.val)) = includeComplex x.val
  rw [reciprocal_coe hne]
  apply congrArg includeComplex
  apply (div_eq_iff hne).mpr
  rw [Complex.mul_conj', hn] <;> norm_num

private theorem roundSphere_cross (x y : Disk) :
    roundSphereFront x = roundSphereBack y ↔ ∃ z : Rim, x = rim z ∧ y = rim z := by
  constructor
  · intro h
    have hB : roundSphereFront x ∈ range roundSphereBack := ⟨y, h.symm⟩
    rw [roundSphereBack_range] at hB
    have hnx : x.val ∉ ball (0 : ℂ) 1 := fun hi => hB ⟨x.val, hi, rfl⟩
    have hnorm : ‖x.val‖ = 1 :=
      le_antisymm (mem_closedBall_zero_iff.mp x.property)
        (le_of_not_gt fun hn => hnx (mem_ball_zero_iff.mpr hn))
    have hR : x.val ∈ sphere (0 : ℂ) 1 := mem_sphere_zero_iff_norm.mpr hnorm
    have he : roundSphereBack x = roundSphereBack y := (roundSphereBack_eq_front_on_rim x hR).trans h
    change reciprocal (includeComplex (conj x.val)) = reciprocal (includeComplex (conj y.val)) at he
    have hxy : x = y := Subtype.ext
      (Complex.conjCLE.injective (OnePoint.coe_eq_coe.mp (reciprocal.injective he)))
    exact ⟨⟨x.val, hR⟩, Subtype.ext rfl, Subtype.ext (congrArg Subtype.val hxy.symm)⟩
  · rintro ⟨z, rfl, rfl⟩
    exact (roundSphereBack_eq_front_on_rim (rim z) z.property).symm

/-- The two disks cover the one-point plane and have exactly their
common unit-circle fibres. -/
@[no_expose] def compactifiedPlaneCells : TwoCellSewing (OnePoint ℂ) := by
  letI compactDisk : CompactSpace Disk := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : ℂ) 1)
  have hcoe : Continuous includeComplex := OnePoint.isOpenEmbedding_coe.continuous
  have hfront : Continuous roundSphereFront := hcoe.comp continuous_subtypeVal
  have hback : Continuous roundSphereBack :=
    reciprocal.continuous.comp (hcoe.comp (Complex.continuous_conj.comp continuous_subtypeVal))
  refine ⟨roundSphereFront, roundSphereBack,
    hfront.isClosedEmbedding (fun _ _ h => Subtype.ext (OnePoint.coe_eq_coe.mp h)),
    hback.isClosedEmbedding (fun _ _ h => Subtype.ext
      (Complex.conjCLE.injective (OnePoint.coe_eq_coe.mp (reciprocal.injective h)))),
    ?_, roundSphere_cross⟩
  rw [roundSphereFront_range, roundSphereBack_range]
  apply eq_univ_of_forall
  intro z
  by_cases h : z ∈ includeComplex '' ball (0 : ℂ) 1
  · exact Or.inl (image_mono ball_subset_closedBall h)
  · exact Or.inr h

end Bolza.CutMeshPlanarNormalSphereDisks
