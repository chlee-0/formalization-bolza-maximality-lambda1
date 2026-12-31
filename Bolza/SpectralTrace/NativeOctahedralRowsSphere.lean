/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.SpectralTrace.BolzaTriangleGeometryIndex
public import Bolza.SpectralTrace.BolzaTriangleGeometrySphereAction
public import Bolza.SpectralTrace.NativeDeckLiftCoordinates

/-! The geometric branch action factored through the marked triangle quotient. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.SpectralTrace.NativeOctahedralRowsSphere

open Topology GluedCurve GeneratorTransport TauCeti
open R2EOctagonBelyiSide.NormalizedMap (Normalization octagonQuotient)
open R2FMetricTransport.Base (BiholomorphicComparison)
open BolzaTriangleGeometryQuotient (deckQuotient centralSubgroup)
open BolzaTriangleGeometryIndex
open BolzaTriangleGeometryDeckAction (curveDeckAction)
open BolzaTriangleGeometrySphereAction
open NativeDeckLiftCoordinates
open BranchProjection (branch inversion)

variable {N : Normalization} (B : BiholomorphicComparison (octagonQuotient N))

/-- The geometric action on the branch sphere kills the central involution. -/
def reducedSphereAction : TriangleGroup 2 3 4 →* (OnePoint ℂ ≃ₜ OnePoint ℂ) :=
  (QuotientGroup.lift centralSubgroup (sphereAction B)
    (Subgroup.zpowers_le.mpr (MonoidHom.mem_ker.mpr (sphereAction_centralTurn B)))).comp
    reverseReduction

theorem reverseReduction_reduceDeck (d : deckQuotient) :
    reverseReduction (reduceDeck d) = reducedProjection d := by
  obtain ⟨a, ha⟩ := reverse_reduction_surjective (reducedProjection d)
  have h₁ : reduceAgain (reverseReduction a) = a :=
    DFunLike.congr_fun reduce_reverse a
  have h₂ : reduceAgain (reducedProjection d) = reduceDeck d := by
    rw [reduceAgain, QuotientGroup.mk'_apply, QuotientGroup.lift_mk]
  rw [ha, h₂] at h₁
  rw [h₁, ha]

theorem reducedSphereAction_reduceDeck (d : deckQuotient) :
    reducedSphereAction B (reduceDeck d) = sphereAction B d := by
  rw [reducedSphereAction, MonoidHom.comp_apply, reverseReduction_reduceDeck,
    QuotientGroup.mk'_apply, QuotientGroup.lift_mk]

/-- The formulas in the affine branch coordinate, with their pole values. -/
def generatorSphereMap : Generator → OnePoint ℂ → OnePoint ℂ
  | .reciprocal => inversion
  | .negation => OnePoint.map (fun z : ℂ => -z)
  | .cycle => cycleSphere

theorem generatorSphereMap_branch (g : Generator) (p : Space) :
    generatorSphereMap g (branch p) = branch (g.homeomorph p) := by
  cases g
  · exact (reciprocal_branch p).symm
  · exact (negation_branch p).symm
  · exact (cycle_branch p).symm

theorem reducedSphereAction_generator (g : Generator) (d : deckQuotient)
    (hd : curveDeckAction B d = g.homeomorph) (z : OnePoint ℂ) :
    reducedSphereAction B (reduceDeck d) z = generatorSphereMap g z := by
  obtain ⟨p, rfl⟩ := branch_surjective z
  rw [reducedSphereAction_reduceDeck, sphereAction_branch, hd, generatorSphereMap_branch]

theorem reducedSphereAction_quarter (q : deckQuotient)
    (hq : curveDeckAction B q = GlobalQuarter.homeomorph) (z : OnePoint ℂ) :
    reducedSphereAction B (reduceDeck q) z = OnePoint.map (fun w : ℂ => Complex.I * w) z := by
  obtain ⟨p, rfl⟩ := branch_surjective z
  rw [reducedSphereAction_reduceDeck, sphereAction_branch, hq, quarter_branch]

end Bolza.SpectralTrace.NativeOctahedralRowsSphere
