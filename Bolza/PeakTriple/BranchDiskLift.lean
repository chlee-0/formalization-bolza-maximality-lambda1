/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientBranchFiber
public import Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientRegularCover
public import Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientBranchProjection
import Bolza.PaperSkeleton.ClosedGeodesicsLoops
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.InnerProductSpace.Convex
import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PeakTriple.BranchDiskLift

open Set Metric Topology
open scoped UpperHalfPlane
open Bolza.PaperSkeleton.Model
open Bolza.PaperSkeleton.ClosedGeodesicsLoops (projection_covering)
open Bolza.PaperSkeleton.BersDraft.Hyperelliptic
open Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientBasic
open Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientBranchArc (project_mem_branch_values)
open Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientBranchFiber (continuousAt_lift_fixed)
open Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientBranchProjection (projectCover)
open Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientOpen (project_surjective)
open Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientRegularCover

abbrev Disk := closedBall (0 : ℂ) 1

private theorem convex_without_boundary {B : Set ℂ} (hB : B ⊆ sphere (0 : ℂ) 1) :
    Convex ℝ (Disk \ B) := by
  intro x hx y hy a b ha hb hab
  by_cases h₀ : a = 0
  · have h₁ : b = 1 := by simpa only [h₀, zero_add] using hab
    simpa only [h₀, h₁, zero_smul, one_smul, zero_add] using hy
  by_cases h₁ : b = 0
  · have h₂ : a = 1 := by simpa only [h₁, add_zero] using hab
    simpa only [h₁, h₂, zero_smul, one_smul, add_zero] using hx
  by_cases hxy : x = y
  · simpa only [← hxy, ← add_smul, hab, one_smul] using hx
  have hi := (strictConvex_closedBall ℝ (0 : ℂ) 1) hx.1 hy.1 hxy
    (lt_of_le_of_ne ha (fun he => h₀ he.symm))
    (lt_of_le_of_ne hb (fun he => h₁ he.symm)) hab
  have hin : a • x + b • y ∈ ball (0 : ℂ) 1 := by
    rwa [interior_closedBall _ (by norm_num : (1 : ℝ) ≠ 0)] at hi
  exact ⟨ball_subset_closedBall hin, fun hz =>
    (not_lt_of_ge (mem_sphere.mp (hB hz)).ge) (mem_ball.mp hin)⟩

private theorem regular_open {X : GenusTwo} (h : Hyperelliptic X) : IsOpen (regularValues h) := by
  have hf : (fixedPoints h).Finite := finite_of_ncard_ne_zero (by
    rw [fixedPoints_ncard]
    decide +kernel)
  exact (hf.image (project h)).isClosed.isOpen_compl

private theorem lift_regular_disk {X : GenusTwo} (h : Hyperelliptic X) (d : C(Disk, Space h))
    (hb : ∀ p : Disk, d p ∈ project h '' fixedPoints h → p.val ∈ sphere (0 : ℂ) 1) :
    let U := {w : Disk | d w ∈ regularValues h}
    ∃ F : C(U, X.val.carrier), ∀ w : U, project h (F w) = d w.val := by
  dsimp only
  let B : Set ℂ := {z | ∃ hz : z ∈ Disk, d ⟨z, hz⟩ ∈ project h '' fixedPoints h}
  have hB : B ⊆ sphere (0 : ℂ) 1 := by
    rintro z ⟨hz, hbz⟩
    exact hb ⟨z, hz⟩ hbz
  let V := Disk \ B
  have hV : Convex ℝ V := convex_without_boundary hB
  let u₀ : V := ⟨0, mem_closedBall_self zero_le_one, fun hn => by
    have hh := mem_sphere.mp (hB hn)
    norm_num at hh⟩
  letI diskRegularContractible : ContractibleSpace V := hV.contractibleSpace ⟨0, u₀.property⟩
  letI diskRegularLocallyPathConnected : LocallyPathConnectedSpace V := hV.locallyPathConnectedSpace
  let incl (w : V) : Disk := ⟨w.val, w.property.1⟩
  let f : C(V, Space h) := ⟨d ∘ incl, d.continuous.comp (continuous_subtypeVal.subtype_mk _)⟩
  have hf (w : V) : f w ∈ regularValues h := fun hn => w.property.2 ⟨w.property.1, hn⟩
  obtain ⟨p, hp⟩ := project_surjective h (f u₀)
  obtain ⟨L, ⟨_, hL⟩, _⟩ := (project_regular_covering h).existsUnique_continuousMap_lifts f hp hf
  let j (w : {w : Disk | d w ∈ regularValues h}) : V :=
    ⟨w.val.val, w.val.property, fun hn => by
      obtain ⟨_, hz⟩ := hn
      exact w.property hz⟩
  have hj : Continuous j := (continuous_subtypeVal.comp continuous_subtypeVal).subtype_mk _
  exact ⟨⟨L ∘ j, L.continuous.comp hj⟩, fun w => congrFun hL (j w)⟩

/-- A sheet over the regular part of a closed disk extends across its
boundary branch values, where the surface fibers are singletons. -/
theorem lift_to_surface {X : GenusTwo} (h : Hyperelliptic X) (d : C(Disk, Space h))
    (hb : ∀ p : Disk, d p ∈ project h '' fixedPoints h → p.val ∈ sphere (0 : ℂ) 1) :
    ∃ F : C(Disk, X.val.carrier), ∀ p, project h (F p) = d p := by
  classical
  obtain ⟨L, hL⟩ := lift_regular_disk h d hb
  let F (p : Disk) : X.val.carrier :=
    if hp : d p ∈ regularValues h then L ⟨p, hp⟩ else (project_surjective h (d p)).choose
  have hF (p : Disk) : project h (F p) = d p := by
    by_cases hp : d p ∈ regularValues h
    · simpa only [F, dif_pos hp] using hL ⟨p, hp⟩
    · simpa only [F, dif_neg hp] using (project_surjective h (d p)).choose_spec
  have hU : IsOpen (d ⁻¹' regularValues h) := (regular_open h).preimage d.continuous
  have hcont : Continuous F := by
    rw [continuous_iff_continuousAt]
    intro p
    by_cases hp : d p ∈ regularValues h
    · have hloc : ContinuousOn F (d ⁻¹' regularValues h) := by
        rw [continuousOn_iff_continuous_domRestrict]
        apply L.continuous.congr
        intro q
        have hq : d q.val ∈ regularValues h := q.property
        change L q = F q.val
        simp only [F, dif_pos hq]
      exact hloc.continuousAt (hU.mem_nhds hp)
    · apply continuousAt_lift_fixed h F p
      · apply (project_mem_branch_values h (F p)).mp
        rw [hF]
        exact not_not.mp hp
      · rw [show project h ∘ F = d from funext hF]
        exact d.continuous.continuousAt
  exact ⟨⟨F, hcont⟩, hF⟩

/-- A single half-plane development covers the closed disk, including
all three of its branch vertices. -/
theorem lift_to_plane {X : GenusTwo} (h : Hyperelliptic X) (d : C(Disk, Space h))
    (hb : ∀ p : Disk, d p ∈ project h '' fixedPoints h → p.val ∈ sphere (0 : ℂ) 1) :
    ∃ G : C(Disk, ℍ), ∀ p, projectCover h (G p) = d p := by
  obtain ⟨F, hF⟩ := lift_to_surface h d hb
  let u : Disk := ⟨0, mem_closedBall_self zero_le_one⟩
  letI markedDiskContractible : ContractibleSpace Disk :=
    (convex_closedBall (0 : ℂ) 1).contractibleSpace ⟨0, u.property⟩
  letI markedDiskLocallyPathConnected : LocallyPathConnectedSpace Disk :=
    (convex_closedBall (0 : ℂ) 1).locallyPathConnectedSpace
  obtain ⟨z, hz⟩ := projection_surjective X.val (F u)
  obtain ⟨G, ⟨_, hG⟩, _⟩ := (projection_covering X.val).existsUnique_continuousMap_lifts F u z hz
  exact ⟨G, fun p => (congrArg (project h) (congrFun hG p)).trans (hF p)⟩

end Bolza.PeakTriple.BranchDiskLift
