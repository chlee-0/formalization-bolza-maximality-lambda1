/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PeakTriple.BranchDiskLift
public import Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientArcDevelop
public import Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientBranchChart
import Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientArcEndpoints
import Bolza.PaperSkeleton.ClosedGeodesicsLoops
import Bolza.PaperSkeleton.Straightening.Simplicity
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PeakTriple.SpokeDevelop

open Set Metric Topology
open scoped UpperHalfPlane
open Bolza.PaperSkeleton.Model
open Bolza.PaperSkeleton.ClosedGeodesicsLoops (projection_covering projection_invariant)
open Bolza.PaperSkeleton.Straightening.Simplicity (projection_eq_iff_deck)
open Bolza.PaperSkeleton.BersDraft.Hyperelliptic
open Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientBasic
open Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientBranchArc
open Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientBranchProjection
open Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientArcDevelop (develop_branchArc_lift)
open Bolza.PeakTriple.BranchDiskLift (Disk)

variable {X : GenusTwo} {h : Hyperelliptic X}

/-- An edge on the specific lifted disk, with both endpoints in that
lift and speed equal to the branch-arc length. -/
structure Edge {u v : Space h} (a : BranchArc h u v) (p q : ℍ) where
  line : ℝ → ℍ
  unit_speed : Isometry line
  start : line 0 = p
  finish : line a.length = q
  projects : ∀ t : unitInterval, projectCover h (line (a.length * (t : ℝ))) = a.path t

def castArc {u v x y : Space h} (a : BranchArc h u v)
    (hx : x = u) (hy : y = v) : BranchArc h x y where
  path := a.path.cast hx hy
  length := a.length
  positive := a.positive
  injective := a.injective
  branch_iff := a.branch_iff
  local_distance := a.local_distance

theorem uncast_edge {u v x y : Space h} (a : BranchArc h u v)
    (hx : x = u) (hy : y = v) {z w : ℍ}
    (E : Nonempty (Edge (castArc a hx hy) z w)) : Nonempty (Edge a z w) := by
  obtain ⟨F⟩ := E
  exact ⟨⟨F.line, F.unit_speed, F.start, F.finish, F.projects⟩⟩

private theorem restricted_path (d : C(Disk, Space h)) (hd : Function.Injective d)
    {u v : Space h} (a : Path u v) (hsub : range a ⊆ range d)
    (p q : Disk) (hp : d p = u) (hq : d q = v) :
    ∃ A : Path p q, ∀ t : unitInterval, d (A t) = a t := by
  letI diskCompact : CompactSpace Disk := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let e := (d.continuous.isClosedEmbedding hd).isEmbedding.toHomeomorph
  let f (t : unitInterval) : Disk := e.symm ⟨a t, hsub (mem_range_self t)⟩
  have hf (t : unitInterval) : d (f t) = a t :=
    congrArg (fun w : range d => w.val) (e.apply_symm_apply ⟨a t, hsub (mem_range_self t)⟩)
  refine ⟨⟨⟨f, e.symm.continuous.comp (a.continuous.subtype_mk _)⟩, ?_, ?_⟩, hf⟩
  · exact hd ((hf 0).trans (a.source.trans hp.symm))
  · exact hd ((hf 1).trans (a.target.trans hq.symm))

private theorem develop_on_given_lift {u v : Space h} (a : BranchArc h u v)
    (H : C(unitInterval, ℍ)) (hH : ∀ t : unitInterval, projectCover h (H t) = a.path t) :
    ∃ G : ℝ → ℍ, Isometry G ∧ ∀ t : unitInterval, G (a.length * (t : ℝ)) = H t := by
  let F : Path (X.val.projection (H 0)) (X.val.projection (H 1)) :=
    ⟨⟨X.val.projection ∘ H, (projection_covering X.val).continuous.comp H.continuous⟩, rfl, rfl⟩
  obtain ⟨G, hG, hg⟩ := develop_branchArc_lift h a F hH
  have hstart : X.val.projection (G 0) = X.val.projection (H 0) := by
    have he := hg 0
    change X.val.projection (G (a.length * 0)) = X.val.projection (H 0) at he
    rwa [mul_zero] at he
  obtain ⟨k, hk⟩ := (projection_eq_iff_deck X.val _ _).mp hstart
  let e : ℍ ≃ᵢ ℍ := k
  let J := e ∘ G
  let J₀ (t : unitInterval) := J (a.length * (t : ℝ))
  have hJ₀ : Continuous J₀ := (e.continuous.comp hG.continuous).comp
    (continuous_const.mul continuous_subtypeVal)
  have he : X.val.projection ∘ J₀ = X.val.projection ∘ H := by
    funext t
    change X.val.projection (e (G (a.length * (t : ℝ)))) = X.val.projection (H t)
    exact (projection_invariant X.val k _).trans (hg t)
  have hz : J₀ 0 = H 0 := by
    change e (G (a.length * 0)) = H 0
    rw [mul_zero]
    exact hk
  have hsame := (projection_covering X.val).eq_of_comp_eq hJ₀ H.continuous he 0 hz
  exact ⟨J, e.isometry.comp hG, congrFun hsame⟩

/-- The developed line is the restriction of the common disk lift,
so adjacent edges share their actual lifted endpoints. -/
theorem edge_on_disk (d : C(Disk, Space h)) (G : C(Disk, ℍ)) (hd : Function.Injective d)
    (hG : ∀ t : Disk, projectCover h (G t) = d t)
    {u v : Space h} (a : BranchArc h u v) (hsub : range a.path ⊆ range d)
    (p q : Disk) (hp : d p = u) (hq : d q = v) : Nonempty (Edge a (G p) (G q)) := by
  obtain ⟨A, hA⟩ := restricted_path d hd a.path hsub p q hp hq
  let H : C(unitInterval, ℍ) := ⟨G ∘ A, G.continuous.comp A.continuous⟩
  have hH (t : unitInterval) : projectCover h (H t) = a.path t := (hG (A t)).trans (hA t)
  obtain ⟨L, hL, he⟩ := develop_on_given_lift a H hH
  have h₀ : L 0 = G p := by
    have h₀ := he 0
    change L (a.length * 0) = G (A 0) at h₀
    rwa [mul_zero, A.source] at h₀
  have h₁ : L a.length = G q := by
    have h₁ := he 1
    change L (a.length * 1) = G (A 1) at h₁
    rwa [mul_one, A.target] at h₁
  exact ⟨⟨L, hL, h₀, h₁, fun t => (congrArg (projectCover h) (he t)).trans (hH t)⟩⟩

end Bolza.PeakTriple.SpokeDevelop

namespace Bolza.PaperSkeleton.BersDraft.HighSystoleGeometryFig14BankEdgeEntry

open scoped UpperHalfPlane
open Bolza.PaperSkeleton.Model
open Bolza.PaperSkeleton.ClosedGeodesicsLoops (projection_invariant)
open Bolza.PaperSkeleton.Straightening.Simplicity (projection_eq_iff_deck)
open Bolza.PaperSkeleton.BersDraft.Hyperelliptic (Hyperelliptic)
open Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientBasic (fixedPoints project)
open Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientBranchArc (BranchArc)
open Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientArcEndpoints (exists_lift_branchArc_path)
open Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientArcDevelop (develop_branchArc_lift)
open Bolza.PeakTriple.SpokeDevelop (Edge)

variable {X : GenusTwo} {h : Hyperelliptic X}

/-- Anchor an oriented branch edge at a prescribed lift of its initial mark. -/
theorem edge_from_fixed_lift {x y : X.val.carrier}
    (A : BranchArc h (project h x) (project h y)) (hx : x ∈ fixedPoints h)
    (hy : y ∈ fixedPoints h) {w : ℍ} (hw : X.val.projection w = x) :
    ∃ v : ℍ, X.val.projection v = y ∧ Nonempty (Edge A w v) := by
  obtain ⟨F, hF⟩ := exists_lift_branchArc_path h A hx hy rfl rfl
  obtain ⟨G, hG, hπ⟩ := develop_branchArc_lift h A F hF
  have h₀ := hπ 0
  have h₁ := hπ 1
  change X.val.projection (G (A.length * 0)) = F 0 at h₀
  change X.val.projection (G (A.length * 1)) = F 1 at h₁
  rw [mul_zero, F.source] at h₀
  rw [mul_one, F.target] at h₁
  obtain ⟨k, hk⟩ := (projection_eq_iff_deck X.val _ _).mp (h₀.trans hw.symm)
  let M : ℍ ≃ᵢ ℍ := k
  refine ⟨M (G A.length), (projection_invariant X.val k _).trans h₁,
    ⟨⟨M ∘ G, M.isometry.comp hG, hk, rfl, ?_⟩⟩⟩
  intro t
  change project h (X.val.projection (M (G (A.length * (t : ℝ))))) = A.path t
  rw [projection_invariant X.val k, hπ t, hF t]

end Bolza.PaperSkeleton.BersDraft.HighSystoleGeometryFig14BankEdgeEntry

namespace Bolza.PeakTriple.Fig18SpokeDistances

open scoped UpperHalfPlane
open Bolza.PaperSkeleton.Model
open Bolza.PaperSkeleton.BersDraft.Hyperelliptic (Hyperelliptic)
open Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientBasic (Space)
open Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientBranchArc (BranchArc)
open Bolza.PeakTriple.SpokeDevelop (Edge)

/-- The developing edge retains its entire branch-arc length. -/
theorem edge_distance {X : GenusTwo} {h : Hyperelliptic X} {a b : Space h}
    {c : BranchArc h a b} {p q : ℍ} (E : Edge c p q) : dist p q = c.length := by
  calc
    dist p q = dist (E.line 0) (E.line c.length) := congrArg₂ dist E.start.symm E.finish.symm
    _ = _ := by
      rw [E.unit_speed.dist_eq, Real.dist_eq, zero_sub, abs_neg, abs_of_pos c.positive]

end Bolza.PeakTriple.Fig18SpokeDistances
