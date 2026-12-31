/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.ShortestMatching.ChordEndpoints
import Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientRegular
import Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientArcLift
import Bolza.HyperellipticQuotientG9SeparatorCrossingPair

noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.ShortestMatching.DevelopedChord

open Set Metric Model
open ClosedGeodesicsLoops (projection_continuous projection_local_distance)
open BersDraft.Hyperelliptic
open BersDraft.HyperellipticQuotientBasic
open BersDraft.HyperellipticQuotientOpen (project_continuous nativeBall)
open BersDraft.HyperellipticQuotientMetric (intrinsicFiniteMetric)
open BersDraft.HyperellipticQuotientBranchProjection (projectCover)
open BersDraft.HyperellipticQuotientBranchChart (exists_branch_chart)
open BersDraft.HyperellipticQuotientBranchArc
open BersDraft.HyperellipticQuotientRegular (dist_project_of_mem_small_ball)
open BersDraft.HyperellipticQuotientArcLift (lift_branchArc)
open HyperellipticQuotientG9SeparatorCrossingPair (CrossingPair)
open scoped UpperHalfPlane ENNReal

variable {X : GenusTwo} (h : Hyperelliptic X)

private theorem developed_local_speed (F : ℝ → ℍ) (hF : Isometry F) {L : ℝ}
    (hL : 0 < L)
    (hfix : ∀ t : unitInterval, X.val.projection (F (L * t)) ∈ fixedPoints h ↔ t = 0 ∨ t = 1)
    (t : unitInterval) :
    ∃ r > 0, ∀ s ∈ ball t r, ∀ u ∈ ball t r,
      dist (projectCover h (F (L * s))) (projectCover h (F (L * u))) = L * dist s u := by
  have hline (s u : unitInterval) :
      dist (F (L * s)) (F (L * u)) = L * dist s u := by
    rw [hF.dist_eq, Real.dist_eq, ← mul_sub, abs_mul, abs_of_pos hL]
    rfl
  let z := F (L * t)
  have hnear {δ : ℝ} {s : unitInterval} (hs : s ∈ ball t (δ / L)) :
      F (L * s) ∈ ball z δ := by
    change dist (F (L * s)) (F (L * t)) < δ
    rw [hline, mul_comm]
    exact (lt_div_iff₀ hL).mp (mem_ball.mp hs)
  by_cases hf : X.val.projection z ∈ fixedPoints h
  · obtain ⟨B⟩ := exists_branch_chart h z hf
    let G := fun r : ℝ => F (L * t + r)
    have hG : Isometry G := by
      apply Isometry.of_dist_eq
      intro s u
      dsimp only [G]
      rw [hF.dist_eq, Real.dist_eq, Real.dist_eq,
        show L * (t : ℝ) + s - (L * (t : ℝ) + u) = s - u by ring]
    have hG0 : G 0 = z := by simp [G, z]
    let a := fun s : unitInterval => L * (s : ℝ) - L * (t : ℝ)
    have ha (s : unitInterval) : G (a s) = F (L * s) := by
      dsimp only [G, a]
      congr 1
      ring
    refine ⟨B.radius / L, div_pos B.radius_pos hL, fun s hs u hu => ?_⟩
    have hside : (0 ≤ a s ∧ 0 ≤ a u) ∨ (a s ≤ 0 ∧ a u ≤ 0) := by
      rcases (hfix t).mp hf with h0 | h1
      · left
        have ht : (t : ℝ) = 0 := congrArg Subtype.val h0
        exact ⟨by dsimp [a]; nlinarith [mul_nonneg hL.le s.property.1],
          by dsimp [a]; nlinarith [mul_nonneg hL.le u.property.1]⟩
      · right
        have ht : (t : ℝ) = 1 := congrArg Subtype.val h1
        exact ⟨by dsimp [a]; nlinarith [mul_le_mul_of_nonneg_left s.property.2 hL.le],
          by dsimp [a]; nlinarith [mul_le_mul_of_nonneg_left u.property.2 hL.le]⟩
    have hp := ChordEndpoints.dist_projectCover_same_ray B G hG hG0
      (show G (a s) ∈ ball z B.radius by rw [ha]; exact hnear hs)
      (show G (a u) ∈ ball z B.radius by rw [ha]; exact hnear hu) hside
    have hdu : dist (a s) (a u) = L * dist s u := by
      rw [← hG.dist_eq, ha s, ha u, hline]
    simpa only [ha s, ha u, hdu] using hp
  · letI := intrinsicFiniteMetric X.val
    let x := X.val.projection z
    let ρ := dist x (h.ι x) / 4
    have hρ : 0 < ρ := div_pos (dist_pos.mpr (fun he => hf he.symm)) (by norm_num)
    obtain ⟨δ, hδ, hdist⟩ := projection_local_distance X.val z
    have pd (v w : ℍ) (hv : v ∈ ball z δ) (hw : w ∈ ball z δ) :
        dist (X.val.projection v) (X.val.projection w) = dist v w := by
      have he : intrinsicEDist X.val (X.val.projection v) (X.val.projection w) = edist v w :=
        hdist v hv w hw
      change (intrinsicEDist X.val (X.val.projection v) (X.val.projection w)).toReal = _
      rw [he, edist_dist, ENNReal.toReal_ofReal dist_nonneg]
    let R := min δ ρ
    have hR : 0 < R := lt_min hδ hρ
    have hp (s : unitInterval) (hs : s ∈ ball t (R / L)) :
        F (L * s) ∈ ball z δ ∧ X.val.projection (F (L * s)) ∈ nativeBall X.val x ρ := by
      have hz := mem_ball.mp (hnear hs)
      have hδs : F (L * s) ∈ ball z δ := mem_ball.mpr (hz.trans_le (min_le_left _ _))
      refine ⟨hδs, ?_⟩
      change dist (X.val.projection (F (L * s))) (X.val.projection z) < ρ
      rw [pd _ _ hδs (mem_ball_self hδ)]
      exact hz.trans_le (min_le_right _ _)
    refine ⟨R / L, div_pos hR hL, fun s hs u hu => ?_⟩
    have hsep : 4 * ρ ≤ dist x (h.ι x) := by dsimp [ρ]; linarith
    change dist (project h (X.val.projection (F (L * s)))) (project h (X.val.projection (F (L * u)))) = _
    rw [dist_project_of_mem_small_ball h x ρ hsep _ (hp s hs).2 _ (hp u hu).2,
      pd _ _ (hp s hs).1 (hp u hu).1, hline]

/-- An embedded developed segment which meets the fixed locus only at its
endpoints supplies the branch arc, with its full local arclength law. -/
def branchArc (F : ℝ → ℍ) (hF : Isometry F) {L : ℝ} (hL : 0 < L)
    (hinj : Function.Injective (fun t : unitInterval => projectCover h (F (L * t))))
    (hfix : ∀ t : unitInterval, X.val.projection (F (L * t)) ∈ fixedPoints h ↔ t = 0 ∨ t = 1) :
    BranchArc h (projectCover h (F 0)) (projectCover h (F L)) where
  path :=
    { toFun := fun t => projectCover h (F (L * t))
      continuous_toFun := ((project_continuous h).comp (projection_continuous X.val)).comp
        (hF.continuous.comp (continuous_const.mul continuous_subtypeVal))
      source' := by simp
      target' := by simp }
  length := L
  positive := hL
  injective := hinj
  branch_iff t := (project_mem_branch_values h _).trans (hfix t)
  local_distance := developed_local_speed h F hF hL hfix

/-- The full preimages of a branch chord and a slit that meet only at one
branch value supply a native crossing pair. -/
theorem exists_crossing_pair {p : X.val.carrier} (hp : p ∈ fixedPoints h)
    {v w : Space h} (a : BranchArc h (project h p) v) (b : BranchArc h (project h p) w)
    (hcross : range a.path ∩ range b.path = {project h p}) :
    ∃ P : CrossingPair X, P.center = p ∧
      range P.first.path = project h ⁻¹' range a.path ∧
      range P.second.path = project h ⁻¹' range b.path := by
  obtain ⟨α, ha, _, _, _⟩ := lift_branchArc h a
  obtain ⟨β, hb, _, _, _⟩ := lift_branchArc h b
  refine ⟨⟨α, β, p, ?_⟩, rfl, ha, hb⟩
  rw [ha, hb, ← preimage_inter, hcross]
  ext x
  simp only [mem_preimage, mem_singleton_iff]
  constructor
  · intro hx
    rcases (project_eq h p x).mp hx.symm with hx | hx
    · exact hx
    · exact hx.trans hp
  · exact congrArg (project h)

end Bolza.PaperSkeleton.ShortestMatching.DevelopedChord

#print axioms Bolza.PaperSkeleton.ShortestMatching.DevelopedChord.branchArc
#print axioms Bolza.PaperSkeleton.ShortestMatching.DevelopedChord.exists_crossing_pair
