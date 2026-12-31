/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientBranchChart
public import Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientBasic
public import Bolza.PaperSkeleton.ClosedGeodesicsLoops
import all Bolza.PaperSkeleton.BolzaFN.Essential
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.SplitIfs

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientSectorLoop

open Model BolzaFN Hyperelliptic HyperellipticQuotientBasic HyperellipticQuotientBranchChart Set
open ClosedGeodesics ClosedGeodesicsLoops
open scoped UpperHalfPlane

variable {X : GenusTwo} {h : Hyperelliptic X} {z₁ z₂ : ℍ}

private theorem turn_projects_at_fixed {z : ℍ} (B : BranchChart h z) (w : ℍ)
    (hw : X.val.projection w ∈ fixedPoints h) :
    X.val.projection (B.turn w) = X.val.projection w :=
  (B.projects_turn w).trans hw

/-- The based loop formed by the push-off and its reversed involution
image. The formula upstairs exhibits both endpoints of the lifted loop. -/
@[no_expose] def pushOffLoop (B₁ : BranchChart h z₁) (B₂ : BranchChart h z₂) (A : Path z₁ z₂) :
    Path (X.val.projection z₁) (X.val.projection z₁) :=
  ((A.trans ((A.symm.map B₂.turn.continuous).cast B₂.center_fixed.symm rfl)).map
    (projection_continuous X.val)).cast rfl
    (turn_projects_at_fixed B₂ z₁
      ((B₁.projects_turn z₁).symm.trans (congrArg X.val.projection B₁.center_fixed))).symm

theorem represents_pushOffLoop (B₁ : BranchChart h z₁) (B₂ : BranchChart h z₂)
    (A : Path z₁ z₂) (g : X.val.group)
    (hg : (g : ℍ ≃ᵢ ℍ) z₁ = B₂.turn z₁) :
    Represents X.val g (pushOffLoop B₁ B₂ A) := by
  let P : Path z₁ (B₂.turn z₁) :=
    A.trans ((A.symm.map B₂.turn.continuous).cast B₂.center_fixed.symm rfl)
  refine ⟨P.toContinuousMap, rfl, ?_⟩
  change P 1 = (g : ℍ ≃ᵢ ℍ) (P 0)
  rw [P.target, P.source, hg]

theorem pushOffLoop_essential (B₁ : BranchChart h z₁) (B₂ : BranchChart h z₂)
    (A : Path z₁ z₂) (g : X.val.group) (hne : g ≠ 1)
    (hg : (g : ℍ ≃ᵢ ℍ) z₁ = B₂.turn z₁) :
    ¬ (pushOffLoop B₁ B₂ A).Homotopic (Path.refl (X.val.projection z₁)) := by
  obtain ⟨F, hF, hend⟩ := represents_pushOffLoop B₁ B₂ A g hg
  intro hn
  have he := closes_of_null (projection_covering X.val) (pushOffLoop B₁ B₂ A) F hF hn
  have hfix : (g : ℍ ≃ᵢ ℍ) (F 0) = F 0 := hend.symm.trans he
  exact hne (ThinPartAmbientCharts.localDisjoint_free X.val.group X.val.disjoint g _ hfix)

private def returningPath (B₁ : BranchChart h z₁) (B₂ : BranchChart h z₂)
    (A : Path z₁ z₂) : Path (X.val.projection z₂) (X.val.projection z₁) :=
  (((A.symm.map B₂.turn.continuous).cast B₂.center_fixed.symm rfl).map
    (projection_continuous X.val)).cast rfl
    (turn_projects_at_fixed B₂ z₁
      ((B₁.projects_turn z₁).symm.trans (congrArg X.val.projection B₁.center_fixed))).symm

private theorem returningPath_apply (B₁ : BranchChart h z₁) (B₂ : BranchChart h z₂)
    (A : Path z₁ z₂) (t : unitInterval) :
    returningPath B₁ B₂ A t = h.ι (X.val.projection (A (unitInterval.symm t))) :=
  B₂.projects_turn _

private theorem pushOffLoop_eq_trans (B₁ : BranchChart h z₁) (B₂ : BranchChart h z₂)
    (A : Path z₁ z₂) :
    pushOffLoop B₁ B₂ A = (A.map (projection_continuous X.val)).trans (returningPath B₁ B₂ A) := by
  ext t
  change X.val.projection ((A.trans ((A.symm.map B₂.turn.continuous).cast
    B₂.center_fixed.symm rfl)) t) =
      ((A.map (projection_continuous X.val)).trans (returningPath B₁ B₂ A)) t
  rw [Path.trans_apply, Path.trans_apply]
  split_ifs <;> rfl

/-- The doubled trace consists of the two involution-related push-offs. -/
theorem range_pushOffLoop (B₁ : BranchChart h z₁) (B₂ : BranchChart h z₂) (A : Path z₁ z₂) :
    range (pushOffLoop B₁ B₂ A) =
      range (X.val.projection ∘ A) ∪ h.ι '' range (X.val.projection ∘ A) := by
  rw [pushOffLoop_eq_trans, Path.trans_range]
  have he : (returningPath B₁ B₂ A : unitInterval → X.val.carrier) =
      (h.ι ∘ X.val.projection) ∘ A.symm :=
    funext (returningPath_apply B₁ B₂ A)
  have hb : range (returningPath B₁ B₂ A) = h.ι '' range (X.val.projection ∘ A) := by
    rw [he, range_comp, Path.symm_range,
      range_comp (g := X.val.projection), image_image] <;> rfl
  rw [hb]
  <;> rfl

theorem project_image_range_pushOffLoop (B₁ : BranchChart h z₁) (B₂ : BranchChart h z₂)
    (A : Path z₁ z₂) :
    project h '' range (pushOffLoop B₁ B₂ A) =
      range (project h ∘ X.val.projection ∘ A) := by
  rw [range_pushOffLoop, image_union, image_image, range_comp (g := project h)]
  have hproj : (fun x => project h (h.ι x)) = project h := funext (project_ι h)
  rw [hproj, union_self]

private theorem simple_trans_loop {Y : Type*} [TopologicalSpace Y] {p q : Y}
    (a : Path p q) (b : Path q p) (ha : Function.Injective a) (hb : Function.Injective b)
    (hmeet : ∀ w, w ∈ range a → w ∈ range b → w = p ∨ w = q) :
    InjOn (a.trans b) {t : unitInterval | (t : ℝ) < 1} := by
  have avoid (s t : unitInterval) (ht₀ : 0 < (t : ℝ)) (ht₁ : (t : ℝ) < 1) :
      a s ≠ b t := by
    intro he
    have hends := hmeet (b t) ⟨s, he⟩ (mem_range_self t)
    rcases hends with h | h
    · exact ht₁.ne (congrArg Subtype.val (hb (h.trans b.target.symm)))
    · exact ht₀.ne' (congrArg Subtype.val (hb (h.trans b.source.symm)))
  intro s hs t ht he
  change (s : ℝ) < 1 at hs
  change (t : ℝ) < 1 at ht
  rw [Path.trans_apply, Path.trans_apply] at he
  split_ifs at he with hs' ht'
  · have heq := congrArg Subtype.val (ha he)
    exact Subtype.ext (by change 2 * s.val = 2 * t.val at heq; linarith only [heq])
  · exact (avoid _ _ (by change 0 < 2 * t.val - 1; linarith only [lt_of_not_ge ht'])
      (by change 2 * t.val - 1 < 1; linarith only [ht]) he).elim
  · exact (avoid _ _ (by change 0 < 2 * s.val - 1; linarith only [lt_of_not_ge hs'])
      (by change 2 * s.val - 1 < 1; linarith only [hs]) he.symm).elim
  · have heq := congrArg Subtype.val (hb he)
    exact Subtype.ext (by change 2 * s.val - 1 = 2 * t.val - 1 at heq; linarith only [heq])

/-- An embedded projected push-off whose two lifts meet only at the
endpoints doubles to a simple loop. -/
theorem pushOffLoop_simple (B₁ : BranchChart h z₁) (B₂ : BranchChart h z₂)
    (A : Path z₁ z₂) (hinj : Function.Injective (X.val.projection ∘ A))
    (hmeet : ∀ w, w ∈ range (X.val.projection ∘ A) →
      w ∈ h.ι '' range (X.val.projection ∘ A) →
      w = X.val.projection z₁ ∨ w = X.val.projection z₂) :
    InjOn (pushOffLoop B₁ B₂ A) {t : unitInterval | (t : ℝ) < 1} := by
  let b := returningPath B₁ B₂ A
  have hb (t : unitInterval) : b t = h.ι (X.val.projection (A (unitInterval.symm t))) :=
    returningPath_apply B₁ B₂ A t
  have hbi : Function.Injective b := by
    intro s t he
    rw [hb, hb] at he
    exact unitInterval.symm_involutive.injective (hinj (h.ι.injective he))
  rw [pushOffLoop_eq_trans]
  apply simple_trans_loop _ b hinj hbi
  intro w hw hw'
  obtain ⟨t, ht⟩ := hw'
  exact hmeet w hw ⟨X.val.projection (A (unitInterval.symm t)), mem_range_self _, (hb t).symm.trans ht⟩

end Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientSectorLoop
