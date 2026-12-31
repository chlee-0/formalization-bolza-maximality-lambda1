/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.HyperellipticQuotientG9SeparatorSewnCores
public import Bolza.HyperellipticQuotientG9SeparatorCorePeriods
public import Bolza.HyperellipticQuotientG9SeparatorGeneratorOrientation

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.HyperellipticQuotientG9SeparatorOrientedSewnChart

open Set Bolza.PaperSkeleton.Model
open Bolza.PeakMarkedChart.HandleQuotient (region)
open HyperellipticQuotientG9SeparatorCrossingPair HyperellipticQuotientG9SeparatorMarkedOverlap
open HyperellipticQuotientG9SeparatorTorusPieces HyperellipticQuotientG9SeparatorSquareWord
open HyperellipticQuotientG9SeparatorProjectedBoundary HyperellipticQuotientG9SeparatorGeneratorMarks
open HyperellipticQuotientG9SeparatorSewnCores HyperellipticQuotientG9SeparatorCorePeriods
open HyperellipticQuotientG9SeparatorGeneratorOrientation

variable {X : GenusTwo} {P : CrossingPair X} {U : Set X.val.carrier}

private def chooseLoop {Y : Type*} [TopologicalSpace Y] (flip : Bool) {x : Y} (p : Path x x) : Path x x :=
  if flip then p.symm else p

private theorem chooseLoop_apply {Y : Type*} [TopologicalSpace Y] (flip : Bool) {x : Y} (p : Path x x)
    (t : unitInterval) : chooseLoop flip p t = p (chooseTime flip t) := by
  cases flip <;> rfl

private theorem exists_choice {Y : Type*} [TopologicalSpace Y] {x : Y} {p q : Path x x}
    (h : p.Homotopic q ∨ p.Homotopic q.symm) :
    ∃ flip : Bool, p.Homotopic (chooseLoop flip q) := by
  rcases h with h | h
  · exact ⟨false, h⟩
  · exact ⟨true, h⟩

private theorem project_arrange {A : Set X.val.carrier} (E : A ≃ₜ squareTorus) (a b : Bool)
    (z : squareTorus) :
    projectModel (E.trans (arrange a b).symm) z = projectModel E (arrange a b z) := by
  change (E.symm ((arrange a b).symm.symm z)).val = (E.symm (arrange a b z)).val
  rw [Homeomorph.symm_symm]

/-- The chart can use the prescribed crossing periods in the prescribed
order and orientation, up to based homotopy. -/
theorem exists_oriented_sewn_chart (M : MarkedOverlap P U) (a b : Path P.center P.center)
    (ha : range a = range P.first.path) (hb : range b = range P.second.path)
    (hai : InjOn a {t | (t : ℝ) < 1}) (hbi : InjOn b {t | (t : ℝ) < 1}) :
    ∃ (E : region M ≃ₜ squareTorus) (hbase : P.center = projectModel E (squareBase 1)),
      a.Homotopic ((projectPath E horizontal).cast hbase hbase) ∧
      b.Homotopic ((projectPath E vertical).cast hbase hbase) := by
  obtain ⟨E, hE, hv, hh⟩ := exists_sewn_core_chart M
  let v := (projectPath E vertical).cast hE.symm hE.symm
  let h := (projectPath E horizontal).cast hE.symm hE.symm
  obtain ⟨hhi, hvi⟩ := projected_generators_embedded E
  obtain ⟨ε, hε⟩ := exists_choice (core_periods M.first a v ha.subset hv hai hvi)
  obtain ⟨δ, hδ⟩ := exists_choice (core_periods M.second b h hb.subset hh hbi hhi)
  let F := E.trans (arrange ε δ).symm
  have hproj (z : squareTorus) : projectModel F z = projectModel E (arrange ε δ z) :=
    project_arrange (X := X) E ε δ z
  have hf : P.center = projectModel F (squareBase 1) := by
    rw [hproj, arrange_base]
    exact hE.symm
  have hfirst : (projectPath F horizontal).cast hf hf = chooseLoop ε v := by
    apply Path.ext
    funext t
    change ((projectPath F horizontal).cast hf hf) t = chooseLoop ε v t
    rw [chooseLoop_apply]
    change projectModel F (horizontal t) = projectModel E (vertical (chooseTime ε t))
    rw [hproj, arrange_horizontal]
  have hsecond : (projectPath F vertical).cast hf hf = chooseLoop δ h := by
    apply Path.ext
    funext t
    change ((projectPath F vertical).cast hf hf) t = chooseLoop δ h t
    rw [chooseLoop_apply]
    change projectModel F (vertical t) = projectModel E (horizontal (chooseTime δ t))
    rw [hproj, arrange_vertical]
  exact ⟨F, hf, hfirst.symm ▸ hε, hsecond.symm ▸ hδ⟩

end Bolza.HyperellipticQuotientG9SeparatorOrientedSewnChart
