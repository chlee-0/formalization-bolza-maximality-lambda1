/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.R2EOctagonBelyiSide.PeripheralPatches
public import Bolza.R2EOctagonBelyiSide.TwoPatchGeneration
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! The two R2d peripheral loops generate the fundamental group at 1/2. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.R2EOctagonBelyiSide.PeripheralGeneration

open Set Topology
open Bolza.R2CCyclicCoverIdentification.Base (U)
open Bolza.R2DCurvePeripheralMonodromy.Loops
open Bolza.R2EOctagonBelyiSide.PuncturedPlaneGenerator
open Bolza.R2EOctagonBelyiSide.PeripheralPatches

universe u v

theorem mapOfEq_loop {A : Type u} {B : Type v} [TopologicalSpace A] [TopologicalSpace B]
    (f : C(A, B)) {x : A} {y : B} (h : f x = y) (p : Path x x) :
    FundamentalGroup.mapOfEq f h (FundamentalGroup.fromPath (.mk p)) =
      FundamentalGroup.fromPath (.mk ((p.map f.continuous).cast h.symm h.symm)) := by
  rw [FundamentalGroup.mapOfEq_apply] <;> rfl

theorem loop0_re_le (s : unitInterval) : (loop0 s : ℂ).re ≤ 1 / 2 := by
  have hn : ‖(loop0 s : ℂ)‖ = (1 / 2 : ℝ) := by
    rw [coe_loop0, norm_div, norm_wave, Complex.norm_two]
  exact (Complex.re_le_norm _).trans_eq hn

theorem compress_left_loop (p : Path basePt basePt) (hp : range p ⊆ leftPatch) :
    ∃ n : ℤ, periph0 ^ n = FundamentalGroup.fromPath (.mk p) := by
  have hc_re : Continuous (fun z : U => (z : ℂ).re) :=
    Complex.continuous_re.comp continuous_subtypeVal
  obtain ⟨w, hw, hmax⟩ := (isCompact_range p.continuous).exists_isMaxOn
    (range_nonempty p) hc_re.continuousOn
  have hb : basePt ∈ range p := ⟨0, p.source⟩
  have hb_le : (1 / 2 : ℝ) ≤ (w : ℂ).re := by
    rw [← base_re]
    exact hmax hb
  let c := (w : ℂ).re
  have hc : 0 < c := (by norm_num : (0 : ℝ) < 1 / 2).trans_le hb_le
  have hlt : c < 3 / 4 := hp hw
  let f := compress c hc hlt
  have hbase : f halfPoint = basePt :=
    compress_fixes c hc hlt basePt (by rw [base_re]; exact hb_le)
  let q : Path halfPoint halfPoint := p.map forgetSecond.continuous
  have hq : ((q.map f.continuous).cast hbase.symm hbase.symm) = p := by
    apply Path.ext
    funext s
    change f (forgetSecond (p s)) = p s
    exact compress_fixes c hc hlt (p s) (hmax (mem_range_self s))
  have hg : ((halfLoop.map f.continuous).cast hbase.symm hbase.symm) = loop0 := by
    apply Path.ext
    funext s
    change f (forgetSecond (loop0 s)) = loop0 s
    exact compress_fixes c hc hlt (loop0 s) ((loop0_re_le s).trans hb_le)
  obtain ⟨n, hn⟩ := exists_zpow_halfGenerator (FundamentalGroup.fromPath (.mk q))
  have he := congrArg (FundamentalGroup.mapOfEq f hbase) hn
  rw [map_zpow] at he
  change (FundamentalGroup.mapOfEq f hbase (FundamentalGroup.fromPath (.mk halfLoop))) ^ n =
    FundamentalGroup.mapOfEq f hbase (FundamentalGroup.fromPath (.mk q)) at he
  rw [mapOfEq_loop f hbase halfLoop, hg, mapOfEq_loop f hbase q, hq] at he
  exact ⟨n, he⟩

def mirrorLoop (p : Path basePt basePt) : Path basePt basePt :=
  (p.map mirror.continuous).cast mirror_base.symm mirror_base.symm

theorem mirrorLoop_involutive (p : Path basePt basePt) : mirrorLoop (mirrorLoop p) = p := by
  apply Path.ext
  funext s
  exact mirror_involutive (p s)

theorem mirrorLoop_loop0 : mirrorLoop loop0 = loop1 := by
  apply Path.ext
  funext s
  apply Subtype.ext
  change (1 : ℂ) - (loop0 s : ℂ) = (loop1 s : ℂ)
  rw [coe_loop0, coe_loop1]

theorem compress_right_loop (p : Path basePt basePt) (hp : range p ⊆ rightPatch) :
    ∃ n : ℤ, periph1 ^ n = FundamentalGroup.fromPath (.mk p) := by
  have hq : range (mirrorLoop p) ⊆ leftPatch := by
    rintro _ ⟨s, rfl⟩
    exact hp (mem_range_self s)
  obtain ⟨n, hn⟩ := compress_left_loop (mirrorLoop p) hq
  have he := congrArg (FundamentalGroup.mapOfEq mirror mirror_base) hn
  rw [map_zpow] at he
  change (FundamentalGroup.mapOfEq mirror mirror_base (FundamentalGroup.fromPath (.mk loop0))) ^ n =
    FundamentalGroup.mapOfEq mirror mirror_base (FundamentalGroup.fromPath (.mk (mirrorLoop p))) at he
  rw [mapOfEq_loop mirror mirror_base loop0,
    mapOfEq_loop mirror mirror_base (mirrorLoop p)] at he
  change FundamentalGroup.fromPath (.mk (mirrorLoop loop0)) ^ n =
    FundamentalGroup.fromPath (.mk (mirrorLoop (mirrorLoop p))) at he
  rw [mirrorLoop_loop0, mirrorLoop_involutive] at he
  exact ⟨n, he⟩

/-- The literal two positive R2d peripheral classes generate at the literal base point. -/
theorem closure_periph0_periph1 :
    Subgroup.closure ({periph0, periph1} : Set (FundamentalGroup U basePt)) = ⊤ := by
  let S := Subgroup.closure ({periph0, periph1} : Set (FundamentalGroup U basePt))
  apply TwoPatchGeneration.eq_top_of_open_cover S leftPatch_open rightPatch_open base_left base_right
    leftPatch_pathConnected rightPatch_pathConnected patches_inter_pathConnected patches_cover
  · intro p hp
    obtain ⟨n, hn⟩ := compress_left_loop p hp
    rw [← hn]
    exact S.zpow_mem (Subgroup.subset_closure (by simp)) n
  · intro p hp
    obtain ⟨n, hn⟩ := compress_right_loop p hp
    rw [← hn]
    exact S.zpow_mem (Subgroup.subset_closure (by simp)) n

theorem fundamentalGroup_hom_ext {G : Type u} [Group G]
    (f g : FundamentalGroup U basePt →* G)
    (h₀ : f periph0 = g periph0) (h₁ : f periph1 = g periph1) : f = g := by
  apply MonoidHom.ext
  intro γ
  have hx : γ ∈ Subgroup.closure ({periph0, periph1} : Set (FundamentalGroup U basePt)) := by
    rw [closure_periph0_periph1]
    exact Subgroup.mem_top γ
  induction hx using Subgroup.closure_induction with
  | mem x hx =>
    simp only [mem_insert_iff, mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · exact h₀
    · exact h₁
  | one => simp
  | mul x y _ _ hx hy => rw [map_mul, map_mul, hx, hy]
  | inv x _ hx => rw [map_inv, map_inv, hx]

end Bolza.R2EOctagonBelyiSide.PeripheralGeneration
