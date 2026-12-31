/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.GlobalTrial
public import Mathlib.Geometry.Manifold.ChartedSpace

@[expose] public section
noncomputable section
namespace Bolza.CurveAtlas
open Complex Topology TopologicalSpace
open scoped ContDiff Topology
open GluedCurve

/-- Labels retain an actual unbranched center, so its parameter domain is nonempty. -/
inductive Kind where
  | zero
  | root (r : ℂ) (hr : r ^ 4 = 1)
  | graph (p : Affine) (hy : p.val.2 ≠ 0)

def locus : Kind → Opens Affine
  | .zero => ⟨{p | p.val.1 ∈ BranchChart.baseDomain}, BranchChart.locus_relatively_open⟩
  | .root r _ => ⟨{p | p.val.1 ∈ FiniteBranch.baseDomain r}, FiniteBranch.locus_relatively_open r⟩
  | .graph p _ => ⟨{q | q.val ∈ UnbranchedChart.pointDomain p.val.2}, UnbranchedChart.locus_relatively_open _⟩

def parameters : Kind → Opens ℂ
  | .zero => ⟨BranchChart.parameterDomain, BranchChart.parameter_open⟩
  | .root r _ => ⟨FiniteBranch.parameterDomain r, FiniteBranch.parameter_open r⟩
  | .graph p _ => ⟨UnbranchedChart.baseDomain p.val.2, UnbranchedChart.base_open _⟩

theorem parameters_nonempty (k : Kind) : Nonempty (parameters k) := by
  cases k with
  | zero => exact ⟨⟨0, BranchChart.zero_in_domain⟩⟩
  | root r hr => exact ⟨⟨0, FiniteBranch.zero_in_domain r hr⟩⟩
  | graph p hy => exact ⟨⟨p.val.1, UnbranchedChart.center_in_domain _ _ p.property hy⟩⟩

/-- Change only the nested subtype representation of an actual affine locus. -/
def flatten (L : Set (ℂ × ℂ)) (hL : ∀ p ∈ L, InfinityChart.curve p) :
    {p : Affine | p.val ∈ L} ≃ₜ L where
  toFun p := ⟨p.val.val, p.property⟩
  invFun p := ⟨⟨p.val, hL p.val p.property⟩, p.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_subtypeVal.comp continuous_subtypeVal).subtype_mk _
  continuous_invFun := (continuous_subtypeVal.subtype_mk _).subtype_mk _

def localHomeo : (k : Kind) → (locus k) ≃ₜ (parameters k)
  | .zero =>
    (Homeomorph.setCongr (by ext p; exact ⟨fun h => ⟨p.property, h⟩, fun h => h.2⟩)).trans
      ((flatten BranchChart.affineLocus (fun _ h => h.1)).trans BranchChart.chart.symm)
  | .root r hr =>
    (Homeomorph.setCongr (by ext p; exact ⟨fun h => ⟨p.property, h⟩, fun h => h.2⟩)).trans
      ((flatten (FiniteBranch.affineLocus r) (fun _ h => h.1)).trans (FiniteBranch.chart r hr).symm)
  | .graph p hy =>
    (Homeomorph.setCongr (by ext q; exact ⟨fun h => ⟨q.property, h⟩, fun h => h.2⟩)).trans
      ((flatten (UnbranchedChart.affineLocus p.val.2) (fun _ h => h.1)).trans
        (UnbranchedChart.chart p.val.2 hy).symm)

/-- Actual affine chart, obtained from the checked open-subspace homeomorphism. -/
def affineChart (k : Kind) : OpenPartialHomeomorph Affine ℂ :=
  ((localHomeo k).toOpenPartialHomeomorph.trans
    ((parameters k).openPartialHomeomorphSubtypeCoe (parameters_nonempty k))).lift_openEmbedding
      (locus k).isOpen.isOpenEmbedding_subtypeVal

theorem affine_source (k : Kind) : (affineChart k).source = locus k := by
  simp [affineChart]

theorem affine_target (k : Kind) : (affineChart k).target = parameters k := by
  simp [affineChart]

/-- Promote through the actual canonical open embedding, keeping the complex target. -/
def chart (i : Bool) (k : Kind) : OpenPartialHomeomorph Space ℂ :=
  (affineChart k).lift_openEmbedding (inclusion_openEmbedding i)

theorem chart_source (i : Bool) (k : Kind) :
    (chart i k).source = inclusion i '' (locus k) := by
  simp [chart, affine_source]

theorem chart_target (i : Bool) (k : Kind) : (chart i k).target = parameters k := by
  simp [chart, affine_target]

theorem chart_apply (i : Bool) (k : Kind) (p : Affine) :
    chart i k (inclusion i p) = affineChart k p :=
  OpenPartialHomeomorph.lift_openEmbedding_apply _ _

theorem affine_cover (p : Affine) : ∃ k : Kind, p ∈ locus k := by
  rcases UnbranchedChart.affine_coverage p.val p.property with h | ⟨r, hr, h⟩ | ⟨b, hb, h⟩
  · exact ⟨.zero, h.2⟩
  · exact ⟨.root r hr, h.2⟩
  · -- Use the point itself as center; its y is nonzero on the selected graph sheet.
    have hy : p.val.2 ≠ 0 := by
      rw [UnbranchedChart.sheet_identity b hb _ h]
      exact mul_ne_zero hb (UnbranchedChart.unitRoot_nonzero _ _)
    exact ⟨.graph p hy, (UnbranchedChart.center_mem _ _ p.property hy).2⟩

theorem cover (p : Space) : ∃ (i : Bool) (k : Kind), p ∈ (chart i k).source := by
  obtain ⟨i, a, rfl⟩ := inclusion_cover p
  obtain ⟨k, hk⟩ := affine_cover a
  exact ⟨i, k, by rw [chart_source]; exact ⟨a, hk, rfl⟩⟩

def atlasSet : Set (OpenPartialHomeomorph Space ℂ) := {e | ∃ i k, e = chart i k}

def preferred (p : Space) : OpenPartialHomeomorph Space ℂ :=
  chart (Classical.choose (cover p)) (Classical.choose (Classical.choose_spec (cover p)))

theorem preferred_source (p : Space) : p ∈ (preferred p).source :=
  Classical.choose_spec (Classical.choose_spec (cover p))

theorem preferred_mem (p : Space) : preferred p ∈ atlasSet :=
  ⟨_, _, rfl⟩

/-- The complex charted-space structure is constructed from actual coverage.
Analytic compatibility is a separate proposition, not a field assumed here. -/
def chartedSpace : ChartedSpace ℂ Space where
  atlas := atlasSet
  chartAt := preferred
  mem_chart_source := preferred_source
  chart_mem_atlas := preferred_mem

attribute [instance] chartedSpace

theorem chart_mem (i : Bool) (k : Kind) : chart i k ∈ atlas ℂ Space := ⟨i, k, rfl⟩

/-- The zero chart in the second copy genuinely contains the added infinity point. -/
theorem infinity_chart : infinity ∈ (chart true .zero).source := by
  rw [chart_source]
  refine ⟨⟨(0, 0), by norm_num [InfinityChart.curve]⟩, ?_, rfl⟩
  change (0 : ℂ) ∈ BranchChart.baseDomain
  simp [BranchChart.baseDomain]

theorem topology_model : CompactSpace Space ∧ T2Space Space ∧
    (∀ p : Space, ∃ e ∈ atlas ℂ Space, p ∈ e.source) ∧
    infinity ∈ (chart true .zero).source := by
  refine ⟨CurveTopology.compact_space, CurveTopology.hausdorff_space, ?_, infinity_chart⟩
  intro p
  obtain ⟨i, k, hk⟩ := cover p
  exact ⟨chart i k, chart_mem i k, hk⟩

/-- Literal ambient representatives of the coordinate and parameter maps. -/
def coordinate : Kind → (ℂ × ℂ) → ℂ
  | .zero => BranchChart.coordinate
  | .root r _ => FiniteBranch.coordinate r
  | .graph _ _ => Prod.fst

def parameter : Kind → ℂ → (ℂ × ℂ)
  | .zero => BranchChart.parametrization
  | .root r _ => FiniteBranch.parametrization r
  | .graph p _ => UnbranchedChart.parametrization p.val.2

theorem parameter_on_curve (k : Kind) (z : ℂ) (hz : z ∈ parameters k) :
    InfinityChart.curve (parameter k z) := by
  cases k with
  | zero => exact (BranchChart.parameter_on_curve z hz).1
  | root r hr => exact (FiniteBranch.parameter_on_curve r z hr hz).1
  | graph p hy => exact (UnbranchedChart.parameter_on_curve p.val.2 hy z hz).1

theorem local_coordinate (k : Kind) (p : locus k) :
    (localHomeo k p).val = coordinate k p.val.val := by cases k <;> rfl

theorem local_parameter (k : Kind) (z : parameters k) :
    ((localHomeo k).symm z).val.val = parameter k z := by cases k <;> rfl

theorem affine_at (k : Kind) (p : locus k) :
    affineChart k p.val = coordinate k p.val.val := by
  rw [affineChart, OpenPartialHomeomorph.lift_openEmbedding_apply]
  exact local_coordinate k p

theorem affine_inverse (k : Kind) (z : parameters k) :
    (affineChart k).symm z = ((localHomeo k).symm z).val := by
  have he : affineChart k ((localHomeo k).symm z).val = z.val := by
    rw [affine_at]
    rw [← local_coordinate k ((localHomeo k).symm z), Homeomorph.apply_symm_apply]
  have hs : ((localHomeo k).symm z).val ∈ (affineChart k).source := by
    rw [affine_source]; exact ((localHomeo k).symm z).property
  rw [← he]
  exact (affineChart k).left_inv hs

theorem chart_inverse (i : Bool) (k : Kind) (z : ℂ) (hz : z ∈ parameters k) :
    (chart i k).symm z = inclusion i ⟨parameter k z, parameter_on_curve k z hz⟩ := by
  change inclusion i ((affineChart k).symm z) = _
  rw [affine_inverse k ⟨z, hz⟩]
  congr 1
  apply Subtype.ext
  exact local_parameter k ⟨z, hz⟩

theorem analytic_parameter (k : Kind) (z : ℂ) (hz : z ∈ parameters k) :
    ContDiffAt ℂ ω (parameter k) z := by
  cases k with
  | zero => exact BranchChart.analytic_parameter z hz
  | root r hr => exact FiniteBranch.analytic_parameter r z hz
  | graph p hy => exact UnbranchedChart.analytic_parameter p.val.2 z hz

theorem analytic_coordinate (k : Kind) (p : Affine) (hp : p ∈ locus k) :
    ContDiffAt ℂ ω (coordinate k) p.val := by
  cases k with
  | zero => exact BranchChart.analytic_coordinate p.val ⟨p.property, hp⟩
  | root r hr => exact FiniteBranch.analytic_coordinate r p.val ⟨p.property, hp⟩
  | graph p hy => exact contDiffAt_fst

/-- Exact expression of the already descended global trial in every promoted chart. -/
theorem trial_in_chart {J : Type*} (s : Finset J) (coef : J → ℝ) (a b : J → ℕ)
    (c : J → Fin 2) (i : Bool) (k : Kind) (z : ℂ) (hz : z ∈ parameters k) :
    GlobalTrial.trial s coef a b c ((chart i k).symm z) =
      BranchChart.affineTrial s coef a b c (parameter k z) := by
  rw [chart_inverse i k z hz, GlobalTrial.restriction]

/-- Nonzero actual chart evaluation; this uses the promoted chart itself. -/
theorem branch_model :
    chart false .zero (inclusion false
      ⟨BranchChart.parametrization (1 / 2), BranchChart.nonzero_model.2.1.1⟩) = 1 / 2 := by
  rw [chart_apply]
  let p : Affine := ⟨BranchChart.parametrization (1 / 2), BranchChart.nonzero_model.2.1.1⟩
  have hp : p ∈ locus .zero := BranchChart.nonzero_model.2.1.2
  have he := affine_at .zero (⟨p, hp⟩ : locus .zero)
  change affineChart .zero p = BranchChart.coordinate (BranchChart.parametrization (1 / 2)) at he
  rw [BranchChart.coordinate_parameter] at he
  exact he

end Bolza.CurveAtlas
