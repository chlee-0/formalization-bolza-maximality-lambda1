/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.FrameRegularity
public import Mathlib.MeasureTheory.MeasurableSpace.Constructions

@[expose] public section
noncomputable section
namespace Bolza.MeasurableFrame
open Complex Topology MeasureTheory
open scoped ContDiff Topology Manifold ENNReal
open GluedCurve CurveAtlas

local notation "Ic" => 𝓘(ℝ, ℂ)

/-- Actual finite coordinate data. A value is constructed below from the checked
compact curve cover; no metric, frame or gradient correctness is assumed. -/
structure Cover where
  n : ℕ
  positive : 0 < n
  side : Fin n → Bool
  kind : Fin n → Kind
  region : Fin n → Set Space
  open_region : ∀ j, IsOpen (region j)
  sub_source : ∀ j, closure (region j) ⊆ (chart (side j) (kind j)).source
  compact_closure : ∀ j, IsCompact (closure (region j))
  covers : ∀ p : Space, ∃ j, p ∈ region j

/-- The cover comes from the actual compact analytic curve, not an extra hypothesis. -/
def canonicalCover : Cover := by
  apply Classical.choice
  obtain ⟨n, side, kind, U, hn, hU, hcover⟩ := FrameRegularity.finite_precompact_cover_fin
  exact ⟨⟨n, hn, side, kind, U, fun j => (hU j).1, fun j => (hU j).2.1,
    fun j => (hU j).2.2, hcover⟩⟩

namespace Cover

variable (C : Cover)

def cell (j : Fin C.n) : Set Space := disjointed C.region j

theorem cell_measurable (j : Fin C.n) : MeasurableSet (C.cell j) :=
  FrameRegularity.partition_measurable C.region C.open_region j

theorem cell_subset (j : Fin C.n) : C.cell j ⊆ C.region j := disjointed_le C.region j

theorem cell_disjoint : Pairwise (fun j l => Disjoint (C.cell j) (C.cell l)) :=
  disjoint_disjointed C.region

theorem cell_cover : (⋃ j, C.cell j) = Set.univ := by
  change (⋃ j, disjointed C.region j) = Set.univ
  rw [iUnion_disjointed]
  exact Set.eq_univ_of_forall (fun p => Set.mem_iUnion.mpr (C.covers p))

theorem mem_cell (p : Space) : ∃ j, p ∈ C.cell j := by
  have hp : p ∈ ⋃ j, C.cell j := by rw [C.cell_cover]; trivial
  exact Set.mem_iUnion.mp hp

theorem cell_agree {B : Type*} (f : ∀ j, C.cell j → B)
    (j l : Fin C.n) (p : Space) (hj : p ∈ C.cell j) (hl : p ∈ C.cell l) :
    f j ⟨p, hj⟩ = f l ⟨p, hl⟩ := by
  by_cases h : j = l
  · subst l; rfl
  · exact False.elim ((Set.disjoint_left.mp (C.cell_disjoint h)) hj hl)

/-- Reuse the pinned union gluing API on the derived disjoint Borel cells. -/
def glue {B : Type*} (f : ∀ j, C.cell j → B) : Space → B :=
  Set.liftCover C.cell f (C.cell_agree f) C.cell_cover

theorem glue_of_mem {B : Type*} (f : ∀ j, C.cell j → B) {j : Fin C.n} {p : Space}
    (hp : p ∈ C.cell j) : C.glue f p = f j ⟨p, hp⟩ := Set.liftCover_of_mem hp

theorem glue_measurable {B : Type*} [MeasurableSpace B] (f : ∀ j, C.cell j → B)
    (hf : ∀ j, Measurable (f j)) : Measurable (C.glue f) :=
  measurable_liftCover C.cell C.cell_measurable f hf (C.cell_agree f) C.cell_cover

/-- The continuous inclusion of a cell into its actual chart source. -/
def cellLift (j : Fin C.n) (p : C.cell j) : FrameRegularity.Patch (C.side j) (C.kind j) :=
  ⟨p.val, C.sub_source j (subset_closure (C.cell_subset j p.property))⟩

theorem cellLift_continuous (j : Fin C.n) : Continuous (C.cellLift j) :=
  continuous_subtypeVal.subtype_mk _

variable (rho : ∀ j : Fin C.n, FrameRegularity.Patch (C.side j) (C.kind j) → ℝ)

def sectionMap (l : Fin 2) : Space → TangentBundle Ic Space :=
  C.glue (fun j p => FrameRegularity.frameSection (C.side j) (C.kind j) (rho j) l (C.cellLift j p))

theorem section_of_mem (l : Fin 2) {j : Fin C.n} {p : Space} (hp : p ∈ C.cell j) :
    C.sectionMap rho l p =
      FrameRegularity.frameSection (C.side j) (C.kind j) (rho j) l (C.cellLift j ⟨p, hp⟩) :=
  C.glue_of_mem _ hp

theorem section_base (l : Fin 2) (p : Space) : (C.sectionMap rho l p).proj = p := by
  obtain ⟨j, hp⟩ := C.mem_cell p
  rw [C.section_of_mem rho l hp]
  rfl

/-- The field is the fiber component of a bundle map with proved basepoint p. -/
def field (l : Fin 2) (p : Space) : TangentSpace Ic p := (C.sectionMap rho l p).2

theorem field_of_mem (l : Fin 2) {j : Fin C.n} {p : Space} (hp : p ∈ C.cell j) :
    C.field rho l p = LocalConformalFrame.frame (C.side j) (C.kind j) p
      (C.cellLift j ⟨p, hp⟩).property (rho j (C.cellLift j ⟨p, hp⟩)) l := by
  unfold field
  rw [C.section_of_mem rho l hp]
  rfl

theorem section_eq_field (l : Fin 2) (p : Space) :
    C.sectionMap rho l p = (⟨p, C.field rho l p⟩ : TangentBundle Ic Space) := by
  obtain ⟨j, hp⟩ := C.mem_cell p
  rw [C.section_of_mem rho l hp, C.field_of_mem rho l hp]
  rfl

/-- Measurability uses the canonical Borel structure on the actual tangent
bundle. No global continuous section or physical metric is assumed. -/
theorem section_measurable
    (hcont : ∀ j, Continuous (rho j)) (hpos : ∀ j p, 0 < rho j p) (l : Fin 2) :
    @Measurable Space (TangentBundle Ic Space) inferInstance (borel _) (C.sectionMap rho l) := by
  letI : MeasurableSpace (TangentBundle Ic Space) := borel _
  letI : BorelSpace (TangentBundle Ic Space) := ⟨rfl⟩
  exact C.glue_measurable _ (fun j =>
    ((FrameRegularity.frameSection_continuous (C.side j) (C.kind j) (rho j)
      (hcont j) (hpos j) l).comp (C.cellLift_continuous j)).measurable)

theorem field_bundled_measurable
    (hcont : ∀ j, Continuous (rho j)) (hpos : ∀ j p, 0 < rho j p) (l : Fin 2) :
    @Measurable Space (TangentBundle Ic Space) inferInstance (borel _)
      (fun p => (⟨p, C.field rho l p⟩ : TangentBundle Ic Space)) := by
  convert C.section_measurable rho hcont hpos l using 1
  exact funext (fun p => (C.section_eq_field rho l p).symm)

theorem orthonormal_on_cell (hpos : ∀ j p, 0 < rho j p)
    {j : Fin C.n} {p : Space} (hp : p ∈ C.cell j) (l m : Fin 2) :
    LocalConformalFrame.metric (C.side j) (C.kind j) p (C.cellLift j ⟨p, hp⟩).property
      (rho j (C.cellLift j ⟨p, hp⟩)) (C.field rho l p) (C.field rho m p) =
      if l = m then 1 else 0 := by
  rw [C.field_of_mem rho l hp, C.field_of_mem rho m hp]
  exact LocalConformalFrame.orthonormal _ _ _ _ _ (hpos j _) l m

theorem field_ne_zero (hpos : ∀ j p, 0 < rho j p) (l : Fin 2) (p : Space) :
    C.field rho l p ≠ 0 := by
  obtain ⟨j, hp⟩ := C.mem_cell p
  have h := C.orthonormal_on_cell rho hpos hp l l
  intro hz
  simp [hz] at h

variable {J : Type*} (s : Finset J) (a b : J → ℕ) (c : J → Fin 2)

/-- Coefficient-linear actual manifold differentials in the assembled fields. -/
def directional (l : Fin 2) : (J → ℝ) →ₗ[ℝ] (Space → ℝ) :=
  TrialDifferential.directional s a b c (C.field rho l)

theorem directional_of_mem (l : Fin 2) (coef : J → ℝ)
    {j : Fin C.n} {p : Space} (hp : p ∈ C.cell j) :
    C.directional rho s a b c l coef p =
      FrameRegularity.component s a b c (C.side j) (C.kind j) (rho j) l coef
        (C.cellLift j ⟨p, hp⟩) := by
  change TrialDifferential.differential s a b c coef p (C.field rho l p) = _
  rw [C.field_of_mem rho l hp]
  rfl

theorem directional_eq_glue (l : Fin 2) (coef : J → ℝ) :
    C.directional rho s a b c l coef = C.glue (fun j p =>
      FrameRegularity.component s a b c (C.side j) (C.kind j) (rho j) l coef
        (C.cellLift j p)) := by
  funext p
  obtain ⟨j, hp⟩ := C.mem_cell p
  rw [C.directional_of_mem rho s a b c l coef hp, C.glue_of_mem _ hp]

theorem directional_measurable (hcont : ∀ j, Continuous (rho j))
    (hpos : ∀ j p, 0 < rho j p) (l : Fin 2) (coef : J → ℝ) :
    Measurable (C.directional rho s a b c l coef) := by
  rw [C.directional_eq_glue rho s a b c l coef]
  exact C.glue_measurable _ (fun j =>
    ((FrameRegularity.component_continuous s a b c (C.side j) (C.kind j) (rho j)
      (hcont j) (hpos j) l coef).comp (C.cellLift_continuous j)).measurable)

/-- Bounds are derived on the compact containing closures, then maximized
over the finite partition. No lower density bound at chart boundaries is used. -/
theorem directional_bound (hcont : ∀ j, Continuous (rho j))
    (hpos : ∀ j p, 0 < rho j p) (l : Fin 2) (coef : J → ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ p, ‖C.directional rho s a b c l coef p‖ ≤ B := by
  choose B hBpos hB using (fun j => FrameRegularity.compact_component_bound s a b c
    (C.side j) (C.kind j) (rho j) (hcont j) (hpos j) l coef (closure (C.region j))
      (C.compact_closure j) (C.sub_source j))
  obtain ⟨R, hR⟩ := (Set.finite_range B).bddAbove
  refine ⟨max R 0, le_max_right _ _, ?_⟩
  intro p
  obtain ⟨j, hp⟩ := C.mem_cell p
  rw [C.directional_of_mem rho s a b c l coef hp]
  exact (hB j ⟨p, subset_closure (C.cell_subset j hp)⟩).trans
    ((hR ⟨j, rfl⟩).trans (le_max_left _ _))

variable (vol : Measure Space) [IsFiniteMeasure vol]

theorem directional_memLp (hcont : ∀ j, Continuous (rho j))
    (hpos : ∀ j p, 0 < rho j p) (l : Fin 2) (coef : J → ℝ) (q : ℝ≥0∞) :
    MemLp (C.directional rho s a b c l coef) q vol := by
  obtain ⟨B, _, hB⟩ := C.directional_bound rho s a b c hcont hpos l coef
  exact MemLp.of_bound (C.directional_measurable rho s a b c hcont hpos l coef).aestronglyMeasurable
    B (Filter.Eventually.of_forall hB)

/-- The same normalized coefficient consumed by the existing energy/load APIs. -/
def coefficient : (J → ℝ) →ₗ[ℝ] (Space → ℂ) :=
  TrialDifferential.complexDifferential s a b c (C.field rho 0) (C.field rho 1)

theorem coefficient_of_mem (coef : J → ℝ) {j : Fin C.n} {p : Space}
    (hp : p ∈ C.cell j) :
    C.coefficient rho s a b c coef p = LocalConformalFrame.coefficient
      (C.side j) (C.kind j) p (C.cellLift j ⟨p, hp⟩).property s a b c coef
        (rho j (C.cellLift j ⟨p, hp⟩)) := by
  change (1 / 2 : ℂ) * ((C.directional rho s a b c 0 coef p : ℂ) -
    Complex.I * (C.directional rho s a b c 1 coef p : ℂ)) = _
  rw [C.directional_of_mem rho s a b c 0 coef hp,
    C.directional_of_mem rho s a b c 1 coef hp]
  rfl

theorem coefficient_memLp (hcont : ∀ j, Continuous (rho j))
    (hpos : ∀ j p, 0 < rho j p) (coef : J → ℝ) (q : ℝ≥0∞) :
    MemLp (C.coefficient rho s a b c coef) q vol := by
  exact ((C.directional_memLp rho s a b c vol hcont hpos 0 coef q).ofReal.sub
    ((C.directional_memLp rho s a b c vol hcont hpos 1 coef q).ofReal.const_mul
      Complex.I)).const_mul (1 / 2)

theorem variation_integrable (hcont : ∀ j, Continuous (rho j))
    (hpos : ∀ j p, 0 < rho j p) (mu : Space → ℂ) (k : ℝ)
    (hmu : AEStronglyMeasurable mu vol) (hm : ∀ᵐ p ∂vol, ‖mu p‖ ≤ k)
    (u v : J → ℝ) :
    Integrable (fun p => (mu p * C.coefficient rho s a b c u p *
      C.coefficient rho s a b c v p).re) vol :=
  GradientForm.variation_integrable hmu hm
    (C.coefficient_memLp rho s a b c vol hcont hpos u 2)
    (C.coefficient_memLp rho s a b c vol hcont hpos v 2)

end Cover

/-- Nonzero global Borel sections over the actual compact curve. The
specified local density four is not identified as a hyperbolic density. -/
theorem global_frame_model (l : Fin 2) :
    @Measurable Space (TangentBundle Ic Space) inferInstance (borel _)
      (fun p => (⟨p, canonicalCover.field (fun _ _ => 4) l p⟩ : TangentBundle Ic Space)) ∧
      ∀ p, canonicalCover.field (fun _ _ => 4) l p ≠ 0 := by
  exact ⟨canonicalCover.field_bundled_measurable _ (fun _ => continuous_const)
    (by intro j p; norm_num) l,
    canonicalCover.field_ne_zero _ (by intro j p; norm_num) l⟩
end Bolza.MeasurableFrame
