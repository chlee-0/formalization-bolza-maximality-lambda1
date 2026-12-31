/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.LocalConformalFrame
public import Mathlib.Topology.Separation.Regular
public import Mathlib.Topology.Order.Compact
public import Mathlib.Order.Disjointed

@[expose] public section
noncomputable section
namespace Bolza.FrameRegularity
open Complex Topology MeasureTheory
open scoped ContDiff Topology Manifold ENNReal
open GluedCurve CurveAtlas

local notation "Ic" => 𝓘(ℝ, ℂ)
local notation "R" => 𝓘(ℝ, ℝ)

/-- The actual open source of one of the constructed curve charts. -/
abbrev Patch (i : Bool) (k : Kind) := {p : Space // p ∈ (chart i k).source}

/-- A local frame as a section into the actual tangent bundle. -/
def frameSection (i : Bool) (k : Kind) (rho : Patch i k → ℝ) (j : Fin 2)
    (p : Patch i k) : TangentBundle Ic Space :=
  ⟨p.val, LocalConformalFrame.frame i k p.val p.property (rho p) j⟩

/-- The input to the inverse chart's actual tangent map. -/
def modelInput (i : Bool) (k : Kind) (rho : Patch i k → ℝ) (j : Fin 2)
    (p : Patch i k) : TangentBundle Ic ℂ :=
  ⟨chart i k p.val, (1 / Real.sqrt (rho p) : ℝ) • Complex.orthonormalBasisOneI j⟩

theorem section_formula (i : Bool) (k : Kind) (rho : Patch i k → ℝ) (j : Fin 2)
    (p : Patch i k) :
    frameSection i k rho j p =
      tangentMap Ic Ic (chart i k).symm (modelInput i k rho j p) := by
  change (⟨p.val, mfderiv Ic Ic (chart i k).symm (chart i k p.val)
      ((1 / Real.sqrt (rho p) : ℝ) • Complex.orthonormalBasisOneI j)⟩ : TangentBundle Ic Space) =
    ⟨(chart i k).symm (chart i k p.val), mfderiv Ic Ic (chart i k).symm (chart i k p.val)
      ((1 / Real.sqrt (rho p) : ℝ) • Complex.orthonormalBasisOneI j)⟩
  rw [(chart i k).left_inv p.property]

theorem modelInput_continuous (i : Bool) (k : Kind) (rho : Patch i k → ℝ)
    (hcont : Continuous rho) (hpos : ∀ p, 0 < rho p) (j : Fin 2) :
    Continuous (modelInput i k rho j) := by
  have hx : Continuous (fun p : Patch i k => chart i k p.val) :=
    (chart i k).continuousOn.domRestrict
  have hs : Continuous (fun p : Patch i k => (1 / Real.sqrt (rho p) : ℝ)) :=
    continuous_const.div hcont.sqrt (fun p => ne_of_gt (Real.sqrt_pos.mpr (hpos p)))
  exact (tangentBundleModelSpaceHomeomorph Ic).symm.continuous.comp
    (hx.prodMk (hs.smul continuous_const))

/-- The inverse tangent map is continuous for any continuous model input
whose actual basepoint is the chart coordinate of the source point. -/
theorem inverse_tangent_continuous (i : Bool) (k : Kind)
    (F : Patch i k → TangentBundle Ic ℂ) (hF : Continuous F)
    (hbase : ∀ p, (F p).proj = chart i k p.val) :
    Continuous (fun p => tangentMap Ic Ic (chart i k).symm (F p)) := by
  have h (p : Patch i k) : ContinuousAt (tangentMap Ic Ic (chart i k).symm) (F p) := by
    have hp : (F p).proj ∈ (chart i k).target := by
      rw [hbase p]
      exact (chart i k).map_source p.property
    exact (contMDiffAt_symm_of_mem_maximalAtlas
      (IsManifold.subset_maximalAtlas (I := Ic) (n := ω) (chart_mem i k)) hp).continuousAt_tangentMap
        (by simp : (1 : ℕ∞ω) ≤ ω)
  rw [continuous_iff_continuousAt]
  intro p
  exact (h p).comp hF.continuousAt

/-- Local frame continuity is derived from the actual inverse tangent map;
no global continuous orthonormal field is assumed. -/
theorem frameSection_continuous (i : Bool) (k : Kind) (rho : Patch i k → ℝ)
    (hcont : Continuous rho) (hpos : ∀ p, 0 < rho p) (j : Fin 2) :
    Continuous (frameSection i k rho j) := by
  have ht := inverse_tangent_continuous i k (modelInput i k rho j)
    (modelInput_continuous i k rho hcont hpos j) (fun _ => rfl)
  exact ht.congr (fun p => (section_formula i k rho j p).symm)

variable {J : Type*} (s : Finset J) (a b : J → ℕ) (c : J → Fin 2)

/-- The actual trial differential evaluated on the local frame. -/
def component (i : Bool) (k : Kind) (rho : Patch i k → ℝ) (j : Fin 2)
    (coef : J → ℝ) (p : Patch i k) : ℝ :=
  TrialDifferential.differential s a b c coef p.val
    (LocalConformalFrame.frame i k p.val p.property (rho p) j)

theorem component_continuous (i : Bool) (k : Kind) (rho : Patch i k → ℝ)
    (hcont : Continuous rho) (hpos : ∀ p, 0 < rho p) (j : Fin 2) (coef : J → ℝ) :
    Continuous (component s a b c i k rho j coef) := by
  have h := (tangentBundleModelSpaceHomeomorph R).continuous.comp
    ((TrialDifferential.tangent_continuous s a b c coef).comp
      (frameSection_continuous i k rho hcont hpos j))
  exact continuous_snd.comp h

theorem coefficient_continuous (i : Bool) (k : Kind) (rho : Patch i k → ℝ)
    (hcont : Continuous rho) (hpos : ∀ p, 0 < rho p) (coef : J → ℝ) :
    Continuous (fun p : Patch i k =>
      LocalConformalFrame.coefficient i k p.val p.property s a b c coef (rho p)) := by
  exact ((Complex.continuous_ofReal.comp
    (component_continuous s a b c i k rho hcont hpos 0 coef)).sub
      ((Complex.continuous_ofReal.comp
        (component_continuous s a b c i k rho hcont hpos 1 coef)).const_mul Complex.I)).const_mul
          (1 / 2 : ℂ)

/-- Compactness/regularity refines an actual chart source around its point. -/
theorem precompact_in_source (i : Bool) (k : Kind) (p : Space)
    (hp : p ∈ (chart i k).source) :
    ∃ U : Set Space, IsOpen U ∧ p ∈ U ∧ closure U ⊆ (chart i k).source ∧
      IsCompact (closure U) := by
  obtain ⟨U, hU, hpU, hsub, hcompact⟩ := exists_open_between_and_isCompact_closure
    (isCompact_singleton : IsCompact ({p} : Set Space)) (chart i k).open_source
    (Set.singleton_subset_iff.mpr hp)
  exact ⟨U, hU, hpU (by simp), hsub, hcompact⟩

theorem precompact_neighborhood (p : Space) :
    ∃ (i : Bool) (k : Kind) (U : Set Space), IsOpen U ∧ p ∈ U ∧
      closure U ⊆ (chart i k).source ∧ IsCompact (closure U) := by
  obtain ⟨i, k, hp⟩ := CurveAtlas.cover p
  obtain ⟨U, hU⟩ := precompact_in_source i k p hp
  exact ⟨i, k, U, hU⟩

/-- A finite coordinate-patch cover of the actual compact curve. This is a
cover of surface points for frame assembly, not a cover of deformation directions. -/
theorem finite_precompact_cover :
    ∃ (t : Finset Space) (side : Space → Bool) (kind : Space → Kind) (U : Space → Set Space),
      (∀ p, IsOpen (U p) ∧ closure (U p) ⊆ (chart (side p) (kind p)).source ∧
        IsCompact (closure (U p))) ∧
      ∀ p : Space, ∃ q ∈ t, p ∈ U q := by
  choose side kind U hopen hcenter hsub hcompact using precompact_neighborhood
  have hcover : (Set.univ : Set Space) ⊆ ⋃ p, U p := by
    intro p _
    exact Set.mem_iUnion.mpr ⟨p, hcenter p⟩
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover U hopen hcover
  refine ⟨t, side, kind, U, fun p => ⟨hopen p, hsub p, hcompact p⟩, ?_⟩
  intro p
  rcases Set.mem_iUnion.mp (ht (Set.mem_univ p)) with ⟨q, hq⟩
  rcases Set.mem_iUnion.mp hq with ⟨hqt, hp⟩
  exact ⟨q, hqt, hp⟩

theorem finite_precompact_cover_fin :
    ∃ (n : ℕ) (side : Fin n → Bool) (kind : Fin n → Kind) (U : Fin n → Set Space),
      0 < n ∧
      (∀ j, IsOpen (U j) ∧ closure (U j) ⊆ (chart (side j) (kind j)).source ∧
        IsCompact (closure (U j))) ∧
      ∀ p : Space, ∃ j, p ∈ U j := by
  classical
  obtain ⟨t, side, kind, U, hU, hcover⟩ := finite_precompact_cover
  let e := (Fintype.equivFin t).symm
  have hc (p : Space) : ∃ j, p ∈ U (e j).val := by
    obtain ⟨q, hq, hp⟩ := hcover p
    exact ⟨e.symm ⟨q, hq⟩, by simpa using hp⟩
  have hn : 0 < Fintype.card t := by
    obtain ⟨j, _⟩ := hc infinity
    exact lt_of_le_of_lt (Nat.zero_le j.val) j.isLt
  exact ⟨Fintype.card t, (fun j => side (e j).val), (fun j => kind (e j).val),
    (fun j => U (e j).val), hn, (fun j => hU (e j).val), hc⟩

/-- Reuse Mathlib's disjointization induction on the finite coordinate index. -/
theorem partition_measurable {n : ℕ} (U : Fin n → Set Space)
    (hU : ∀ j, IsOpen (U j)) (j : Fin n) : MeasurableSet (disjointed U j) := by
  exact disjointedRec (fun _ _ ht => ht.diff (hU _).measurableSet) (hU j).measurableSet

/-- A derived finite Borel partition subordinate to precompact actual chart
sources. This does not yet assert measurable tangent fields or physical metrics. -/
theorem finite_borel_partition :
    ∃ (n : ℕ) (side : Fin n → Bool) (kind : Fin n → Kind) (U : Fin n → Set Space),
      0 < n ∧
      (∀ j, IsOpen (U j) ∧ closure (U j) ⊆ (chart (side j) (kind j)).source ∧
        IsCompact (closure (U j))) ∧
      (∀ j, MeasurableSet (disjointed U j)) ∧
      Pairwise (fun j l => Disjoint (disjointed U j) (disjointed U l)) ∧
      (⋃ j, disjointed U j) = Set.univ ∧ (∀ j, disjointed U j ⊆ U j) := by
  obtain ⟨n, side, kind, U, hn, hU, hcover⟩ := finite_precompact_cover_fin
  refine ⟨n, side, kind, U, hn, hU, partition_measurable U (fun j => (hU j).1),
    disjoint_disjointed U, ?_, disjointed_le U⟩
  rw [iUnion_disjointed]
  apply Set.eq_univ_of_forall
  intro p
  exact Set.mem_iUnion.mpr (hcover p)

/-- Restriction to a compact set contained in the source, not its boundary. -/
def lift (i : Bool) (k : Kind) (K : Set Space) (hK : K ⊆ (chart i k).source)
    (p : K) : Patch i k := ⟨p.val, hK p.property⟩

theorem lift_continuous (i : Bool) (k : Kind) (K : Set Space)
    (hK : K ⊆ (chart i k).source) : Continuous (lift i k K hK) :=
  continuous_subtypeVal.subtype_mk _

theorem compact_component_bound (i : Bool) (k : Kind) (rho : Patch i k → ℝ)
    (hcont : Continuous rho) (hpos : ∀ p, 0 < rho p) (j : Fin 2) (coef : J → ℝ)
    (K : Set Space) (hcompact : IsCompact K) (hK : K ⊆ (chart i k).source) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p : K, ‖component s a b c i k rho j coef (lift i k K hK p)‖ ≤ C := by
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hcompact
  have hf := (component_continuous s a b c i k rho hcont hpos j coef).comp
    (lift_continuous i k K hK)
  obtain ⟨C, hC⟩ := (isCompact_range hf.norm).bddAbove
  exact ⟨max C 0, le_max_right _ _, fun p => (hC ⟨p, rfl⟩).trans (le_max_left _ _)⟩

theorem compact_component_memLp (i : Bool) (k : Kind) (rho : Patch i k → ℝ)
    (hcont : Continuous rho) (hpos : ∀ p, 0 < rho p) (j : Fin 2) (coef : J → ℝ)
    (K : Set Space) (hcompact : IsCompact K) (hK : K ⊆ (chart i k).source)
    (vol : Measure K) [IsFiniteMeasure vol] (q : ℝ≥0∞) [Fact (1 ≤ q)] :
    MemLp (fun p : K => component s a b c i k rho j coef (lift i k K hK p)) q vol := by
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hcompact
  exact ContinuousMap.memLp (p := q) (μ := vol) ℝ
    ⟨_, (component_continuous s a b c i k rho hcont hpos j coef).comp
      (lift_continuous i k K hK)⟩

theorem compact_coefficient_memLp (i : Bool) (k : Kind) (rho : Patch i k → ℝ)
    (hcont : Continuous rho) (hpos : ∀ p, 0 < rho p) (coef : J → ℝ)
    (K : Set Space) (hcompact : IsCompact K) (hK : K ⊆ (chart i k).source)
    (vol : Measure K) [IsFiniteMeasure vol] (q : ℝ≥0∞) [Fact (1 ≤ q)] :
    MemLp (fun p : K => LocalConformalFrame.coefficient i k p.val (hK p.property)
      s a b c coef (rho (lift i k K hK p))) q vol := by
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hcompact
  exact ContinuousMap.memLp (p := q) (μ := vol) ℝ
    ⟨_, (coefficient_continuous s a b c i k rho hcont hpos coef).comp
      (lift_continuous i k K hK)⟩

/-- A positive continuous density has a derived positive lower bound on
any nonempty compact subset of the actual chart source. -/
theorem compact_density_lower (i : Bool) (k : Kind) (rho : Patch i k → ℝ)
    (hcont : Continuous rho) (hpos : ∀ p, 0 < rho p)
    (K : Set Space) (hcompact : IsCompact K) (hK : K ⊆ (chart i k).source)
    (hne : K.Nonempty) :
    ∃ eps : ℝ, 0 < eps ∧ ∀ p : K, eps ≤ rho (lift i k K hK p) := by
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hcompact
  obtain ⟨p, hp⟩ := hne
  letI : Nonempty K := ⟨⟨p, hp⟩⟩
  have hf := hcont.comp (lift_continuous i k K hK)
  obtain ⟨q, hq, hmin⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hf.continuousOn
  exact ⟨rho (lift i k K hK q), hpos _, fun r => hmin (Set.mem_univ r)⟩

/-- Genuine nonzero tangent vectors over the actual infinity chart. -/
theorem infinity_model :
    (∀ j : Fin 2, Continuous (frameSection true .zero (fun _ => 4) j)) ∧
    LocalConformalFrame.coordinates true .zero infinity infinity_chart
      ((frameSection true .zero (fun _ => 4) 0 ⟨infinity, infinity_chart⟩).2) = (1 / 2 : ℂ) := by
  exact ⟨fun j => frameSection_continuous true .zero _ continuous_const (by intro p; norm_num) j,
    LocalConformalFrame.infinity_density_four.1⟩

end Bolza.FrameRegularity
