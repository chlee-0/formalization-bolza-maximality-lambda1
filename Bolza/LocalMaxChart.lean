/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.LocalMaxChartHarmonic
public import Bolza.LocalMaxChartMember
public import Mathlib.Topology.OpenPartialHomeomorph.Basic

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Bolza.LocalMaxChart

open Set Metric WPNativeBolzaEvaluation
open LocalMaxChartHarmonic LocalMaxChartNorm LocalMaxChartMarked LocalMaxChartMember
open scoped BigOperators

local instance chartMarkedTopology : TopologicalSpace Marked := markedTopology

/-- The linear chart. The
classical local homeomorphism in Ahlfors' theorem must send a coefficient
to the identity-marked conformal class of the linear Beltrami metric.
LocalMaximalityWPChart.native_chart_named_inputs is conditional on its marked
equality. NativeMemberComparisonChart.exists_member_chart_patch supplies
local surface charts. The marked-space local inverse and the realization of
its forward map on the actual metric still need a construction. -/
def AhlforsLocalChart (G : Geometry) (hSB : S_B)
    (e : OpenPartialHomeomorph Coefficients Marked) : Prop :=
  0 ∈ e.source ∧ e 0 = basePoint G ∧
    ∀ (c : Coefficients), c ∈ e.source →
      ∀ hc : Admitted c, UniformizingRepresentative G hSB c hc (e c)

/-- The WP ball is open in the six-real coefficient topology. -/
theorem isOpen_wpBall (G : Geometry) (r : ℝ) :
    IsOpen {c : Coefficients | wpNorm G c < r} :=
  isOpen_lt (wpNorm_continuous G) continuous_const

theorem exists_wpBall_in_chart (G : Geometry) (hSB : S_B)
    (e : OpenPartialHomeomorph Coefficients Marked) (he : AhlforsLocalChart G hSB e) :
    ∃ r : ℝ, 0 < r ∧ r ≤ 2483 / 10000 ∧ {c | wpNorm G c < r} ⊆ e.source := by
  obtain ⟨ε, hε, hεsub⟩ := Metric.isOpen_iff.mp e.open_source 0 he.1
  refine ⟨min ε (2483 / 10000), lt_min hε (by norm_num), min_le_right _ _, ?_⟩
  intro c hc
  apply hεsub
  have hw : wpNorm G c < min ε (2483 / 10000) := hc
  exact mem_ball_zero_iff.mpr
    ((coordinate_norm_le G c).trans_lt (hw.trans_le (min_le_left _ _)))

/-- A positive WP coefficient ball inside the chart maps onto an open
neighborhood of the base, with a unique coefficient for every point there. -/
theorem marked_neighborhood (G : Geometry) (hSB : S_B)
    (e : OpenPartialHomeomorph Coefficients Marked) (he : AhlforsLocalChart G hSB e)
    {r : ℝ} (hr : 0 < r) (hball : {c | wpNorm G c < r} ⊆ e.source) :
    ∃ U : Set Marked, IsOpen U ∧ basePoint G ∈ U ∧
      ∀ Y ∈ U, ∃! c : Coefficients, wpNorm G c < r ∧ e c = Y := by
  refine ⟨e '' {c | wpNorm G c < r}, e.isOpen_image_of_subset_source (isOpen_wpBall G r) hball,
    ⟨0, ?_, he.2.1⟩, ?_⟩
  · simpa [wpNorm_formula] using hr
  · rintro Y ⟨c, hc, rfl⟩
    exact ⟨c, ⟨hc, rfl⟩, fun d hd => e.injOn (hball hd.1) (hball hc) hd.2⟩

/-- Transfer the marked neighborhood through an independent identification
with the genuine Teichmüller topology. -/
theorem marked_neighborhood_of_agreement (G : Geometry) (hSB : S_B)
    (e : OpenPartialHomeomorph Coefficients Marked) (he : AhlforsLocalChart G hSB e)
    {Teich : Type*} [TopologicalSpace Teich] (represent : Marked → Teich)
    (hAgree : MarkedTopologyAgreement represent)
    {r : ℝ} (hr : 0 < r) (hball : {c | wpNorm G c < r} ⊆ e.source) :
    ∃ U : Set Teich, IsOpen U ∧ represent (basePoint G) ∈ U ∧
      ∀ Y ∈ U, ∃! c : Coefficients, wpNorm G c < r ∧ represent (e c) = Y := by
  obtain ⟨V, hV, hbase, hcov⟩ := marked_neighborhood G hSB e he hr hball
  have hpre : represent ⁻¹' (represent '' V) = V := by
    ext Y
    change (represent Y ∈ represent '' V) ↔ Y ∈ V
    constructor
    · rintro ⟨Z, hZ, heq⟩
      rwa [← hAgree.1.1 heq]
    · intro hY
      exact ⟨Y, hY, rfl⟩
  have hopen : IsOpen (represent '' V) := by
    apply (hAgree.2 _).mpr
    rw [hpre]
    exact hV
  refine ⟨represent '' V, hopen, ⟨basePoint G, hbase, rfl⟩, ?_⟩
  rintro _ ⟨Y, hY, rfl⟩
  obtain ⟨c, hc, huniq⟩ := hcov Y hY
  refine ⟨c, ⟨hc.1, congrArg represent hc.2⟩, ?_⟩
  intro d hd
  exact huniq d ⟨hd.1, hAgree.1.1 hd.2⟩

/-- For every punctured WP coefficient in the chart, produce the concrete
member expected by the native comparisons and identify its marked class. -/
theorem coverage_of_chart (G : Geometry) (hSB : S_B)
    (e : OpenPartialHomeomorph Coefficients Marked) (he : AhlforsLocalChart G hSB e)
    {r : ℝ} (hr : r ≤ 2483 / 10000) (hball : {c | wpNorm G c < r} ⊆ e.source)
    (c : Coefficients) (_hpos : 0 < wpNorm G c) (hc : wpNorm G c < r) :
    ∃ m : NativeRegionTwoFamily.MemberCover G c.1 c.2 hSB (admitted_of_wpNorm_lt G c hr hc),
      memberPoint G hSB c (admitted_of_wpNorm_lt G c hr hc) m = e c :=
  member_of_representative G hSB c (admitted_of_wpNorm_lt G c hr hc) (e c)
    (he.2.2 c (hball hc) _)

/-- Every independent harmonic input of positive WP size has a native member
in the chart, expressed using the SAME normalized coefficients as the member. -/
theorem coverage_of_harmonic (G : Geometry) (hSB : S_B)
    (e : OpenPartialHomeomorph Coefficients Marked) (he : AhlforsLocalChart G hSB e)
    {r : ℝ} (hr : r ≤ 2483 / 10000) (hball : {c | wpNorm G c < r} ⊆ e.source)
    (F : WPNativeBeltramiComplex.fields G.rho)
    (hpos : 0 < harmonicNorm G F) (hsmall : harmonicNorm G F < r) :
    ∃ (c : Coefficients) (hc : Admitted c)
      (m : NativeRegionTwoFamily.MemberCover G c.1 c.2 hSB hc),
      T3QuadraticDictionary.field G (T3NativeWPUnits.normalizedDirection G c.1 c.2) = F ∧
      c ∈ e.source ∧ memberPoint G hSB c hc m = e c := by
  obtain ⟨z, hz⟩ := field_surjective G F
  obtain ⟨c, hc⟩ := normalizedDirection_surjective G z
  change T3NativeWPUnits.normalizedDirection G c.1 c.2 = z at hc
  have hF : T3QuadraticDictionary.field G (T3NativeWPUnits.normalizedDirection G c.1 c.2) = F := by
    rw [hc, hz]
  have hnorm : wpNorm G c = harmonicNorm G F := congrArg (harmonicNorm G) hF
  have hcr : wpNorm G c < r := hnorm.trans_lt hsmall
  have hcp : 0 < wpNorm G c := by simpa only [hnorm] using hpos
  obtain ⟨m, hm⟩ := coverage_of_chart G hSB e he hr hball c hcp hcr
  exact ⟨c, admitted_of_wpNorm_lt G c hr hcr, m, hF, hball hcr, hm⟩

/-- The punctured chart member in the exact unit-direction indexing of the
selected-member callers. The bound proof is interchangeable by proof irrelevance. -/
theorem coverage_along_direction (G : Geometry) (hSB : S_B)
    (e : OpenPartialHomeomorph Coefficients Marked) (he : AhlforsLocalChart G hSB e)
    {r : ℝ} (hr : r ≤ 2483 / 10000) (hball : {c | wpNorm G c < r} ⊆ e.source)
    (xh yh : Fin 3 → ℝ) (t : ℝ) (ht : 0 < t) (htr : t < r)
    (hu : TraceQuadSlot.sq xh + TraceQuadSlot.sq yh = 1) :
    ∃ (hsmall : T3NativeAnalyticInputsBoundEq.bound
        (t • T3Corrector.DT xh) (t • T3Corrector.DT yh) < 1)
      (m : NativeRegionTwoFamily.MemberCover G (t • T3Corrector.DT xh)
        (t • T3Corrector.DT yh) hSB hsmall),
      memberPoint G hSB (t • T3Corrector.DT xh, t • T3Corrector.DT yh) hsmall m =
        e (t • T3Corrector.DT xh, t • T3Corrector.DT yh) := by
  let c : Coefficients := (t • T3Corrector.DT xh, t • T3Corrector.DT yh)
  have hn : wpNorm G c = t := by
    rw [wpNorm_formula]
    change Real.sqrt (∑ i : Fin 3, (((t • T3Corrector.DT xh) i) ^ 2 +
      ((t • T3Corrector.DT yh) i) ^ 2)) = t
    rw [NativeFamilyDirection.sum_sq_scaled, NativeFamilyDirection.split_sum]
    change Real.sqrt (t ^ 2 * (TraceQuadSlot.sq xh + TraceQuadSlot.sq yh)) = t
    rw [hu, mul_one, Real.sqrt_sq ht.le]
  have hsmall : wpNorm G c < r := hn.trans_lt htr
  have hpos : 0 < wpNorm G c := by simpa only [hn] using ht
  obtain ⟨m, hm⟩ := coverage_of_chart G hSB e he hr hball c hpos hsmall
  exact ⟨admitted_of_wpNorm_lt G c hr hsmall, m, hm⟩

end Bolza.LocalMaxChart
