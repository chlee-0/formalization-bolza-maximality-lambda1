/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.Geodesics
public import Bolza.PaperSkeleton.SystoleGeodesic.SurfaceMetric
public import Bolza.ThinPartNativeDirichlet
public import Mathlib.Topology.MetricSpace.HausdorffDistance

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.ThinBalancedCut.Distance
open PaperSkeleton.Model PaperSkeleton.Geodesics
open Set MeasureTheory Filter
open scoped ENNReal UpperHalfPlane
open ThinPartEmbeddedCollar ThinPartAmbientCharts ThinPartAmbientLengthMetric ThinPartIsometryAnalytic

def cutSet {X : Surface} (c : BalancedCut X) : Set X.carrier :=
  ⋃ i, range (c.curves i).path

theorem cutSet_compact {X : Surface} (c : BalancedCut X) : IsCompact (cutSet c) :=
  isCompact_iUnion (fun i => isCompact_range (c.curves i).path.continuous)

theorem cutSet_nonempty {X : Surface} (c : BalancedCut X) : (cutSet c).Nonempty := by
  have hc : 0 < c.count := by rcases c.count_eq with h | h <;> simp [h]
  let i : Fin c.count := ⟨0, hc⟩
  exact ⟨(c.curves i).path 0, mem_iUnion.mpr ⟨i, mem_range_self 0⟩⟩

/-- Distance to a set in the installed Riemannian metric. -/
def setDistance {X : Surface} (A : Set X.carrier) (x : X.carrier) : ℝ :=
  (@Metric.infEDist X.carrier (intrinsicPseudoMetric X) x A).toReal

theorem setDistance_measurable {X : Surface} (A : Set X.carrier) :
    Measurable (setDistance A) := by
  letI := intrinsicPseudoMetric X
  exact ENNReal.measurable_toReal.comp
    (Metric.continuous_infEDist (s := A)).measurable

theorem exists_nearest_in_set {X : Surface} {A : Set X.carrier}
    (hA : IsCompact A) (hne : A.Nonempty) (x : X.carrier) :
    ∃ y ∈ A, setDistance A x =
      (@edist X.carrier (intrinsicPseudoMetric X).toEDist x y).toReal := by
  letI := intrinsicPseudoMetric X
  obtain ⟨y, hy, he⟩ := hA.exists_infEDist_eq_edist hne x
  exact ⟨y, hy, congrArg ENNReal.toReal he⟩

/-- The distance to the cut is computed in the installed Riemannian metric. -/
def cutDistance {X : Surface} (c : BalancedCut X) (x : X.carrier) : ℝ :=
  setDistance (cutSet c) x

theorem cutDistance_measurable {X : Surface} (c : BalancedCut X) :
    Measurable (cutDistance c) :=
  setDistance_measurable (cutSet c)

theorem exists_nearest {X : Surface} (c : BalancedCut X) (x : X.carrier) :
    ∃ y ∈ cutSet c, cutDistance c x =
      (@edist X.carrier (intrinsicPseudoMetric X).toEDist x y).toReal :=
  exists_nearest_in_set (cutSet_compact c) (cutSet_nonempty c) x

private theorem projection_edist_orbit (X : Surface) (z w : ℍ) :
    @edist X.carrier (intrinsicPseudoMetric X).toEDist (X.projection z) (X.projection w) =
      ⨅ g : X.group, edist z ((g : ℍ ≃ᵢ ℍ) w) := by
  let ha := groups_analytic X.group
  letI := emetric X.group X.disjoint ha
  letI := intrinsicPseudoMetric X
  have hq : Isometry X.quotient := PaperSkeleton.SystoleGeodesic.SurfaceMetric.quotient_isometry X
  rw [← X.projection_eq z, ← X.projection_eq w, hq.edist_eq, projection_edist X.group X.disjoint ha]

private theorem physical_edist_ne_top (X : Surface) (x y : X.carrier) :
    @edist X.carrier (intrinsicPseudoMetric X).toEDist x y ≠ ⊤ := by
  obtain ⟨z, rfl⟩ := projection_surjective X x
  obtain ⟨w, rfl⟩ := projection_surjective X y
  rw [projection_edist_orbit]
  exact ((iInf_le _ (1 : X.group)).trans_lt (edist_lt_top z _)).ne

/-- A closest point in a compact set lifts at the original intrinsic distance. -/
theorem exists_nearest_lift_in_set {X : Surface} {A : Set X.carrier}
    (hA : IsCompact A) (hne : A.Nonempty) (z : ℍ) :
    ∃ w : ℍ, X.projection w ∈ A ∧ setDistance A (X.projection z) = dist z w := by
  obtain ⟨y, hy, hd⟩ := exists_nearest_in_set hA hne (X.projection z)
  obtain ⟨w, rfl⟩ := projection_surjective X y
  obtain ⟨g, hg⟩ := ThinPartNativeDirichlet.closest_orbit X.group X.disjoint w z
  let u := (g : ℍ ≃ᵢ ℍ) w
  have hup : X.projection u = X.projection w := by
    rw [← X.projection_eq u, ← X.projection_eq w,
      show ambientProjection X.group u = ambientProjection X.group w from
        projection_invariant X.group g w]
  refine ⟨u, hup.symm ▸ hy, ?_⟩
  have he : (⨅ k : X.group, edist z ((k : ℍ ≃ᵢ ℍ) w)) = edist z u := by
    refine le_antisymm (iInf_le _ g) (le_iInf fun k => ?_)
    simpa only [edist_dist] using ENNReal.ofReal_le_ofReal (hg k)
  rw [hd, projection_edist_orbit, he, edist_dist, ENNReal.toReal_ofReal dist_nonneg]

/-- Distance to a nonempty compact set inherits the unit slope bound. -/
theorem setDistance_le_add {X : Surface} {A : Set X.carrier}
    (hA : IsCompact A) (hne : A.Nonempty) (x y : X.carrier) :
    setDistance A x ≤ setDistance A y +
      (@edist X.carrier (intrinsicPseudoMetric X).toEDist x y).toReal := by
  let dX := @edist X.carrier (intrinsicPseudoMetric X).toEDist
  obtain ⟨z, hz, hzy⟩ := exists_nearest_in_set hA hne y
  have hx : @Metric.infEDist X.carrier (intrinsicPseudoMetric X) x A ≤ dX x z :=
    @Metric.infEDist_le_edist_of_mem X.carrier (intrinsicPseudoMetric X) x z A hz
  have hxy : dX x z ≤ dX x y + dX y z := (intrinsicPseudoMetric X).edist_triangle x y z
  have hfinite : dX x y + dX y z ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨physical_edist_ne_top X x y, physical_edist_ne_top X y z⟩
  have hbound := ENNReal.toReal_mono hfinite (hx.trans hxy)
  rw [ENNReal.toReal_add (physical_edist_ne_top X x y) (physical_edist_ne_top X y z)] at hbound
  calc
    setDistance A x ≤ (dX x y).toReal + (dX y z).toReal := hbound
    _ = setDistance A y + (dX x y).toReal := by rw [add_comm, hzy]

/-- The upstairs metric bounds the distance to a set containing the projected point. -/
theorem setDistance_le_lift_dist {X : Surface} {A : Set X.carrier} (z w : ℍ)
    (hw : X.projection w ∈ A) :
    setDistance A (X.projection z) ≤ dist z w := by
  let dX := @edist X.carrier (intrinsicPseudoMetric X).toEDist
  have hproj := iInf_le (fun g : X.group => edist z ((g : ℍ ≃ᵢ ℍ) w)) 1
  have hproj' : dX (X.projection z) (X.projection w) ≤ edist z w := by
    dsimp only [dX]
    rw [projection_edist_orbit]
    simpa only [OneMemClass.coe_one, IsometryEquiv.coe_one, id_eq] using hproj
  have hcut :
      @Metric.infEDist X.carrier (intrinsicPseudoMetric X) (X.projection z) A ≤
        dX (X.projection z) (X.projection w) :=
    @Metric.infEDist_le_edist_of_mem X.carrier (intrinsicPseudoMetric X)
      (X.projection z) (X.projection w) A hw
  have h := ENNReal.toReal_mono (edist_lt_top z w).ne (hcut.trans hproj')
  rw [edist_dist, ENNReal.toReal_ofReal dist_nonneg] at h
  exact h

/-- A closest cut point has a lift that realizes the original intrinsic distance. -/
theorem exists_nearest_lift {X : Surface} (c : BalancedCut X) (z : ℍ) :
    ∃ w : ℍ, X.projection w ∈ cutSet c ∧ cutDistance c (X.projection z) = dist z w :=
  exists_nearest_lift_in_set (cutSet_compact c) (cutSet_nonempty c) z

/-- The distance to the cut inherits the unit slope bound of the physical distance. -/
theorem cutDistance_le_add {X : Surface} (c : BalancedCut X) (x y : X.carrier) :
    cutDistance c x ≤ cutDistance c y +
      (@edist X.carrier (intrinsicPseudoMetric X).toEDist x y).toReal :=
  setDistance_le_add (cutSet_compact c) (cutSet_nonempty c) x y

/-- The upstairs metric provides the upper bound for any projected cut point. -/
theorem cutDistance_le_lift_dist {X : Surface} (c : BalancedCut X) (z w : ℍ)
    (hw : X.projection w ∈ cutSet c) :
    cutDistance c (X.projection z) ≤ dist z w :=
  setDistance_le_lift_dist z w hw

theorem cutDistance_pos {X : Surface} (c : BalancedCut X) (b : Bool) {x : X.carrier}
    (hx : x ∈ c.side b) : 0 < cutDistance c x := by
  letI : EMetricSpace X.carrier := intrinsicMetric X
  obtain ⟨y, hy, he⟩ := exists_nearest c x
  have hout : x ∉ cutSet c := by
    change x ∈ (cutSet c)ᶜ
    rw [show (cutSet c)ᶜ = c.side false ∪ c.side true from c.complement.symm]
    cases b
    · exact Or.inl hx
    · exact Or.inr hx
  have hxy : x ≠ y := fun h => hout (h.symm ▸ hy)
  rw [he]
  exact ENNReal.toReal_pos (fun he => hxy (edist_eq_zero.mp he)) (physical_edist_ne_top X x y)

/-- Domination of the pushforward of one side's area by the radial Fermi measure. -/
def SideAreaBound {X : Surface} (c : BalancedCut X) (b : Bool) : Prop :=
  ∀ g : ℝ → ℝ≥0∞, Measurable g →
    (∫⁻ x in c.side b, g (cutDistance c x) ∂PaperSkeleton.Model.volume X) ≤
      ENNReal.ofReal c.total *
        ∫⁻ r in Ioi (0 : ℝ), g r * ENNReal.ofReal (Real.cosh r)

/-- The manuscript trial with its saturated part and extension by zero. -/
def sideTrial {X : Surface} (c : BalancedCut X) (b : Bool) (W : ℝ) (x : X.carrier) : ℝ := by
  classical
  exact if x ∈ c.side b then Real.sin (Real.pi * min (cutDistance c x) W / (2 * W)) else 0

theorem sideTrial_measurable {X : Surface} (c : BalancedCut X) (b : Bool) (W : ℝ) :
    Measurable (sideTrial c b W) := by
  classical
  apply Measurable.ite (c.openSide b).measurableSet _ measurable_const
  exact Real.continuous_sin.measurable.comp
    ((measurable_const.mul ((cutDistance_measurable c).min measurable_const)).div measurable_const)

private theorem surface_volume_finite (X : Surface) :
    IsFiniteMeasure (PaperSkeleton.Model.volume X) := by
  letI : CompactSpace (Ambient X.group) := X.quotient.symm.compactSpace
  letI := ThinPartUniformizingAction.finite_volume X.group X.disjoint (groups_analytic X.group)
  have hp := ThinPartSourceVolume.measurePreserving X.group X.disjoint X.projection X.quotient
    X.projection_eq X.localDiffeo X.pullback
  rw [show PaperSkeleton.Model.volume X = ThinPartSourceVolume.metricVolume X.group X.disjoint
    X.quotient from ThinPartSourceAtlasVolume.atlasVolume_eq X.group X.disjoint X.projection
      X.quotient X.projection_eq X.localDiffeo X.pullback, ← hp.map_eq]
  exact Measure.isFiniteMeasure_map (ThinPartAmbientVolume.metricVolume X.group X.disjoint)
    X.quotient

/-- The literal side trial is an admissible scalar L2 value on the actual atlas measure. -/
theorem sideTrial_memLp {X : Surface} (c : BalancedCut X) (b : Bool) (W : ℝ) :
    MemLp (sideTrial c b W) 2 (PaperSkeleton.Model.volume X) := by
  letI := surface_volume_finite X
  refine MemLp.of_bound (sideTrial_measurable c b W).aestronglyMeasurable 1
    (Eventually.of_forall fun x => ?_)
  classical
  by_cases hx : x ∈ c.side b
  · rw [sideTrial, if_pos hx, Real.norm_eq_abs]
    exact Real.abs_sin_le_one _
  · rw [sideTrial, if_neg hx, norm_zero]
    exact zero_le_one

/-- The genuine L2 class of the source's bounded side trial. -/
def sideTrialLp {X : Surface} (c : BalancedCut X) (b : Bool) (W : ℝ) :
    Lp ℝ 2 (PaperSkeleton.Model.volume X) :=
  (sideTrial_memLp c b W).toLp (sideTrial c b W)

theorem sideTrialLp_ae {X : Surface} (c : BalancedCut X) (b : Bool) (W : ℝ) :
    sideTrialLp c b W =ᵐ[PaperSkeleton.Model.volume X] sideTrial c b W :=
  (sideTrial_memLp c b W).coeFn_toLp

theorem sideTrial_disjoint {X : Surface} (c : BalancedCut X) (W : ℝ) (x : X.carrier) :
    sideTrial c false W x = 0 ∨ sideTrial c true W x = 0 := by
  classical
  by_cases h : x ∈ c.side false
  · have ht : x ∉ c.side true := fun ht => Set.disjoint_left.mp c.sides_disjoint h ht
    exact Or.inr (by rw [sideTrial, if_neg ht])
  · exact Or.inl (by rw [sideTrial, if_neg h])

end Bolza.ThinBalancedCut.Distance

#print axioms Bolza.ThinBalancedCut.Distance.setDistance_measurable
#print axioms Bolza.ThinBalancedCut.Distance.exists_nearest_in_set
#print axioms Bolza.ThinBalancedCut.Distance.exists_nearest_lift_in_set
#print axioms Bolza.ThinBalancedCut.Distance.setDistance_le_add
#print axioms Bolza.ThinBalancedCut.Distance.setDistance_le_lift_dist
