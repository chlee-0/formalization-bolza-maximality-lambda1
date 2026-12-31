/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.ClosedGeodesicsLoops
public import Bolza.PaperSkeleton.SystoleGeodesic.ConjugatedMetric

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.ClosedGeodesicsAxis

open Model ClosedGeodesics ClosedGeodesicsLoops Geodesics Topology Set
open scoped UpperHalfPlane MatrixGroups Manifold ContDiff ENNReal
open ThinPartEmbeddedCollar ThinPartFermi ThinPartFermiQuotient
open ThinPartAmbientCharts ThinPartUniformizingAction ThinPartIsometryAnalytic
open ThinPartConjugatedAction ThinPartMinimizingAxis ThinPartClosedLoops
open ThinPartAmbientLengthMetric

variable {X : Surface} {g : X.group}

private abbrev normalizedGroup (a : AxisData X g) := conjugated X.group (nativeSL2 a.matrix)

local notation "ℓ" => translationLength X g

private theorem normalized_period (a : AxisData X g) :
    letI : NeZero ℓ := ⟨ne_of_gt a.positive⟩
    periodGroup ℓ ≤ normalizedGroup a := by
  letI : NeZero ℓ := ⟨ne_of_gt a.positive⟩
  have h := conjugated_mem X.group (nativeSL2 a.matrix) (g : ℍ ≃ᵢ ℍ) g.property
  rw [a.conjugacy, periodMatrix_native] at h
  exact periodGroup_le_of_generator ℓ (normalizedGroup a) h

/-- The selected oriented axis in the original universal cover. -/
def axisLift (a : AxisData X g) (t : ℝ) : ℍ :=
  nativeSL2 a.matrix (lift ℓ (0, t))

theorem axisLift_dist (a : AxisData X g) (t u : ℝ) :
    dist (axisLift a t) (axisLift a u) = ℓ * |t - u| := by
  rw [axisLift, axisLift, (nativeSL2 a.matrix).dist_eq, axis_distance, abs_mul,
    abs_of_pos a.positive]

theorem axisLift_add_one (a : AxisData X g) (t : ℝ) :
    axisLift a (t + 1) = (g : ℍ ≃ᵢ ℍ) (axisLift a t) := by
  letI : NeZero ℓ := ⟨ne_of_gt a.positive⟩
  let e := nativeSL2 a.matrix
  have he : e * nativeSL2 (periodMatrix ℓ) = (g : ℍ ≃ᵢ ℍ) * e := by
    calc
      _ = e * (e⁻¹ * (g : ℍ ≃ᵢ ℍ) * e) :=
        congrArg (fun k => e * k) a.conjugacy.symm
      _ = _ := by group
  have hf := congrArg (fun k : ℍ ≃ᵢ ℍ => k (lift ℓ (0, t))) he
  change e (nativeSL2 (periodMatrix ℓ) (lift ℓ (0, t))) = (g : ℍ ≃ᵢ ℍ) (e (lift ℓ (0, t))) at hf
  rw [periodMatrix_native] at hf
  exact (congrArg e (lift_add ℓ 0 t 1)).trans hf

private def axisHomeomorph (a : AxisData X g) : Ambient (normalizedGroup a) ≃ₜ X.carrier :=
  (quotientHomeomorph X.group (nativeSL2 a.matrix)).trans X.quotient

private def normalizedLoop (a : AxisData X g) :
    letI : NeZero ℓ := ⟨ne_of_gt a.positive⟩
    Path (projectedAxis ℓ (normalizedGroup a) (normalized_period a) 0)
      (projectedAxis ℓ (normalizedGroup a) (normalized_period a) 0) := by
  letI : NeZero ℓ := ⟨ne_of_gt a.positive⟩
  exact loopPath (normalizedGroup a) (projectedAxis ℓ (normalizedGroup a) (normalized_period a))
    (projectedAxis_continuous ℓ (normalizedGroup a) (normalized_period a))
    (projectedAxis_lift_endpoints ℓ (normalizedGroup a) (normalized_period a) a.positive).1

private def axisBase (a : AxisData X g) : X.carrier :=
  letI : NeZero ℓ := ⟨ne_of_gt a.positive⟩
  axisHomeomorph a (projectedAxis ℓ (normalizedGroup a) (normalized_period a) 0)

/-- The axis descends to this actual based loop on the surface. -/
private def axisPath (a : AxisData X g) : Path (axisBase a) (axisBase a) :=
  (normalizedLoop a).map (axisHomeomorph a).continuous

private theorem axisPath_apply (a : AxisData X g) (t : unitInterval) :
    axisPath a t = X.projection (axisLift a (t : ℝ)) := by
  change X.quotient (ambientProjection X.group (axisLift a (t : ℝ))) =
    X.projection (axisLift a (t : ℝ))
  exact X.projection_eq _

private theorem axisPath_represents (a : AxisData X g) : Represents X g (axisPath a) := by
  refine ⟨⟨fun t => axisLift a (t : ℝ), ?_⟩,
    funext (fun t => (axisPath_apply a t).symm), ?_⟩
  · exact (nativeSL2 a.matrix).continuous.comp
      ((lift_continuous ℓ).comp (continuous_const.prodMk continuous_subtypeVal))
  · change axisLift a 1 = (g : ℍ ≃ᵢ ℍ) (axisLift a 0)
    simpa only [zero_add] using axisLift_add_one a 0

private theorem axisPath_variation_upper (a : AxisData X g) :
    variation X (axisPath a) ≤ ENNReal.ofReal ℓ := by
  letI : NeZero ℓ := ⟨ne_of_gt a.positive⟩
  let Γ := normalizedGroup a
  let p := a.matrix
  let h := ThinPartConjugatedAction.localDisjoint X.group (nativeSL2 p) X.disjoint
  let ha := ThinPartConjugatedGeometry.analyticAction X.group p (groups_analytic X.group)
  let original := (emetric X.group X.disjoint (groups_analytic X.group)).toPseudoEMetricSpace
  let normalized := (emetric Γ h ha).toPseudoEMetricSpace
  let d := intrinsicPseudoMetric X
  have hq : @Isometry (Ambient X.group) X.carrier original d X.quotient :=
    SystoleGeodesic.SurfaceMetric.quotient_isometry X
  have hf : @Isometry (Ambient Γ) (Ambient X.group) normalized original
      (quotientHomeomorph X.group (nativeSL2 p)) :=
    SystoleGeodesic.ConjugatedMetric.conjugated_quotient_isometry
      X.group p X.disjoint (groups_analytic X.group)
  have he : @Isometry (Ambient Γ) X.carrier normalized d (axisHomeomorph a) := hq.comp hf
  have hvar := @ThinPartSourceThin.variation_isometry (Ambient Γ) X.carrier normalized d
    (axisHomeomorph a) he (normalizedLoop a)
  letI := chartedSpace Γ h
  have hg : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, Plane) 1 (projectedAxis ℓ Γ (normalized_period a)) :=
    (projectedAxis_analytic ℓ Γ (normalized_period a) h ha).of_le (by simp)
  exact hvar.trans_le ((C1_variation_le Γ h ha _ hg).trans_eq
    (projectedAxis_length ℓ Γ (normalized_period a) h ha a.positive))

private theorem axis_local_distance (a : AxisData X g) (s : ℝ) :
    ∃ r > 0, ∀ t u : ℝ, |t - s| < r → |u - s| < r →
      @edist X.carrier (intrinsicPseudoMetric X).toEDist
        (X.projection (axisLift a t)) (X.projection (axisLift a u)) =
          ENNReal.ofReal (ℓ * |t - u|) := by
  obtain ⟨r, hr, hd⟩ := ClosedGeodesicsLoops.projection_local_distance X (axisLift a s)
  have hball (t : ℝ) (ht : |t - s| < r / ℓ) :
      axisLift a t ∈ Metric.ball (axisLift a s) r := by
    rw [Metric.mem_ball, axisLift_dist, mul_comm]
    exact (lt_div_iff₀ a.positive).mp ht
  refine ⟨r / ℓ, div_pos hr a.positive, fun t u ht hu => ?_⟩
  refine (hd _ (hball t ht) _ (hball u hu)).trans ?_
  rw [edist_dist, axisLift_dist]

private theorem axisPath_essential (a : AxisData X g) :
    ¬(axisPath a).Homotopic (Path.refl (axisBase a)) := by
  letI : NeZero ℓ := ⟨ne_of_gt a.positive⟩
  intro hn
  change ((normalizedLoop a).map (axisHomeomorph a).continuous).Homotopic
    (Path.refl ((axisHomeomorph a) (projectedAxis ℓ (normalizedGroup a) (normalized_period a) 0))) at hn
  exact projectedAxis_noncontractible (normalizedGroup a) ℓ (normalized_period a)
    (ThinPartConjugatedAction.localDisjoint X.group (nativeSL2 a.matrix) X.disjoint)
    a.positive ((null_map_iff (axisHomeomorph a) (normalizedLoop a)).mp hn)

/-- The projected axis with its physical speed and variation on one period. -/
private def axisGeodesic (a : AxisData X g) : ClosedGeodesic X where
  base := axisBase a
  path := axisPath a
  length := ℓ
  positive := a.positive
  essential := axisPath_essential a
  periodicExtension := X.projection ∘ axisLift a
  periodic t := (congrArg X.projection (axisLift_add_one a t)).trans (ClosedGeodesicsLoops.projection_invariant X g _)
  agrees t := (axisPath_apply a t).symm
  locallyGeodesic := axis_local_distance a
  length_eq_variation := le_antisymm (axisPath_variation_upper a)
    (variation_lower_of_represents X g (axisPath a) (axisPath_represents a))

theorem exists_closedGeodesic (X : Surface) (g : X.group) (hg : g ≠ 1) :
    ∃ c : ClosedGeodesic X, Represents X g c.path ∧ c.length = translationLength X g := by
  obtain ⟨a⟩ := axisData_nonempty X g hg
  exact ⟨axisGeodesic a, axisPath_represents a, rfl⟩

/-- Embedded projection of an oriented axis over the half-open period gives a
simple geodesic. Injectivity over this period is sufficient on its own. -/
theorem exists_simpleGeodesic_of_axis_injective (X : Surface) (g : X.group)
    (hinj : ∃ a : AxisData X g, Set.InjOn (X.projection ∘ axisLift a) (Ico 0 1)) :
    ∃ c : SimpleGeodesic X, Represents X g c.path ∧ c.length = translationLength X g := by
  obtain ⟨a, ha⟩ := hinj
  let b := axisGeodesic a
  let c : SimpleGeodesic X :=
    { base := b.base
      path := b.path
      length := b.length
      positive := b.positive
      essential := b.essential
      simple := by
        intro t ht u hu htu
        apply Subtype.ext
        exact ha ⟨t.property.1, ht⟩ ⟨u.property.1, hu⟩
          ((b.agrees t).trans (htu.trans (b.agrees u).symm))
      periodicExtension := b.periodicExtension
      periodic := b.periodic
      agrees := b.agrees
      locallyGeodesic := b.locallyGeodesic
      variation := b.length_eq_variation }
  exact ⟨c, axisPath_represents a, rfl⟩

end Bolza.PaperSkeleton.ClosedGeodesicsAxis
