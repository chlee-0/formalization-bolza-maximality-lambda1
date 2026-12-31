/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThinPartTangentFan
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Bolza.ThinPartAngularFan
open Topology Set MeasureTheory
open scoped UpperHalfPlane
open ThinPartFermi (Plane)
open ThinPartTangentFan ThinPartTriangleDirections ThinPartTriangleAngles
open ThinPartCellSides ThinPartFanTriangles ThinPartBisectorIntersections
open ThinPartEmbeddedCollar ThinPartAmbientCharts


/-- The pinned additive-circle Haar measure on the angle type synonym, with period exactly 2*pi. -/
instance angleMeasureSpace : MeasureSpace Real.Angle :=
  @AddCircle.measureSpace (2*Real.pi) ⟨Real.two_pi_pos⟩

instance angleBorelSpace : BorelSpace Real.Angle :=
  inferInstanceAs (BorelSpace (AddCircle (2*Real.pi)))

instance angleNullSingleton : NullSingletonClass (volume : Measure Real.Angle) where
  measure_singleton θ := by
    letI : Fact (0 < 2*Real.pi) := ⟨Real.two_pi_pos⟩
    have hh := AddCircle.volume_closedBall (T := 2*Real.pi) (x := θ) 0
    change (volume : Measure (AddCircle (2*Real.pi))) {θ}=0
    simpa only [Metric.closedBall_zero,mul_zero,min_eq_right Real.two_pi_pos.le,ENNReal.ofReal_zero] using hh

/-- Actual original tangent unit-circle direction, parametrized by the additive angle circle. -/
def circleDirection (θ : Real.Angle) : Plane := (θ.cos,θ.sin)

theorem circleDirection_unit (θ : Real.Angle) :
    (circleDirection θ).1^2+(circleDirection θ).2^2=1 := by
  dsimp [circleDirection]
  simpa only [Real.Angle.cos_toReal,Real.Angle.sin_toReal] using Real.cos_sq_add_sin_sq θ.toReal

theorem circleDirection_continuous : Continuous circleDirection :=
  Real.Angle.continuous_cos.prodMk Real.Angle.continuous_sin

theorem circleDirection_injective : Function.Injective circleDirection := by
  intro θ ψ he
  have hc := congrArg Prod.fst he
  have hs := congrArg Prod.snd he
  have hh := Real.Angle.cos_sin_inj
    (θ := θ.toReal) (ψ := ψ.toReal)
    (by simpa only [Real.Angle.cos_toReal] using (show θ.cos=ψ.cos from hc))
    (by simpa only [Real.Angle.sin_toReal] using (show θ.sin=ψ.sin from hs))
  simpa only [Real.Angle.coe_toReal] using hh

/-- Actual angular sector of two original outgoing velocity generators. -/
def angularCone (x p q : ℍ) : Set Real.Angle := circleDirection ⁻¹' cone x p q

theorem angularCone_closed (x p q : ℍ) (hd : ThinPartTriangleSquare.determinant x p q≠0) :
    IsClosed (angularCone x p q) :=
  (cone_closed x p q hd).preimage circleDirection_continuous

/-- The actual finite set of tangent directions to all native junctions. -/
def exceptionalAngles (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (x : ℍ) : Set Real.Angle :=
  circleDirection ⁻¹' unitJunctionRays Γ x

theorem exceptionalAngles_finite (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ)
    [CompactSpace (Ambient Γ)] (x : ℍ) : (exceptionalAngles Γ x).Finite :=
  (unitJunctionRays_finite Γ h x).preimage circleDirection_injective.injOn

theorem angular_cover (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ)
    [CompactSpace (Ambient Γ)] (x : ℍ) :
    (univ : Set Real.Angle)=⋃ g : sides Γ x,angularCone x (sideStart Γ h x g) (sideEnd Γ h x g) := by
  ext θ
  simp only [mem_univ,true_iff,mem_iUnion]
  exact (unit_cone_partition Γ h x).1 _ (circleDirection_unit θ)

theorem angular_overlap_exception (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ)
    [CompactSpace (Ambient Γ)] (x : ℍ) (g k : sides Γ x) (hne : g≠k) :
    angularCone x (sideStart Γ h x g) (sideEnd Γ h x g) ∩
      angularCone x (sideStart Γ h x k) (sideEnd Γ h x k) ⊆ exceptionalAngles Γ x := by
  rintro θ ⟨hg,hk⟩
  exact (unit_cone_partition Γ h x).2 g k hne _ (circleDirection_unit θ) hg hk

/-- Finite actual junction exceptions have zero angle-circle Haar measure. -/
theorem exceptionalAngles_null (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ)
    [CompactSpace (Ambient Γ)] (x : ℍ) : (volume : Measure Real.Angle) (exceptionalAngles Γ x)=0 :=
  (exceptionalAngles_finite Γ h x).measure_zero volume

/-- Full native angular additivity is derived from actual coverage and finite junction-ray overlaps. -/
theorem angular_fan_measure (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ)
    [CompactSpace (Ambient Γ)] (x : ℍ) :
    ENNReal.ofReal (2*Real.pi)=∑' g : sides Γ x,
      (volume : Measure Real.Angle) (angularCone x (sideStart Γ h x g) (sideEnd Γ h x g)) := by
  letI : Finite (sides Γ x) := (sides_finite Γ h x).to_subtype
  have hp : Pairwise (fun g k : sides Γ x => AEDisjoint (volume : Measure Real.Angle)
      (angularCone x (sideStart Γ h x g) (sideEnd Γ h x g))
      (angularCone x (sideStart Γ h x k) (sideEnd Γ h x k))) := by
    intro g k hne
    exact measure_mono_null (angular_overlap_exception Γ h x g k hne) (exceptionalAngles_null Γ h x)
  have hu : (volume : Measure Real.Angle) univ=ENNReal.ofReal (2*Real.pi) :=
    @AddCircle.measure_univ (2*Real.pi) ⟨Real.two_pi_pos⟩
  rw [← hu,angular_cover Γ h x]
  exact measure_iUnion₀ hp (fun g => (angularCone_closed x _ _
    (ThinPartTriangleSquareArea.side_determinant_ne Γ h x g)).measurableSet.nullMeasurableSet)

end Bolza.ThinPartAngularFan
