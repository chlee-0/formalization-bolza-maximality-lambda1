/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientWindingOrder
public import Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientArcDoubleLine
public import Bolza.PaperSkeleton.MetricPants.LorentzCuffLine
public import Bolza.PaperSkeleton.MetricPants.LorentzGramSeparation
public import Bolza.PaperSkeleton.MetricPants.AxisSeparation
import Mathlib.Tactic.Group
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientWindingSlideRay

open Set Model Geodesics ClosedGeodesics ClosedGeodesicsLoops Hyperelliptic HyperellipticQuotientBasic
open HyperellipticQuotientWindingOrder HyperellipticQuotientArcDoubleLine
open Straightening.Carriers MetricPants.AxisSeparation MetricPants.LorentzCuffLine
open MetricPants.LorentzGramSeparation HyperbolicPolygons.Lines HyperbolicPolygons.Perpendicular
open scoped Topology UpperHalfPlane

/-- The oriented common perpendicular with an arclength development. -/
structure PerpendicularRay (A B : GeodesicLine) where
  line : GeodesicLine
  development : ℝ → ℍ
  isometry : Isometry development
  range_eq : range development = line.carrier
  sourceParam : ℝ
  targetParam : ℝ
  source_mem : development sourceParam ∈ A.carrier
  target_mem : development targetParam ∈ B.carrier
  start_perp : line.Perpendicular A
  end_perp : line.Perpendicular B
  params_ne : sourceParam ≠ targetParam

variable {A B : GeodesicLine}

def PerpendicularRay.source (R : PerpendicularRay A B) : ℍ := R.development R.sourceParam

def PerpendicularRay.target (R : PerpendicularRay A B) : ℍ := R.development R.targetParam

def PerpendicularRay.midpoint (R : PerpendicularRay A B) : ℍ :=
  R.development ((R.sourceParam + R.targetParam) / 2)

def PerpendicularRay.path (R : PerpendicularRay A B) : Path R.source R.target where
  toFun t := R.development (R.sourceParam + (R.targetParam - R.sourceParam) * (t : ℝ))
  continuous_toFun := R.isometry.continuous.comp
    (continuous_const.add (continuous_const.mul continuous_subtypeVal))
  source' := by
    change R.development (R.sourceParam + (R.targetParam - R.sourceParam) * 0) = R.source
    simp only [mul_zero, add_zero, PerpendicularRay.source]
  target' := by
    change R.development (R.sourceParam + (R.targetParam - R.sourceParam) * 1) = R.target
    exact congrArg R.development (by ring :
      R.sourceParam + (R.targetParam - R.sourceParam) * 1 = R.targetParam)

theorem PerpendicularRay.reversed_by_involution {X : GenusTwo} (h : Hyperelliptic X)
    (R : PerpendicularRay A B) (hmid : X.val.projection R.midpoint ∈ fixedPoints h)
    (t : unitInterval) :
    h.ι (X.val.projection (R.path (unitInterval.symm t))) = X.val.projection (R.path t) := by
  let a := R.sourceParam
  let b := R.targetParam
  have he := reflect_projected_line h R.development R.isometry ((a + b) / 2) hmid
    (a + (b - a) * (1 - (t : ℝ)))
  change h.ι (X.val.projection (R.development (a + (b - a) * (1 - (t : ℝ))))) =
    X.val.projection (R.development (a + (b - a) * (t : ℝ)))
  rw [show 2 * ((a + b) / 2) - (a + (b - a) * (1 - (t : ℝ))) =
    a + (b - a) * (t : ℝ) by ring] at he
  exact he

theorem exists_perpendicularRay (A B : GeodesicLine) (hAB : Ultraparallel A B) :
    Nonempty (PerpendicularRay A B) := by
  obtain ⟨R, p, q, hpA, hqB, hpR, hqR, hp, hq, hne, _⟩ := exists_commonPerpendicular A B hAB
  obtain ⟨F, hF, _, htrace, _⟩ := geodesicLine_parametrization R
  obtain ⟨s, hs⟩ : p ∈ range F := htrace.symm ▸ hpR
  obtain ⟨t, ht⟩ : q ∈ range F := htrace.symm ▸ hqR
  refine ⟨⟨R, F, hF, htrace, s, t, hs.symm ▸ hpA, ht.symm ▸ hqB, hp, hq, ?_⟩⟩
  intro he
  exact hne (hs.symm.trans ((congrArg F he).trans ht))

variable {X : Surface}

theorem axis_is_lorentz_line {g : X.group} (a : AxisData X g) :
    ∃ L : GeodesicLine, L.carrier = carrier g := by
  let e := ThinPartUniformizingAction.nativeSL2 a.matrix
  obtain ⟨L, hL⟩ := lorentz_image_vertical e
  refine ⟨L, hL.trans ?_⟩
  rw [← axisCarrier_eq_carrier a]
  ext z
  rw [mem_axisCarrier_iff a]
  constructor
  · rintro ⟨w, hw, rfl⟩
    change (e.symm (e w)).re = 0
    rw [e.symm_apply_apply]
    exact hw
  · intro hz
    exact ⟨e.symm z, hz, e.apply_symm_apply z⟩

private theorem conjugate_ne_one {g : X.group} (hg : g ≠ 1) (k : X.group) :
    k * g * k⁻¹ ≠ 1 := by
  intro he
  apply hg
  calc
    g = k⁻¹ * (k * g * k⁻¹) * k := by group
    _ = 1 := by rw [he]; simp

/-- Distinct separator lifts have a genuine common perpendicular. Both
lifts may project to the same cuff of the same component. -/
theorem perpendicular_between_cuff_lifts (ξ : SimpleGeodesic X)
    {c : X.group} (hrep : Represents X c ξ.path) (k j : X.group)
    (hne : carrier (k * c * k⁻¹) ≠ carrier (j * c * j⁻¹)) :
    ∃ A B : GeodesicLine, A.carrier = carrier (k * c * k⁻¹) ∧
      B.carrier = carrier (j * c * j⁻¹) ∧ Nonempty (PerpendicularRay A B) := by
  have hc := Straightening.CrosscutLift.nonidentity_of_represents ξ.path ξ.essential hrep
  obtain ⟨a⟩ := axisData_nonempty X _ (conjugate_ne_one hc k)
  obtain ⟨b⟩ := axisData_nonempty X _ (conjugate_ne_one hc j)
  obtain ⟨A, hA⟩ := axis_is_lorentz_line a
  obtain ⟨B, hB⟩ := axis_is_lorentz_line b
  have hd := disjoint_translates_of_simple ξ hrep k j hne
  obtain ⟨r, hr, hsep⟩ := @separated_translates X _ (j * c * j⁻¹) a
  have hsep' : ∀ z ∈ A.carrier, ∀ w ∈ B.carrier, r ≤ dist z w := by
    rw [hA, hB]
    simpa only [one_mul, inv_one, mul_one] using
      hsep 1 (by simpa only [one_mul, inv_one, mul_one] using hd)
  exact ⟨A, B, hA, hB, exists_perpendicularRay A B
    (ultraparallel_of_positive_separation A B hr hsep')⟩

end Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientWindingSlideRay
