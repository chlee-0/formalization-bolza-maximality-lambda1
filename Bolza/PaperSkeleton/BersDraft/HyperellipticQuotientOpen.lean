/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientMetric

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientOpen

open PaperSkeleton.Model Hyperelliptic HyperellipticQuotientBasic HyperellipticQuotientMetric
open Metric Set Topology
open scoped ENNReal

variable {X : GenusTwo}

/-- An open ball for the physical distance on the supplied surface. -/
def nativeBall (X : Surface) (x : X.carrier) (r : ℝ) : Set X.carrier :=
  letI := intrinsicFiniteMetric X
  ball x r

theorem isOpen_nativeBall (X : Surface) (x : X.carrier) (r : ℝ) :
    IsOpen (nativeBall X x r) := by
  letI := intrinsicFiniteMetric X
  exact Metric.isOpen_ball

theorem project_surjective (h : Hyperelliptic X) : Function.Surjective (project h) :=
  Quotient.mk_surjective

theorem project_lipschitz (h : Hyperelliptic X) :
    letI := intrinsicFiniteMetric X.val
    LipschitzWith 1 (project h) := by
  letI := intrinsicFiniteMetric X.val
  intro x y
  rw [ENNReal.coe_one, one_mul, edist_eq_quotientEDist, quotientEDist_project,
    edist_intrinsicFiniteMetric X.val x y]
  exact min_le_left _ _

theorem project_continuous (h : Hyperelliptic X) :
    @Continuous X.val.carrier (Space h) _ (quotientMetricTopology h) (project h) := by
  letI := intrinsicFiniteMetric X.val
  exact (project_lipschitz h).continuous

theorem project_preimage_ball (h : Hyperelliptic X) (x : X.val.carrier) (r : ℝ) :
    project h ⁻¹' ball (project h x) r =
      nativeBall X.val x r ∪ nativeBall X.val (h.ι x) r := by
  letI := intrinsicFiniteMetric X.val
  ext y
  change dist (project h y) (project h x) < r ↔ dist y x < r ∨ dist y (h.ι x) < r
  rw [dist_project, min_lt_iff]

/-- The projection sends each ball onto the ball with the projected centre
and the very same radius. -/
theorem project_image_ball (h : Hyperelliptic X) (x : X.val.carrier) (r : ℝ) :
    project h '' nativeBall X.val x r = ball (project h x) r := by
  letI := intrinsicFiniteMetric X.val
  ext q
  obtain ⟨y, rfl⟩ := project_surjective h q
  constructor
  · rintro ⟨z, hz, he⟩
    have hmem : z ∈ project h ⁻¹' ball (project h x) r := by
      rw [project_preimage_ball]
      exact Or.inl hz
    change project h z ∈ ball (project h x) r at hmem
    exact he ▸ hmem
  · intro hmem
    have hpre : y ∈ project h ⁻¹' ball (project h x) r := hmem
    rw [project_preimage_ball] at hpre
    rcases hpre with hy | hy
    · exact ⟨y, hy, rfl⟩
    · refine ⟨h.ι y, ?_, project_ι h y⟩
      change dist (h.ι y) x < r
      change dist y (h.ι x) < r at hy
      simpa only [h.ι_invol] using (intrinsic_dist_ι h y (h.ι x)).trans_lt hy

theorem project_open (h : Hyperelliptic X) :
    @IsOpenMap X.val.carrier (Space h) _ (quotientMetricTopology h) (project h) := by
  letI := intrinsicFiniteMetric X.val
  intro U hU
  apply Metric.isOpen_iff.mpr
  intro q hq
  obtain ⟨x, hx, rfl⟩ := hq
  obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp hU x hx
  refine ⟨r, hr, ?_⟩
  rw [← project_image_ball]
  exact Set.image_mono hsub

theorem project_openQuotient (h : Hyperelliptic X) :
    @IsOpenQuotientMap X.val.carrier (Space h) _ (quotientMetricTopology h) (project h) :=
  ⟨project_surjective h, project_continuous h, project_open h⟩

/-- The metric topology is the quotient topology of the original surface. -/
theorem quotientMetricTopology_eq_coinduced (h : Hyperelliptic X) :
    quotientMetricTopology h =
      (inferInstance : TopologicalSpace X.val.carrier).coinduced (project h) :=
  (project_openQuotient h).isQuotientMap.isCoinducing.eq_coinduced

theorem quotient_compact (h : Hyperelliptic X) :
    @CompactSpace (Space h) (quotientMetricTopology h) :=
  Function.Surjective.compactSpace (project_continuous h) (project_surjective h)

end Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientOpen
