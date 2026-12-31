/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThetaFamily.OrbitSurface.SurfaceOfOrbits
public import Bolza.ThetaFamily.OrbitSurface.QuotientIdentification
public import Bolza.ThetaFamily.OrbitSurface.DevelopedPatch
public import Bolza.ThetaFamily.OrbitSurface.PathSubdivision
public import Bolza.ThetaFamily.AtlasMetric.ChainLength

@[expose] public section
noncomputable section

namespace Bolza.ThetaFamily.OrbitSurface.MetricComparison

open scoped UpperHalfPlane ENNReal unitInterval
open Set Metric Topology
open ThetaFamily.MobiusAtlas
open ThetaFamily.Developing.DevelopedCover
open ThetaFamily.AtlasMetric.Chain
open ThetaFamily.AtlasMetric.ChainDistance
open ThetaFamily.AtlasMetric.ChainLength
open ThetaFamily.AtlasMetric.ChainMetric (chainMetric chainMetric_dist)
open ThetaFamily.OrbitSurface.DevelopedPatch
open ThetaFamily.OrbitSurface.PathSubdivision
open ThetaFamily.OrbitSurface.QuotientIdentification
open ThetaFamily.OrbitSurface.SurfaceOfOrbits
open ThinPartEmbeddedCollar
open ThinPartAmbientLengthMetric
open ThinPartIsometryAnalytic (groups_analytic)

universe u v
variable {X : Type u} [TopologicalSpace X] [ConnectedSpace X] [T2Space X]
variable {A : MobiusAtlas.{u, v} X}

/-- The developed projection contracts native distance to the chain distance. -/
theorem chainDist_projection_le (D : DevelopedCover X A) (z w : ℍ) :
    chainDist A (D.pr z) (D.pr w) ≤ dist z w := by
  obtain ⟨p, hp⟩ := ThetaFamily.AtlasMetric.NativeSegment.exists_segment z w
  letI : MetricSpace X := chainMetric A
  have he := dist_endpoints_le (D.pr ∘ p) (dist z w) (fun t => by
    obtain ⟨i, a, U, ho, ht, _, hdist⟩ := exists_developed_patch D (p t)
    refine ⟨p ⁻¹' U, ho.preimage p.continuous, ht, fun s hs u hu => ?_⟩
    change chainDist A (D.pr (p s)) (D.pr (p u)) ≤ dist z w * |(s : ℝ) - u|
    exact ((hdist _ hs _ hu).trans (hp s u)).le)
  simpa only [Function.comp_apply, p.source, p.target, chainMetric_dist A] using he

private theorem orbit_lift_pr (D : DevelopedCover X A) (z : ℍ) :
    (orbitHomeomorph D).symm (D.pr z) = ambientProjection D.G z :=
  (congrArg (orbitHomeomorph D).symm (orbitHomeomorph_projection D z).symm).trans
    ((orbitHomeomorph D).symm_apply_apply _)

theorem orbit_local_dist (D : DevelopedCover X A) (x : X) :
    letI : MetricSpace (Ambient D.G) := orbitBaseMetric D.G D.localDisjoint
    ∃ V : Set X, IsOpen V ∧ x ∈ V ∧
      ∀ y ∈ V, ∀ w ∈ V, dist ((orbitHomeomorph D).symm y)
        ((orbitHomeomorph D).symm w) = chainDist A y w := by
  letI : MetricSpace (Ambient D.G) := orbitBaseMetric D.G D.localDisjoint
  obtain ⟨z, rfl⟩ := D.surjective x
  obtain ⟨i, a, U, ho, hz, _, hdist⟩ := exists_developed_patch D z
  obtain ⟨r, hr, hn⟩ := projection_local_distance D.G D.localDisjoint (groups_analytic D.G) z
  let W := U ∩ ball z r
  refine ⟨D.pr '' W, D.covering.isOpenMap _ (ho.inter isOpen_ball),
    ⟨z, ⟨hz, mem_ball_self hr⟩, rfl⟩, ?_⟩
  rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩
  rw [orbit_lift_pr D p, orbit_lift_pr D q]
  have he : edist (ambientProjection D.G p) (ambientProjection D.G q) = edist p q :=
    hn p hp.2 q hq.2
  have hreal := congrArg ENNReal.toReal he
  rw [hdist p hp.1 q hq.1]
  simpa only [edist_dist, ENNReal.toReal_ofReal dist_nonneg] using hreal

theorem orbit_dist_le_chain (D : DevelopedCover X A) (x y : X) :
    letI : MetricSpace (Ambient D.G) := orbitBaseMetric D.G D.localDisjoint
    dist ((orbitHomeomorph D).symm x) ((orbitHomeomorph D).symm y) ≤ chainDist A x y := by
  letI : MetricSpace (Ambient D.G) := orbitBaseMetric D.G D.localDisjoint
  letI : MetricSpace X := chainMetric A
  let e := (orbitHomeomorph D).symm
  have hlink {p q : X} (L : Link A p q) : dist (e p) (e q) ≤ L.cost := by
    have he := dist_endpoints_le (e ∘ L.path) L.cost (fun t => by
      obtain ⟨V, hv, ht, hdist⟩ := orbit_local_dist D (L.path t)
      refine ⟨L.path ⁻¹' V, hv.preimage L.path.continuous, ht, fun s hs u hu => ?_⟩
      change dist (e (L.path s)) (e (L.path u)) ≤ _
      rw [hdist _ hs _ hu]
      have hl := (link_lipschitz L).dist_le_mul s u
      change chainDist A (L.path s) (L.path u) ≤ L.cost * dist (s : ℝ) (u : ℝ) at hl
      rwa [Real.dist_eq] at hl)
    simpa only [Function.comp_apply, L.path.source, L.path.target] using he
  apply le_chainDist A
  intro c
  induction c with
  | nil => simp [Chain.cost]
  | cons L c ih =>
    exact (dist_triangle _ _ _).trans (add_le_add (hlink L) ih)

/-- The native quotient metric agrees globally with G3g's chain metric. -/
theorem orbit_dist_eq_chain (D : DevelopedCover X A) (x y : X) :
    letI : MetricSpace (Ambient D.G) := orbitBaseMetric D.G D.localDisjoint
    dist ((orbitHomeomorph D).symm x) ((orbitHomeomorph D).symm y) = chainDist A x y := by
  letI : MetricSpace (Ambient D.G) := orbitBaseMetric D.G D.localDisjoint
  apply le_antisymm (orbit_dist_le_chain D x y)
  obtain ⟨z, rfl⟩ := D.surjective x
  obtain ⟨w, rfl⟩ := D.surjective y
  have he : ∀ g : D.G, ENNReal.ofReal (chainDist A (D.pr z) (D.pr w)) ≤
      edist z ((g : ℍ ≃ᵢ ℍ) w) := by
    intro g
    have hg : D.pr w = D.pr ((g : ℍ ≃ᵢ ℍ) w) := (D.fiber_eq _ _).mpr ⟨g, rfl⟩
    rw [hg, edist_dist]
    exact ENNReal.ofReal_le_ofReal (chainDist_projection_le D _ _)
  have hh := le_iInf he
  rw [← projection_edist D.G D.localDisjoint (groups_analytic D.G) z w] at hh
  rw [orbit_lift_pr D z, orbit_lift_pr D w]
  change ENNReal.ofReal _ ≤ edist (ambientProjection D.G z) (ambientProjection D.G w) at hh
  rw [edist_dist] at hh
  exact (ENNReal.ofReal_le_ofReal_iff dist_nonneg).mp hh

end Bolza.ThetaFamily.OrbitSurface.MetricComparison
