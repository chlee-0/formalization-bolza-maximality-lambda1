/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThetaFamily.Dumbbell.Surface
public import Bolza.ThetaFamily.OrbitSurface.MetricComparison
public import Bolza.ThetaFamily.OrbitSurface.NativeTransport

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.ThetaFamily.Dumbbell.Intrinsic

open scoped UpperHalfPlane ENNReal
open PaperSkeleton.Theta (Lengths Triple)
open PaperSkeleton.Model
open ThinPartEmbeddedCollar
open ThinPartAmbientLengthMetric (emetric projection_edist)
open ThinPartIsometryAnalytic (groups_analytic)
open ThetaFamily.Dumbbell.FullAtlas ThetaFamily.Dumbbell.Surface
open ThetaFamily.AtlasMetric.ChainDistance
open ThetaFamily.OrbitSurface.SurfaceOfOrbits
open ThetaFamily.OrbitSurface.MetricComparison
open ThetaFamily.OrbitSurface.QuotientIdentification
open ThetaFamily.OrbitSurface.NativeTransport

/-- The chain distance on the dumbbell atlas is the intrinsic distance
of the corresponding developed hyperbolic surface. -/
theorem dumbbell_intrinsic_eq (l : Lengths) (t : Triple)
    (x y : (dumbbellSurface l t).carrier) :
    @edist _ (intrinsicPseudoMetric (dumbbellSurface l t)).toEDist x y =
      ENNReal.ofReal (chainDist (dumbbellAtlas l t)
        (dumbbellHomeomorph l t x) (dumbbellHomeomorph l t y)) := by
  let S := dumbbellSurface l t
  let D := dumbbellCover l t
  let e := orbitHomeomorph D
  letI : MetricSpace (Ambient D.G) := orbitBaseMetric D.G D.localDisjoint
  have hh : dist (α := Ambient D.G) x y =
      chainDist (dumbbellAtlas l t) (e x) (e y) :=
    (congrArg₂ (fun p q : Ambient D.G => dist p q)
      (e.symm_apply_apply x).symm (e.symm_apply_apply y).symm).trans
      (orbit_dist_eq_chain D (e x) (e y))
  have hdist : @edist S.carrier (intrinsicPseudoMetric S).toEDist x y =
      edist (α := Ambient D.G) x y := by
    obtain ⟨z, rfl⟩ := projection_surjective S x
    obtain ⟨w, rfl⟩ := projection_surjective S y
    exact (projection_intrinsic_edist S z w).trans
      (projection_edist D.G D.localDisjoint (groups_analytic D.G) z w).symm
  exact hdist.trans ((edist_dist _ _).trans (congrArg ENNReal.ofReal hh))

end Bolza.ThetaFamily.Dumbbell.Intrinsic
