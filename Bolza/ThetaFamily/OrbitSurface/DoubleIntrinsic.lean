/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThetaFamily.OrbitSurface.ClosedDouble
public import Bolza.ThetaFamily.OrbitSurface.MetricComparison
public import Bolza.ThetaFamily.OrbitSurface.NativeTransport

@[expose] public section
noncomputable section

namespace Bolza.ThetaFamily.OrbitSurface.DoubleIntrinsic

open scoped UpperHalfPlane ENNReal
open PaperSkeleton.Theta (Lengths Triple)
open PaperSkeleton.Model
open ThinPartEmbeddedCollar
open ThinPartAmbientLengthMetric (emetric projection_edist)
open ThinPartIsometryAnalytic (groups_analytic)
open ThetaFamily.AtlasMetric.ChainDistance
open ThetaFamily.OrbitSurface.SurfaceOfOrbits
open ThetaFamily.OrbitSurface.ClosedDouble
open ThetaFamily.OrbitSurface.ConcreteAtlas
open ThetaFamily.OrbitSurface.MetricComparison
open ThetaFamily.OrbitSurface.QuotientIdentification
open ThetaFamily.OrbitSurface.NativeTransport

/-- The physical Riemannian distance is the chain distance of the concrete
positive atlas on the original sewn double. -/
theorem closedDouble_intrinsic_eq (l : Lengths) (t : Triple)
    (x y : (closedDoubleSurface l t).carrier) :
    @edist _ (intrinsicPseudoMetric (closedDoubleSurface l t)).toEDist x y =
      ENNReal.ofReal (chainDist (pieceAtlas (thetaHexagon l) t)
        (closedDoubleHomeomorph l t x) (closedDoubleHomeomorph l t y)) := by
  let S := closedDoubleSurface l t
  let D := pieceCover (thetaHexagon l) t
  let e := orbitHomeomorph D
  letI : MetricSpace (Ambient D.G) := orbitBaseMetric D.G D.localDisjoint
  have hh : dist (α := Ambient D.G) x y =
      chainDist (pieceAtlas (thetaHexagon l) t) (e x) (e y) :=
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

end Bolza.ThetaFamily.OrbitSurface.DoubleIntrinsic
