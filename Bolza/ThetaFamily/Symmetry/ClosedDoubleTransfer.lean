/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThetaFamily.Symmetry.ChainTransfer
public import Bolza.ThetaFamily.OrbitSurface.DoubleIntrinsic

@[expose] public section

namespace Bolza.ThetaFamily.Symmetry.ClosedDoubleTransfer

open PaperSkeleton.Model
open PaperSkeleton.Theta (Lengths Triple)
open ThetaFamily.Double
open ThetaFamily.AtlasMetric.ChainDistance (chainDist)
open ThetaFamily.OrbitSurface.ClosedDouble
open ThetaFamily.OrbitSurface.ConcreteAtlas
open ThetaFamily.OrbitSurface.DoubleIntrinsic
open ThetaFamily.Symmetry.ChainTransfer

/-- A chartwise isometry of the sewn doubles preserves the physical
intrinsic distance on their closed hyperbolic realizations. -/
theorem closedDouble_isometric_of_chartIsometry (l m : Lengths) (t u : Triple)
    (f : Double (thetaHexagon l) t ≃ₜ Double (thetaHexagon m) u)
    (hf : LocallyChartIsometric (pieceAtlas (thetaHexagon l) t)
      (pieceAtlas (thetaHexagon m) u) f) :
    Isometric (closedDoubleSurface l t) (closedDoubleSurface m u) := by
  let e := (closedDoubleHomeomorph l t).trans (f.trans (closedDoubleHomeomorph m u).symm)
  refine ⟨@IsometryEquiv.mk _ _ (intrinsicPseudoMetric (closedDoubleSurface l t))
    (intrinsicPseudoMetric (closedDoubleSurface m u)) e.toEquiv (fun x y => ?_)⟩
  change @edist _ (intrinsicPseudoMetric (closedDoubleSurface m u)).toEDist (e x) (e y) =
    @edist _ (intrinsicPseudoMetric (closedDoubleSurface l t)).toEDist x y
  calc
    _ = ENNReal.ofReal (chainDist (pieceAtlas (thetaHexagon m) u)
        (closedDoubleHomeomorph m u (e x)) (closedDoubleHomeomorph m u (e y))) :=
      closedDouble_intrinsic_eq m u (e x) (e y)
    _ = ENNReal.ofReal (chainDist (pieceAtlas (thetaHexagon l) t)
        (closedDoubleHomeomorph l t x) (closedDoubleHomeomorph l t y)) := by
      simp only [e, Homeomorph.trans_apply, Homeomorph.apply_symm_apply]
      rw [chainDist_eq f hf]
    _ = _ := (closedDouble_intrinsic_eq l t x y).symm

end Bolza.ThetaFamily.Symmetry.ClosedDoubleTransfer
