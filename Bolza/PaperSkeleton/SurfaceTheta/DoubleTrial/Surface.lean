/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.SurfaceTheta.DoubleTrial.Cuff
public import Bolza.PaperSkeleton.SurfaceTheta.DoubleTrial.OffCuff
public import Bolza.ThetaFamily.OrbitSurface.DoubleIntrinsic
import Mathlib.Topology.Algebra.MetricSpace.Lipschitz

@[expose] public section
noncomputable section

namespace Bolza.PaperSkeleton.SurfaceTheta.DoubleTrial.Surface

open scoped ENNReal NNReal
open Set Metric
open HyperbolicPolygons.Hexagon HyperbolicPants.Gluing
open PaperSkeleton.Theta (Lengths Triple)
open PaperSkeleton.Model (intrinsicPseudoMetric)
open ThetaFamily.CuffCircle ThetaFamily.Double ThetaFamily.DoubleTopology
open ThetaFamily.AtlasMetric.ChainMetric
open ThetaFamily.OrbitSurface.ConcreteAtlas ThetaFamily.OrbitSurface.ClosedDouble
open ThetaFamily.OrbitSurface.DoubleIntrinsic
open Descent ChartBound Cuff OffCuff

/-- The same trial on the physical orbit carrier, using the checked
homeomorphism with the sewn double. -/
def surfaceTrial (l : Lengths) (t : Triple) (f : Pants (thetaHexagon l) → ℝ)
    (hcompat : CuffCompatible t f) : (closedDoubleSurface l t).carrier → ℝ :=
  descend f hcompat ∘ closedDoubleHomeomorph l t

/-- The restriction to either half is the original pants function. -/
theorem surfaceTrial_incl (l : Lengths) (t : Triple) (f : Pants (thetaHexagon l) → ℝ)
    (hcompat : CuffCompatible t f) (b : Bool) (p : Pants (thetaHexagon l)) :
    surfaceTrial l t f hcompat ((closedDoubleHomeomorph l t).symm (incl (thetaHexagon l) t b p)) =
      f p := by
  change descend f hcompat (closedDoubleHomeomorph l t
    ((closedDoubleHomeomorph l t).symm _)) = _
  rw [Homeomorph.apply_symm_apply]
  exact descend_incl f hcompat b p

private theorem chartBound_everywhere {H : RightAngledHexagon} {t : Fin 3 → ℝ}
    {K : ℝ≥0} {f : Pants H → ℝ} (hcompat : CuffCompatible t f) (hf : LipschitzWith K f)
    (x : Double H t) : HasChartBound K (descend f hcompat) x := by
  obtain ⟨⟨b, p⟩, rfl⟩ := (proj_quotient H t).surjective x
  change HasChartBound K (descend f hcompat) (incl H t b p)
  by_cases hc : ∃ j, p ∈ range (cuffParam H j)
  · obtain ⟨j, u, rfl⟩ := hc
    cases b
    · exact chartBound_at_cuff hcompat hf j u
    · have he : incl H t true (cuffParam H j u) = incl H t false (paired H t j u) :=
        (incl_eq_iff H t true false _ _).mpr (Or.inr ⟨by simp, j, u, rfl, rfl⟩)
      rw [he]
      exact chartBound_at_cuff hcompat hf j (ThetaFamily.Fold.fold (period H j) (t j) u)
  · exact chartBound_off_cuffs hcompat hf b p (fun i hi => hc ⟨i, hi⟩)

private theorem descend_lipschitz {H : RightAngledHexagon} {t : Fin 3 → ℝ}
    {K : ℝ≥0} {f : Pants H → ℝ} (hcompat : CuffCompatible t f) (hf : LipschitzWith K f) :
    letI : MetricSpace (Double H t) := chainMetric (pieceAtlas H t)
    ∃ L : ℝ≥0, LipschitzWith L (descend f hcompat) := by
  letI : MetricSpace (Double H t) := chainMetric (pieceAtlas H t)
  letI compactDouble : CompactSpace (Double H t) := doubleCompact H t
  have hlocal : LocallyLipschitzOn univ (descend f hcompat) := by
    intro x _
    obtain ⟨V, ho, hx, hb⟩ := chain_bound_of_chart (chartBound_everywhere hcompat hf x)
    refine ⟨K, V, ?_, LipschitzOnWith.of_dist_le_mul ?_⟩
    · rw [nhdsWithin_univ]
      exact ho.mem_nhds hx
    · intro p hp q hq
      exact hb p hp q hq
  obtain ⟨L, hL⟩ := hlocal.exists_lipschitzOnWith_of_compact isCompact_univ
  exact ⟨L, lipschitzOnWith_univ.mp hL⟩

/-- Cuff-compatible pants trials are globally Lipschitz for the physical
Riemannian distance of the closed double. -/
theorem surfaceTrial_lipschitz (l : Lengths) (t : Triple) (f : Pants (thetaHexagon l) → ℝ)
    (hcompat : CuffCompatible t f) {K : ℝ≥0} (hf : LipschitzWith K f) :
    ∃ L : ℝ≥0, @LipschitzWith _ _ (intrinsicPseudoMetric (closedDoubleSurface l t)) _
      L (surfaceTrial l t f hcompat) := by
  letI : MetricSpace (Double (thetaHexagon l) t) := chainMetric (pieceAtlas (thetaHexagon l) t)
  obtain ⟨L, hL⟩ := descend_lipschitz hcompat hf
  refine ⟨L, fun x y => ?_⟩
  change edist (descend f hcompat (closedDoubleHomeomorph l t x))
      (descend f hcompat (closedDoubleHomeomorph l t y)) ≤
    (L : ℝ≥0∞) * @edist _ (intrinsicPseudoMetric (closedDoubleSurface l t)).toEDist x y
  rw [closedDouble_intrinsic_eq]
  have h := hL (closedDoubleHomeomorph l t x) (closedDoubleHomeomorph l t y)
  rw [edist_dist (closedDoubleHomeomorph l t x) (closedDoubleHomeomorph l t y)] at h
  exact h

end Bolza.PaperSkeleton.SurfaceTheta.DoubleTrial.Surface
