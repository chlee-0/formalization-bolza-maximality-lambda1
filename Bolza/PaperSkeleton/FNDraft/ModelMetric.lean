/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThetaFamily.AtlasMetric.ChainMetric
public import Bolza.ThetaFamily.DoubleDecomposition.ThetaDecomposition
public import Bolza.ThetaFamily.Symmetry.ClosedDoubleFamily
import Bolza.HyperbolicPants.Topology
import Mathlib.Tactic.NormNum

/-!
The model metric comparison for the theta model uses two reflected
hexagons to form a pant. Gluing the pants along the cuff fold gives the double.
The distance comparison uses the model pant metric. The converse requires a
comparison on the supplied surface and the opposite signed sectors of its two sides.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.FNDraft.ModelMetric

open Set Filter Topology
open PaperSkeleton.Model (intrinsicPseudoMetric)
open PaperSkeleton.Theta (Lengths Triple)
open HyperbolicPolygons.Hexagon (RightAngledHexagon)
open HyperbolicPants.Gluing
open ThetaFamily.CuffCircle (period cuffParam)
open ThetaFamily.Double (incl glue_eq)
open ThetaFamily.DoubleTopology (incl_continuous)
open ThetaFamily.DoubleAtlasBall (pieceInclusion pieceInclusion_isometry pieceInclusion_dist
  pieceOrientation)
open ThetaFamily.DoubleAtlasPieceChart (PieceChart chartTotal chartTotal_on)
open ThetaFamily.DoubleDecomposition.CuffCurve (closedDoubleCuff closedDoubleCuff_range)
open ThetaFamily.DoubleDecomposition.SewnSides (sewnCuff incl_cuff_mem closure_sewnSide)
open ThetaFamily.DoubleDecomposition.ThetaDecomposition (closedDoubleSide)
open ThetaFamily.AtlasMetric.ChainCharts
open ThetaFamily.AtlasMetric.ChainDistance (chainDist)
open ThetaFamily.AtlasMetric.ChainMetric (chainDist_eq_chart_dist)
open ThetaFamily.OrbitSurface.ConcreteAtlas (thetaHexagon pieceAtlas pieceCharts_cover)
open ThetaFamily.OrbitSurface.ClosedDouble (closedDoubleHomeomorph closedDoubleSurface)
open ThetaFamily.OrbitSurface.DoubleIntrinsic (closedDouble_intrinsic_eq)
open ThetaFamily.Symmetry.ClosedDoubleFamily (closedDoubleFamily)
open ThinPartUniformizingAction (nativeSL2)

/-- A sufficiently near point shares a closed hexagon with the fixed centre.
On a seam, including a seam foot, the centre belongs to both hexagons. -/
theorem common_piece_near (H : RightAngledHexagon) (p : Pants H) :
    ∀ᶠ q in 𝓝 p, ∃ c, p ∈ range (pieceInclusion H c) ∧ q ∈ range (pieceInclusion H c) := by
  classical
  have near (c : Bool) : ∀ᶠ q in 𝓝 p, q ∈ range (pieceInclusion H c) →
      p ∈ range (pieceInclusion H c) := by
    by_cases hp : p ∈ range (pieceInclusion H c)
    · exact Eventually.of_forall fun _ _ => hp
    · have hc : IsClosed (range (pieceInclusion H c)) :=
        (isCompact_range (pieceInclusion_isometry H c).continuous).isClosed
      have hn : ∀ᶠ q in 𝓝 p, q ∉ range (pieceInclusion H c) :=
        hc.isOpen_compl.mem_nhds hp
      exact hn.mono fun _ hq h => (hq h).elim
  filter_upwards [near false, near true] with q hf ht
  have hq : q ∈ range (left H) ∪ range (right H) := by
    rw [range_left_union_right]
    exact mem_univ q
  rcases hq with h | h
  · exact ⟨false, hf h, h⟩
  · exact ⟨true, ht h, h⟩

/-- The native chart formula preserves the metric of one labelled hexagon. -/
theorem chart_dist_on_piece {H : RightAngledHexagon} {t : Triple}
    (A : PieceChart H t) (b c : Bool) {p q : Pants H}
    (hp : incl H t b p ∈ A.dom) (hq : incl H t b q ∈ A.dom)
    (hp' : p ∈ range (pieceInclusion H c)) (hq' : q ∈ range (pieceInclusion H c)) :
    dist (chartTotal A (incl H t b p)) (chartTotal A (incl H t b q)) = dist p q := by
  obtain ⟨u, rfl⟩ := hp'
  obtain ⟨v, rfl⟩ := hq'
  obtain ⟨a, ha⟩ := A.pieces b c
  rw [chartTotal_on A hp, chartTotal_on A hq, ha u hp, ha v hq,
    (nativeSL2 a).dist_eq, (pieceOrientation c).dist_eq, pieceInclusion_dist]

/-- The quarter-ball of a chart in the sewn atlas gives the chain distance
from the fixed centre. The second point may approach from any incident
hexagon of this pants, including when the centre is a seam foot. -/
theorem incl_chainDist_near (H : RightAngledHexagon) (t : Triple) (b : Bool) (p : Pants H) :
    ∀ᶠ q in 𝓝 p,
      chainDist (pieceAtlas H t) (incl H t b p) (incl H t b q) = dist p q := by
  let A := pieceAtlas H t
  obtain ⟨C, hp⟩ := pieceCharts_cover H t (incl H t b p)
  have hd : incl H t b p ∈ A.dom C := hp
  obtain ⟨R, hR, hbound⟩ := exists_chartClosedBall A C hd
  let U := chartPreimage A C (Metric.ball (A.chart C (incl H t b p)) (R / 4))
  have hU : IsOpen U := isOpen_chartPreimage A C Metric.isOpen_ball
  have hpu : incl H t b p ∈ U :=
    ⟨hd, Metric.mem_ball_self (div_pos hR (by norm_num))⟩
  have hnear : ∀ᶠ q in 𝓝 p, incl H t b q ∈ U :=
    (hU.preimage (incl_continuous H t b)).mem_nhds hpu
  filter_upwards [hnear, common_piece_near H p] with q hqu hpiece
  obtain ⟨c, hpc, hqc⟩ := hpiece
  exact (chainDist_eq_chart_dist A C _ hR hbound hpu hqu).trans
    (chart_dist_on_piece C b c hp hqu.1 hpc hqc)

/-- The inclusion on the packed
surface through the homeomorphism to the actual sewn double. -/
def inclClosed (l : Lengths) (t : Triple) (b : Bool) (p : Pants (thetaHexagon l)) :
    (closedDoubleFamily l t).val.carrier :=
  (closedDoubleHomeomorph l t).symm (incl (thetaHexagon l) t b p)

/-- The centre-based distance identity uses the Riemannian metric of the
uncut model surface, with a neighbourhood in the specified model pants. -/
theorem inclClosed_dist_near (l : Lengths) (t : Triple) (b : Bool)
    (p : Pants (thetaHexagon l)) :
    ∀ᶠ q in 𝓝 p, @edist _ (intrinsicPseudoMetric (closedDoubleSurface l t)).toEDist
      (inclClosed l t b p) (inclClosed l t b q) = ENNReal.ofReal (dist p q) := by
  filter_upwards [incl_chainDist_near (thetaHexagon l) t b p] with q hq
  simpa only [inclClosed, Homeomorph.apply_symm_apply, hq] using
    closedDouble_intrinsic_eq l t (inclClosed l t b p) (inclClosed l t b q)

/-- The side label of the inclusion agrees with the existing closed-double
decomposition. -/
theorem inclClosed_range (l : Lengths) (t : Triple) (b : Bool) :
    range (inclClosed l t b) = closure (closedDoubleSide l t b) := by
  let e := closedDoubleHomeomorph l t
  rw [closedDoubleSide, ← e.preimage_closure, closure_sewnSide]
  ext x
  change x ∈ range (inclClosed l t b) ↔ e x ∈ range (incl (thetaHexagon l) t b)
  constructor
  · rintro ⟨p, rfl⟩
    exact ⟨p, (e.apply_symm_apply _).symm⟩
  · rintro ⟨p, hp⟩
    exact ⟨p, (congrArg e.symm hp).trans (e.symm_apply_apply x)⟩

/-- In oriented arclength the two labelled sides meet by the cuff reflection
`s ↦ t i - s`. -/
theorem inclClosed_glue (l : Lengths) (t : Triple) (i : Fin 3)
    (s : AddCircle (period (thetaHexagon l) i)) :
    inclClosed l t false (cuffParam (thetaHexagon l) i s) =
      inclClosed l t true (cuffParam (thetaHexagon l) i
        (ThetaFamily.Fold.fold (period (thetaHexagon l) i) (t i) s)) :=
  congrArg (closedDoubleHomeomorph l t).symm (glue_eq (thetaHexagon l) t i s)

/-- Both model pants meet the same geodesic with the specified cuff label. -/
theorem inclClosed_cuff_range (l : Lengths) (t : Triple) (b : Bool) (i : Fin 3) :
    range (fun s => inclClosed l t b (cuffParam (thetaHexagon l) i s)) =
      range (closedDoubleCuff l t i).path := by
  let H := thetaHexagon l
  let e := closedDoubleHomeomorph l t
  rw [closedDoubleCuff_range]
  ext x
  change x ∈ range (fun s => inclClosed l t b (cuffParam H i s)) ↔ e x ∈ sewnCuff H t i
  constructor
  · rintro ⟨s, rfl⟩
    change e (e.symm (incl H t b (cuffParam H i s))) ∈ sewnCuff H t i
    rw [e.apply_symm_apply]
    exact incl_cuff_mem H t b i s
  · rintro ⟨s, hs⟩
    have hleft : inclClosed l t false (cuffParam H i s) = x :=
      (congrArg e.symm hs).trans (e.symm_apply_apply x)
    cases b
    · exact ⟨s, hleft⟩
    · exact ⟨ThetaFamily.Fold.fold (period H i) (t i) s,
        (inclClosed_glue l t i s).symm.trans hleft⟩

end Bolza.PaperSkeleton.FNDraft.ModelMetric
