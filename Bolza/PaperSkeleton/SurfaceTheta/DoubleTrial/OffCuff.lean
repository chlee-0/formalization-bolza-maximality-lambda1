/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.SurfaceTheta.DoubleTrial.Descent
public import Bolza.PaperSkeleton.SurfaceTheta.DoubleTrial.ChartBound
import Bolza.ThetaFamily.DoubleAtlasOffCuff
import Bolza.ThetaFamily.DoubleAtlasPieceWindow
import Mathlib.Topology.Homeomorph.Lemmas

@[expose] public section
noncomputable section

namespace Bolza.PaperSkeleton.SurfaceTheta.DoubleTrial.OffCuff

open scoped UpperHalfPlane MatrixGroups NNReal
open Set Metric Topology
open HyperbolicPolygons.Hexagon HyperbolicPolygons.Lines
open HyperbolicPants.Gluing HyperbolicPants.HexagonFaces
open ThetaFamily.CuffCircle ThetaFamily.Double ThetaFamily.DoubleTopology
open ThetaFamily.DoubleAtlasBall ThetaFamily.DoubleAtlasGeometry
open ThetaFamily.DoubleAtlasPieceChart ThetaFamily.DoubleAtlasPieceCoordinates
open ThetaFamily.DoubleAtlasPieceWindow ThetaFamily.DoubleAtlasEmbedding
open ThetaFamily.DoubleAtlasInterior ThetaFamily.DoubleAtlasSeam ThetaFamily.DoubleAtlasOffCuff
open ThinPartUniformizingAction (nativeSL2)
open Descent ChartBound

variable {H : RightAngledHexagon} {t : Fin 3 → ℝ} {K : ℝ≥0} {f : Pants H → ℝ}
variable (hcompat : CuffCompatible t f)

private theorem pants_chart_pieces {b : Bool} {V : Set (Pants H)}
    (hno : ∀ p ∈ V, ∀ i, p ∉ range (cuffParam H i))
    (g : V → ℍ) (hpieces : PieceCoordinates H V g)
    (e : V ≃ₜ (incl H t b '' V)) (he : ∀ x, (e x).val = incl H t b x.val)
    (c k : Bool) :
    ∃ a : SL(2, ℝ), ∀ (q : Piece H)
      (hq : incl H t c (pieceInclusion H k q) ∈ incl H t b '' V),
      g (e.symm ⟨_, hq⟩) = nativeSL2 a (pieceOrientation k q.val) := by
  by_cases hcb : c = b
  · subst c
    obtain ⟨a, ha⟩ := hpieces k
    refine ⟨a, fun q hq => ?_⟩
    have hm : pieceInclusion H k q ∈ V := by
      obtain ⟨x, hx, heq⟩ := hq
      exact (incl_closedEmbedding H t b).injective heq ▸ hx
    let p : V := ⟨pieceInclusion H k q, hm⟩
    have hp : e p = ⟨_, hq⟩ := Subtype.ext (he p)
    rw [← hp, e.symm_apply_apply]
    exact ha q hm
  · refine ⟨1, fun q hq => ?_⟩
    obtain ⟨p, hp, heq⟩ := hq
    rcases (incl_eq_iff H t b c _ _).mp heq with h | h
    · exact (hcb h.1.symm).elim
    · obtain ⟨i, u, hu, _⟩ := h.2
      exact (hno p hp i ⟨u, hu.symm⟩).elim

private theorem chartBound_of_pants_chart (hf : LipschitzWith K f)
    (b : Bool) {V : Set (Pants H)} {p : Pants H} (hp : p ∈ V)
    (hV : IsOpen V) (hno : ∀ q ∈ V, ∀ i, q ∉ range (cuffParam H i))
    (g : V → ℍ) (hg : IsOpenEmbedding g) (hi : Isometry g)
    (hpieces : PieceCoordinates H V g) :
    HasChartBound K (descend f hcompat) (incl H t b p) := by
  let W := incl H t b '' V
  have hW : IsOpen W := incl_image_open H t b hV hno
  let e : V ≃ₜ W := (incl_closedEmbedding H t b).isEmbedding.homeomorphImage V
  have he (q : V) : (e q).val = incl H t b q.val := rfl
  let C : PieceChart H t :=
    ⟨W, g ∘ e.symm, hW, hg.comp e.symm.isOpenEmbedding,
      pants_chart_pieces hno g hpieces e he⟩
  refine ⟨C, W, hW, ⟨p, hp, rfl⟩, subset_rfl, ?_⟩
  intro x hx y hy
  let x' := e.symm ⟨x, hx⟩
  let y' := e.symm ⟨y, hy⟩
  have hx' : incl H t b x'.val = x :=
    (he x').symm.trans (congrArg Subtype.val (e.apply_symm_apply ⟨x, hx⟩))
  have hy' : incl H t b y'.val = y :=
    (he y').symm.trans (congrArg Subtype.val (e.apply_symm_apply ⟨y, hy⟩))
  have hFx : descend f hcompat x = f x'.val := hx' ▸ descend_incl f hcompat b x'.val
  have hFy : descend f hcompat y = f y'.val := hy' ▸ descend_incl f hcompat b y'.val
  rw [hFx, hFy, chartTotal_on C hx, chartTotal_on C hy]
  change dist (f x'.val) (f y'.val) ≤ (K : ℝ) * dist (g x') (g y')
  rw [hi.dist_eq]
  exact hf.dist_le_mul x'.val y'.val

private theorem interior_chartBound (hf : LipschitzWith K f) (b c : Bool)
    (p : Piece H) (hp : p.val ∈ strictOff H ∅) :
    HasChartBound K (descend f hcompat) (incl H t b (pieceInclusion H c p)) := by
  obtain ⟨r, hr, E, hE, hn⟩ := interior_ball_chart H c p hp
  have hseams : p ∉ seamSet H := by
    intro h
    obtain ⟨j, hj⟩ := mem_iUnion.mp h
    exact not_mem_side_of_strict H (hp (seamIndex j) (notMem_empty _)) hj
  obtain ⟨s, hs, hother⟩ := piece_ball_avoids_other H c p hseams
  let V := ball (pieceInclusion H c p) r ∩ ball (pieceInclusion H c p) s
  let j : V → ball (pieceInclusion H c p) r := fun z => ⟨z.val, z.property.1⟩
  have hV : IsOpen V := isOpen_ball.inter isOpen_ball
  have hj : IsOpenEmbedding j :=
    IsOpenEmbedding.of_comp j isOpen_ball.isOpenEmbedding_subtypeVal hV.isOpenEmbedding_subtypeVal
  let g : V → ℍ := fun z => (E (j z)).val
  have hg : IsOpenEmbedding g := isOpen_ball.isOpenEmbedding_subtypeVal.comp
    (E.toHomeomorph.isOpenEmbedding.comp hj)
  have hi : Isometry g := Isometry.of_dist_eq fun x y => E.dist_eq (j x) (j y)
  have hpieces : PieceCoordinates H V g := by
    apply single_pieceCoordinates c 1
    · intro q hq
      rw [nativeSL2.map_one]
      exact hE q hq.1
    · intro q hq
      exact hother q hq.2
  exact chartBound_of_pants_chart hcompat hf b (V := V)
    ⟨mem_ball_self hr, mem_ball_self hs⟩
    hV (fun q hq => hn q hq.1) g hg hi hpieces

private theorem seam_chartBound (hf : LipschitzWith K f) (b : Bool) (i : Fin 3) (p : Piece H)
    (hp : p.val ∈ (H.line (seamIndex i)).carrier) (hs : p.val ∈ strictOff H {seamIndex i}) :
    HasChartBound K (descend f hcompat) (incl H t b (left H p)) := by
  obtain ⟨r, hr, E, h₀, h₁, hn⟩ := seam_ball_chart H i p hp hs
  let g : ball (left H p) r → ℍ := fun z => (E z).val
  have hg : IsOpenEmbedding g :=
    isOpen_ball.isOpenEmbedding_subtypeVal.comp E.toHomeomorph.isOpenEmbedding
  have hi : Isometry g := Isometry.of_dist_eq fun x y => E.dist_eq x y
  exact chartBound_of_pants_chart hcompat hf b (V := ball (left H p) r)
    (mem_ball_self hr) isOpen_ball hn g hg hi
    (reflected_pieceCoordinates (H.line (seamIndex i)) h₀ h₁)

/-- Off the cuffs the pants ball comparison applies, also at points on
an internal hexagon seam. -/
theorem chartBound_off_cuffs (hf : LipschitzWith K f) (b : Bool) (p : Pants H)
    (hp : ∀ i, p ∉ range (cuffParam H i)) :
    HasChartBound K (descend f hcompat) (incl H t b p) := by
  have hcover : p ∈ range (left H) ∪ range (right H) := by
    rw [range_left_union_right]
    exact mem_univ _
  have hrep : ∃ (c : Bool) (q : Piece H), p = pieceInclusion H c q := by
    rcases hcover with ⟨q, rfl⟩ | ⟨q, rfl⟩
    · exact ⟨false, q, rfl⟩
    · exact ⟨true, q, rfl⟩
  obtain ⟨c, q, rfl⟩ := hrep
  rcases active_classification H c q hp with h | ⟨i, hi, hs⟩
  · exact interior_chartBound hcompat hf b c q h
  · have hseam : pieceInclusion H c q = left H q := by
      cases c
      · rfl
      · exact (seam_identified H q
          (mem_iUnion.mpr ⟨i, (mem_side_iff H _ _).mpr ⟨q.property, hi⟩⟩)).symm
    rw [hseam]
    exact seam_chartBound hcompat hf b i q hi hs

end Bolza.PaperSkeleton.SurfaceTheta.DoubleTrial.OffCuff
