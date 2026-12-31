/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.SurfaceTheta.DoubleTrial.Descent
public import Bolza.PaperSkeleton.SurfaceTheta.DoubleTrial.ChartBound
public import Bolza.PaperSkeleton.SurfaceTheta.DoubleTrial.SewnChart
public import Bolza.PaperSkeleton.SurfaceTheta.DoubleTrial.SewnSegment
import Bolza.ThetaFamily.DoubleAtlasCuffNormalize

@[expose] public section
noncomputable section

namespace Bolza.PaperSkeleton.SurfaceTheta.DoubleTrial.Cuff

open scoped UpperHalfPlane MatrixGroups NNReal
open Set Metric Topology
open HyperbolicPolygons.Hexagon HyperbolicPolygons.Lines
open HyperbolicPants.Gluing
open ThetaFamily.CuffCircle ThetaFamily.Double
open ThetaFamily.DoubleAtlasCuffAxis ThetaFamily.DoubleAtlasCuffNormalize
open ThetaFamily.DoubleAtlasMarkedHalf ThetaFamily.DoubleAtlasRawHalf
open ThetaFamily.DoubleAtlasFoldSewing ThetaFamily.DoubleAtlasSewingDomain
open ThetaFamily.DoubleAtlasPieceChart ThetaFamily.DoubleAtlasPieceCoordinates
open ThetaFamily.AtlasMetric.ChainCharts ThetaFamily.OrbitSurface.ConcreteAtlas
open ThinPartUniformizingAction (nativeSL2)
open Descent ChartBound SewnChart SewnSegment

variable {H : RightAngledHexagon} {t : Fin 3 → ℝ}
variable {K : ℝ≥0} {f : Pants H → ℝ} (hcompat : CuffCompatible t f)

private theorem bound_in_sewn_ball
    {U : Bool → Set (Pants H)}
    (hg : ∀ i s, cuffParam H i s ∈ U false ↔ paired H t i s ∈ U true)
    {chart : sewnDomain H t U → ℍ} (he : IsOpenEmbedding chart)
    {w : ℍ} {R : ℝ} (hrange : range chart = ball w R)
    {axis : Set ℍ}
    (haxis : ∀ i u (h : incl H t false (cuffParam H i u) ∈ sewnDomain H t U),
      chart ⟨_, h⟩ ∈ axis)
    (hsame : ∀ b (x y : U b),
      dist (f x.val) (f y.val) ≤ (K : ℝ) *
        dist (chart (sewnIncl U hg b x)) (chart (sewnIncl U hg b y)))
    (p q : sewnDomain H t U)
    (hp : chart p ∈ ball w (R / 4)) (hq : chart q ∈ ball w (R / 4)) :
    dist (descend f hcompat p.val) (descend f hcompat q.val) ≤
      (K : ℝ) * dist (chart p) (chart q) := by
  let F := descend f hcompat
  have hs (b : Bool) (x y : U b) :
      dist (F (sewnIncl U hg b x).val) (F (sewnIncl U hg b y).val) ≤
        (K : ℝ) * dist (chart (sewnIncl U hg b x)) (chart (sewnIncl U hg b y)) :=
    hsame b x y
  have hcross (x : U false) (y : U true)
      (hx : chart (sewnIncl U hg false x) ∈ ball w (R / 4))
      (hy : chart (sewnIncl U hg true y) ∈ ball w (R / 4)) :
      dist (F (sewnIncl U hg false x).val) (F (sewnIncl U hg true y).val) ≤
        (K : ℝ) * dist (chart (sewnIncl U hg false x)) (chart (sewnIncl U hg true y)) := by
    obtain ⟨z, ⟨z₀, hz₀⟩, ⟨z₁, hz₁⟩, _, hadd⟩ := segment_split hg he hrange haxis x y hx hy
    have h₀ := hs false x z₀
    have h₁ := hs true z₁ y
    rw [hz₀] at h₀
    rw [hz₁] at h₁
    calc
      _ ≤ dist (F (sewnIncl U hg false x).val) (F z.val) +
          dist (F z.val) (F (sewnIncl U hg true y).val) := dist_triangle _ _ _
      _ ≤ (K : ℝ) * dist (chart (sewnIncl U hg false x)) (chart z) +
          (K : ℝ) * dist (chart z) (chart (sewnIncl U hg true y)) := add_le_add h₀ h₁
      _ = _ := by rw [← mul_add, hadd]
  have hrep (z : sewnDomain H t U) :
      z ∈ range (sewnIncl U hg false) ∪ range (sewnIncl U hg true) := by
    rw [sewnIncl_cover hg]
    exact mem_univ _
  rcases hrep p with ⟨x, rfl⟩ | ⟨x, rfl⟩ <;>
    rcases hrep q with ⟨y, rfl⟩ | ⟨y, rfl⟩
  · exact hs false x y
  · exact hcross x y hp hq
  · simpa only [dist_comm] using hcross y x hq hp
  · exact hs true x y

private theorem chartBound_of_marked_halves (hf : LipschitzWith K f)
    (j : Fin 3) (A : CuffAxis H j) (s R : ℝ) (hR : 0 < R)
    (D₀ : MarkedHalf H j A.G s R) (D₁ : MarkedHalf H j A.G (t j - s) R)
    (hD₀ : MarkedPieces D₀) (hD₁ : MarkedPieces D₁) :
    HasChartBound K (descend f hcompat) (incl H t false (cuffParam H j s)) := by
  let U := foldWindows H t j s R
  let hg := marked_halves_pair (t := t) D₀ D₁ A.iso A.carrier
  obtain ⟨a, _, chart, ho, he, hrange, hc, h₀, h₁⟩ :=
    sewn_marked_halves_chart H t j A.G s R hR A.iso A.carrier D₀ D₁
  let g : ∀ b : Bool, U b → ℍ
    | false => fun p => (D₀.chart p).val
    | true => fun p => nativeSL2 a (D₁.chart p).val
  have hpieces (b : Bool) : PieceCoordinates H (U b) (g b) := by
    cases b
    · exact hD₀
    · exact postcompose_pieceCoordinates hD₁ a
  have hchart (b : Bool) (p : U b) : chart (sewnIncl U hg b p) = g b p := by
    cases b
    · exact h₀ p
    · exact h₁ p
  have haxis (i : Fin 3) (u : AddCircle (period H i))
      (h : incl H t false (cuffParam H i u) ∈ sewnDomain H t U) :
      chart ⟨_, h⟩ ∈ (H.line (cuffIndex j)).carrier := by
    have hm : cuffParam H i u ∈ U false := (incl_mem_sewnDomain hg false _).mp h
    have hij : i = j := by
      by_contra hne
      exact D₀.other_cuffs i hne u hm
    subst i
    change chart (sewnIncl U hg false ⟨_, hm⟩) ∈ _
    rw [h₀]
    exact D₀.cuff_image u hm
  let C := asPieceChart hg chart ho he g hpieces hchart
  let V := chartPreimage (pieceAtlas H t) C (ball (A.G s) (R / 4))
  have hcenter : chart ⟨incl H t false (cuffParam H j s), hc⟩ = A.G s := by
    have hm : cuffParam H j s ∈ U false := mem_ball_self hR
    change chart (sewnIncl U hg false ⟨cuffParam H j s, hm⟩) = A.G s
    rw [h₀]
    exact marked_half_coordinate D₀ s (by simpa only [sub_self, abs_zero] using hR) hm
  refine ⟨C, V, isOpen_chartPreimage (pieceAtlas H t) C isOpen_ball, ?_, fun _ hp => hp.1, ?_⟩
  · refine ⟨hc, ?_⟩
    change chartTotal C _ ∈ _
    rw [chartTotal_on C hc]
    change chart ⟨_, hc⟩ ∈ _
    rw [hcenter]
    exact mem_ball_self (by positivity)
  · intro p hp q hq
    have hp' : chart ⟨p, hp.1⟩ ∈ ball (A.G s) (R / 4) := by
      have hm := hp.2
      change chartTotal C p ∈ _ at hm
      rwa [chartTotal_on C hp.1] at hm
    have hq' : chart ⟨q, hq.1⟩ ∈ ball (A.G s) (R / 4) := by
      have hm := hq.2
      change chartTotal C q ∈ _ at hm
      rwa [chartTotal_on C hq.1] at hm
    rw [chartTotal_on C hp.1, chartTotal_on C hq.1]
    refine bound_in_sewn_ball (K := K) hcompat hg he hrange haxis ?_
      ⟨p, hp.1⟩ ⟨q, hq.1⟩ hp' hq'
    intro b x y
    cases b
    · rw [h₀, h₀]
      have hd : dist (D₀.chart x).val (D₀.chart y).val = dist x.val y.val :=
        D₀.chart.dist_eq x y
      rw [hd]
      exact hf.dist_le_mul x.val y.val
    · rw [h₁, h₁, (nativeSL2 a).dist_eq]
      have hd : dist (D₁.chart x).val (D₁.chart y).val = dist x.val y.val :=
        D₁.chart.dist_eq x y
      rw [hd]
      exact hf.dist_le_mul x.val y.val

/-- The marked cuff chart gives the same Lipschitz bound as on the pants,
including when the center is a seam foot. -/
theorem chartBound_at_cuff (hf : LipschitzWith K f) (j : Fin 3)
    (u : AddCircle (period H j)) :
    HasChartBound K (descend f hcompat) (incl H t false (cuffParam H j u)) := by
  obtain ⟨s, rfl⟩ := QuotientAddGroup.mk_surjective u
  obtain ⟨A⟩ := cuffAxis_exists H j
  obtain ⟨δ₀, hδ₀, h₀⟩ := cuff_marked_half_pieces A s
  obtain ⟨δ₁, hδ₁, h₁⟩ := cuff_marked_half_pieces A (t j - s)
  let R := min δ₀ δ₁
  have hR : 0 < R := lt_min hδ₀ hδ₁
  obtain ⟨D₀, hD₀⟩ := h₀ R hR (min_le_left _ _)
  obtain ⟨D₁, hD₁⟩ := h₁ R hR (min_le_right _ _)
  exact chartBound_of_marked_halves hcompat hf j A s R hR D₀ D₁ hD₀ hD₁

end Bolza.PaperSkeleton.SurfaceTheta.DoubleTrial.Cuff
