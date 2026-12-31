/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThetaFamily.DoubleAtlasSewingDomain
public import Bolza.ThetaFamily.AtlasMetric.NativeSegment

@[expose] public section
noncomputable section

namespace Bolza.PaperSkeleton.SurfaceTheta.DoubleTrial.SewnSegment

open scoped UpperHalfPlane unitInterval
open Set Metric Topology
open HyperbolicPolygons.Hexagon HyperbolicPants.Gluing
open ThetaFamily.CuffCircle ThetaFamily.Double
open ThetaFamily.DoubleAtlasSewingDomain
open ThetaFamily.AtlasMetric

private theorem segment_stays_in_ball {w p q : ℍ} {R : ℝ}
    (hp : p ∈ ball w (R / 4)) (hq : q ∈ ball w (R / 4))
    (g : Path p q) (hg : ∀ s u : unitInterval, dist (g s) (g u) = dist p q * |(s : ℝ) - u|)
    (s : unitInterval) : g s ∈ ball w R := by
  have hs := hg s 0
  change dist (g s) (g 0) = dist p q * |(s : ℝ) - 0| at hs
  rw [g.source, sub_zero, abs_of_nonneg s.property.1] at hs
  have hsp : dist (g s) p ≤ dist p q :=
    hs.le.trans (mul_le_of_le_one_right dist_nonneg s.property.2)
  have hpq := dist_triangle p w q
  rw [dist_comm w q] at hpq
  have hp' : dist p w < R / 4 := hp
  have hq' : dist q w < R / 4 := hq
  have hpos : 0 < R / 4 := lt_of_le_of_lt dist_nonneg hp'
  apply mem_ball.mpr
  linarith only [hsp, hpq, hp', hq', hpos, dist_triangle (g s) p w]

private theorem segment_add_dist {p q : ℍ} (g : Path p q)
    (hg : ∀ s u : unitInterval, dist (g s) (g u) = dist p q * |(s : ℝ) - u|)
    (s : unitInterval) : dist p (g s) + dist (g s) q = dist p q := by
  have h₀ := hg 0 s
  have h₁ := hg s 1
  rw [g.source] at h₀
  rw [g.target] at h₁
  rw [h₀, h₁]
  change dist p q * |0 - (s : ℝ)| + dist p q * |(s : ℝ) - 1| = dist p q
  rw [zero_sub, abs_neg, abs_of_nonneg s.property.1,
    abs_of_nonpos (sub_nonpos.mpr s.property.2)]
  ring

variable {H : RightAngledHexagon} {t : Fin 3 → ℝ} {U : Bool → Set (Pants H)}

/-- The native segment between opposite halves of the quarter-ball meets
their common cuff inside the full sewn ball. The two distances add there. -/
theorem segment_split
    (hg : ∀ i s, cuffParam H i s ∈ U false ↔ paired H t i s ∈ U true)
    {chart : sewnDomain H t U → ℍ} (he : IsOpenEmbedding chart)
    {w : ℍ} {R : ℝ} (hrange : range chart = ball w R)
    {axis : Set ℍ}
    (haxis : ∀ i u (h : incl H t false (cuffParam H i u) ∈ sewnDomain H t U),
      chart ⟨_, h⟩ ∈ axis)
    (p : U false) (q : U true)
    (hp : chart (sewnIncl U hg false p) ∈ ball w (R / 4))
    (hq : chart (sewnIncl U hg true q) ∈ ball w (R / 4)) :
    ∃ (z : sewnDomain H t U), z ∈ range (sewnIncl U hg false) ∧
      z ∈ range (sewnIncl U hg true) ∧
      chart z ∈ axis ∧
      dist (chart (sewnIncl U hg false p)) (chart z) +
        dist (chart z) (chart (sewnIncl U hg true q)) =
        dist (chart (sewnIncl U hg false p)) (chart (sewnIncl U hg true q)) := by
  classical
  let a := sewnIncl U hg false p
  let b := sewnIncl U hg true q
  obtain ⟨g, hd⟩ := NativeSegment.exists_segment (chart a) (chart b)
  have hm (s : unitInterval) : g s ∈ range chart :=
    hrange.symm ▸ segment_stays_in_ball hp hq g hd s
  let liftPath (s : unitInterval) := (hm s).choose
  have hl (s : unitInterval) : chart (liftPath s) = g s := (hm s).choose_spec
  have hcont : Continuous liftPath := he.isEmbedding.continuous_iff.mpr (by
    rw [show chart ∘ liftPath = ⇑g from funext hl]
    exact g.continuous)
  let S₀ := liftPath ⁻¹' range (sewnIncl U hg false)
  let S₁ := liftPath ⁻¹' range (sewnIncl U hg true)
  have h₀ : IsClosed S₀ := (sewnIncl_closed hg false).isClosed_range.preimage hcont
  have h₁ : IsClosed S₁ := (sewnIncl_closed hg true).isClosed_range.preimage hcont
  have hcover : (univ : Set unitInterval) ⊆ S₀ ∪ S₁ := by
    intro s _
    change liftPath s ∈ range (sewnIncl U hg false) ∪ range (sewnIncl U hg true)
    rw [sewnIncl_cover hg]
    exact mem_univ _
  have hstart : liftPath 0 = a := he.injective ((hl 0).trans g.source)
  have hfinish : liftPath 1 = b := he.injective ((hl 1).trans g.target)
  have hs₀ : ((univ : Set unitInterval) ∩ S₀).Nonempty :=
    ⟨0, mem_univ _, ⟨p, hstart.symm⟩⟩
  have hs₁ : ((univ : Set unitInterval) ∩ S₁).Nonempty :=
    ⟨1, mem_univ _, ⟨q, hfinish.symm⟩⟩
  obtain ⟨s, _, hleft, hright⟩ :=
    isPreconnected_closed_iff.mp isPreconnected_univ S₀ S₁ h₀ h₁ hcover hs₀ hs₁
  refine ⟨liftPath s, hleft, hright, ?_, ?_⟩
  · obtain ⟨x, hx⟩ := hleft
    obtain ⟨y, hy⟩ := hright
    have hxy : incl H t false x.val = incl H t true y.val :=
      congrArg Subtype.val (hx.trans hy.symm)
    rcases (incl_eq_iff H t false true _ _).mp hxy with hsame | ⟨_, i, u, hu, _⟩
    · exact (Bool.false_ne_true hsame.1).elim
    · have hz : (liftPath s).val = incl H t false (cuffParam H i u) :=
        (congrArg Subtype.val hx).symm.trans (congrArg (incl H t false) hu)
      have hm : incl H t false (cuffParam H i u) ∈ sewnDomain H t U :=
        hz ▸ (liftPath s).property
      have hsub : liftPath s = ⟨_, hm⟩ := Subtype.ext hz
      rw [hsub]
      exact haxis i u hm
  · rw [hl]
    exact segment_add_dist g hd s

end Bolza.PaperSkeleton.SurfaceTheta.DoubleTrial.SewnSegment
