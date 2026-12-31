/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThetaFamily.DoubleAtlasMarkedHalf
public import Bolza.ThetaFamily.DoubleCuffs
import Mathlib.Topology.Algebra.Group.Quotient

@[expose] public section
noncomputable section

namespace Bolza.ThetaFamily.DoubleAtlasCuffMetric

open Set Metric Topology
open HyperbolicPolygons.Hexagon HyperbolicPants.Gluing HyperbolicPants.CuffGeodesic
open ThetaFamily.CuffCircle ThetaFamily.DoubleCuffs ThetaFamily.DoubleAtlasMarkedHalf

/-- The G3b local length law in physical arclength, after passing to
the actual cuff circle and lifting to reals near a marked point. -/
theorem cuff_dist_local (H : RightAngledHexagon) (j : Fin 3) (s : ℝ) :
    ∃ δ > 0, ∀ x y : ℝ, |x-s| < δ → |y-s| < δ →
      dist (cuffParam H j (x : AddCircle (period H j)))
        (cuffParam H j (y : AddCircle (period H j))) = |x-y| := by
  let ℓ := period H j
  have hℓ : 0 < ℓ := period_pos H j
  obtain ⟨R, hR, h⟩ := cuff_locally_geodesic H j (s / ℓ)
  have hnear (a : ℝ) (ha : |a-s| < R*ℓ) : |a/ℓ-s/ℓ| < R := by
    rw [← sub_div, abs_div, abs_of_pos hℓ]
    exact (div_lt_iff₀ hℓ).mpr ha
  refine ⟨R*ℓ, mul_pos hR hℓ, fun x y hx hy => ?_⟩
  rw [cuffParam_coe, cuffParam_coe]
  have hd := h (x/ℓ) (y/ℓ) (hnear x hx) (hnear y hy)
  rw [← sub_div, abs_div, abs_of_pos hℓ] at hd
  change dist (periodicCuff H j (x/ℓ)) (periodicCuff H j (y/ℓ)) = ℓ * (|x-y| / ℓ) at hd
  rw [hd, ← mul_div_assoc, mul_div_cancel_left₀ _ hℓ.ne']

/-- A sufficiently small pants ball cuts out a subarc of any prescribed
open lifted cuff arc. -/
theorem cuff_lift_near (H : RightAngledHexagon) (j : Fin 3) (s η : ℝ) (hη : 0 < η) :
    ∃ δ > 0, ∀ u : AddCircle (period H j), cuffParam H j u ∈ ball (cuffParam H j s) δ →
      nearArc (period H j) s η u := by
  letI positivePeriod : Fact (0 < period H j) := ⟨period_pos H j⟩
  let A : Set (AddCircle (period H j)) := (fun a : ℝ => (a : AddCircle (period H j))) '' ball s η
  have hopen : IsOpen A := QuotientAddGroup.isOpenMap_coe _ isOpen_ball
  have hc : IsClosed (cuffParam H j '' Aᶜ) :=
    ((cuffParam_continuous H j).isClosedEmbedding (cuffParam_injective H j)).isClosedMap _
      hopen.isClosed_compl
  have hs : cuffParam H j (s : AddCircle (period H j)) ∈ (cuffParam H j '' Aᶜ)ᶜ := by
    rintro ⟨u, hu, he⟩
    exact hu ⟨s, mem_ball_self hη, (cuffParam_injective H j he).symm⟩
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hc.isOpen_compl _ hs
  refine ⟨δ, hδ, fun u hu => ?_⟩
  have hAu : u ∈ A := by
    by_contra hn
    exact hball hu ⟨u, hn, rfl⟩
  obtain ⟨a, ha, he⟩ := hAu
  exact ⟨a, by simpa only [mem_ball, Real.dist_eq] using ha, he⟩

/-- At a specified cuff the other two cuffs are a positive pants
distance away. -/
theorem cuff_ball_avoids_others (H : RightAngledHexagon) (j : Fin 3) (s : ℝ) :
    ∃ δ > 0, ∀ k : Fin 3, k ≠ j → ∀ u : AddCircle (period H k),
      cuffParam H k u ∉ ball (cuffParam H j s) δ := by
  let K := {k : Fin 3 // k ≠ j}
  let A : Set (Pants H) := ⋃ k : K, range (cuffParam H k.val)
  have hc : IsClosed A := by
    apply isClosed_iUnion_of_finite
    intro k
    letI positivePeriod : Fact (0 < period H k.val) := ⟨period_pos H k.val⟩
    exact (isCompact_range (cuffParam_continuous H k.val)).isClosed
  have hp : cuffParam H j (s : AddCircle (period H j)) ∈ Aᶜ := by
    intro hmem
    obtain ⟨k, hk⟩ := mem_iUnion.mp hmem
    exact disjoint_left.mp (cuffParam_disjoint H k.property) hk (mem_range_self _)
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hc.isOpen_compl _ hp
  exact ⟨δ, hδ, fun k hk u hu => hball hu (mem_iUnion.mpr ⟨⟨k, hk⟩, mem_range_self u⟩)⟩

end Bolza.ThetaFamily.DoubleAtlasCuffMetric
