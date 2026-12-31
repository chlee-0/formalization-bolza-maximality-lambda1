/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.Straightening.CrosscutLift
import Bolza.PaperSkeleton.MetricPants.PiecePathLift

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.HighSystoleGeometryBetaIsolatedLift

open Set Metric Model ClosedGeodesicsLoops Straightening.Simplicity Straightening.CrosscutLift
open scoped UpperHalfPlane

/-- Integer shifts of an equivariant lift project into the same loop trace. -/
theorem lifted_trace_projects {X : Surface} {x : X.carrier} {g : X.group}
    (p : Path x x) (G : ℝ → ℍ)
    (hproj : ∀ t : unitInterval, X.projection (G (t : ℝ)) = p t)
    (hG : ∀ t, G (t + 1) = (g : ℍ ≃ᵢ ℍ) (G t)) :
    MapsTo X.projection (range G) (range p) := by
  rintro _ ⟨t, rfl⟩
  obtain ⟨u, n, hu, he⟩ := reduce_period 0 t
  have hu' : u ∈ Ico (0 : ℝ) 1 := by simpa only [zero_add] using hu
  let v : unitInterval := ⟨u, hu'.1, hu'.2.le⟩
  refine ⟨v, ?_⟩
  rw [he, lift_add_int G hG, projection_invariant]
  exact (hproj v).symm

/-- A translated lift meeting the original lift is the same trace. -/
theorem translated_trace_eq_of_meets {X : Surface} {x : X.carrier} {g : X.group}
    (p : Path x x) (hp : InjOn p {t : unitInterval | (t : ℝ) < 1}) (G : ℝ → ℍ)
    (hproj : ∀ t : unitInterval, X.projection (G (t : ℝ)) = p t)
    (hG : ∀ t, G (t + 1) = (g : ℍ ≃ᵢ ℍ) (G t)) (k : X.group)
    (hmeet : (((k : ℍ ≃ᵢ ℍ) '' range G) ∩ range G).Nonempty) :
    (k : ℍ ≃ᵢ ℍ) '' range G = range G := by
  obtain ⟨w, hw, hw'⟩ := hmeet
  obtain ⟨_, ⟨s, rfl⟩, hz⟩ := hw
  obtain ⟨t, ht⟩ := hw'
  obtain ⟨n, rfl⟩ := deck_eq_zpow_of_lift_eq p hp G hproj hG k (hz.trans ht.symm)
  ext w
  constructor
  · rintro ⟨_, ⟨v, rfl⟩, hv⟩
    exact ⟨v + (n : ℝ), (lift_add_int G hG v n).trans hv⟩
  · rintro ⟨v, rfl⟩
    refine ⟨G (v - (n : ℝ)), mem_range_self _, ?_⟩
    rw [← lift_add_int G hG, sub_add_cancel]

private theorem eq_of_inner_parameter {X : Surface} {x : X.carrier} (p : Path x x)
    (hp : InjOn p {t : unitInterval | (t : ℝ) < 1}) {s t : unitInterval}
    (hs : s ∈ Ioo (0 : unitInterval) 1) (he : p t = p s) : t = s := by
  by_cases ht : (t : ℝ) < 1
  · exact hp ht hs.2 he
  · have ht' : t = 1 := Subtype.ext (le_antisymm t.property.2 (le_of_not_gt ht))
    subst t
    have h : p 0 = p s := p.source.trans (p.target.symm.trans he)
    have hzero : (0 : unitInterval) ∈ {u : unitInterval | (u : ℝ) < 1} := by
      change (0 : ℝ) < 1
      exact zero_lt_one
    exact (hs.1.ne' (hp hzero hs.2 h).symm).elim

private theorem exists_injective_projection_ball (X : Surface) (w : ℍ) :
    ∃ r > 0, InjOn X.projection (ball w r) := by
  obtain ⟨r, hr, hd⟩ := projection_local_distance X w
  refine ⟨r, hr, fun u hu v hv he => ?_⟩
  have hzero := hd u hu v hv
  rw [he, (intrinsicPseudoMetric X).edist_self] at hzero
  exact edist_eq_zero.mp hzero.symm

/-- Near an interior point of the embedded period, the full inverse image
of the loop is contained in that single lifted trace. -/
theorem exists_isolated_period_neighborhood {X : Surface} {x : X.carrier} (p : Path x x)
    (hp : InjOn p {t : unitInterval | (t : ℝ) < 1}) (G : C(ℝ, ℍ))
    (hproj : ∀ t : unitInterval, X.projection (G (t : ℝ)) = p t)
    {s : unitInterval} (hs : s ∈ Ioo (0 : unitInterval) 1) :
    ∃ W : Set ℍ, IsOpen W ∧ IsPreconnected W ∧ G (s : ℝ) ∈ W ∧
      W ∩ (X.projection ⁻¹' range p) ⊆ range G := by
  obtain ⟨r, hr, hB⟩ := exists_injective_projection_ball X (G (s : ℝ))
  let B := ball (G (s : ℝ)) r
  let V : Set unitInterval := (fun t : unitInterval => G (t : ℝ)) ⁻¹' B
  have hV : IsOpen V := isOpen_ball.preimage (G.continuous.comp continuous_subtypeVal)
  have hsV : s ∈ V := mem_ball_self hr
  let U := B ∩ (X.projection ⁻¹' (p '' Vᶜ))ᶜ
  have hK : IsCompact (p '' Vᶜ) :=
    (isCompact_univ.of_isClosed_subset hV.isClosed_compl (subset_univ _)).image p.continuous
  have hU : IsOpen U :=
    isOpen_ball.inter (hK.isClosed.preimage (projection_continuous X)).isOpen_compl
  have hsU : G (s : ℝ) ∈ U := by
    refine ⟨hsV, ?_⟩
    rintro ⟨t, ht, he⟩
    have hts := eq_of_inner_parameter p hp hs (he.trans (hproj s))
    exact ht (hts.symm ▸ hsV)
  have htrace : U ∩ (X.projection ⁻¹' range p) ⊆ range G := by
    rintro w ⟨hw, ⟨t, ht⟩⟩
    have htV : t ∈ V := by
      by_contra hn
      exact hw.2 ⟨t, hn, ht⟩
    have he : G (t : ℝ) = w := hB htV hw.1 ((hproj t).trans ht)
    exact ⟨(t : ℝ), he⟩
  letI halfPlaneLocallyPathConnected : LocallyPathConnectedSpace ℍ :=
    (ThinPartFermi.homeomorph 1 one_ne_zero).locallyPathConnectedSpace
  let W := pathComponentIn U (G (s : ℝ))
  refine ⟨W, hU.pathComponentIn _, (isPathConnected_pathComponentIn hsU).isConnected.isPreconnected,
    mem_pathComponentIn_self hsU, ?_⟩
  exact fun _ hw => htrace ⟨pathComponentIn_subset hw.1, hw.2⟩

end Bolza.PaperSkeleton.BersDraft.HighSystoleGeometryBetaIsolatedLift
