/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThinPartUniversalCover

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Bolza.ThinPartDeckMetric
open Topology Set Filter MeasureTheory
open scoped UpperHalfPlane ContDiff Manifold ENNReal
open ThinPartHyperbolicDistance
local notation "C" => 𝓘(ℝ, ℂ)
local notation "R" => 𝓘(ℝ, ℝ)

/-- The triangle inequality and an actual preserved pair give the native speed bound. -/
theorem slope_le (F : ℍ → ℍ) (G : ℝ → ℍ) (z : ℍ) (t s : ℝ) (hts : t < s)
    (he : dist (F (G t)) (F (G s)) = dist (G t) (G s)) :
    slope (fun u => dist z (F (G u))) t s ≤
      ‖slope (ambient G) t s‖ / Real.sqrt ((G t).im * (G s).im) := by
  have hd : 0 ≤ (s-t)⁻¹ := inv_nonneg.mpr (sub_pos.mpr hts).le
  change (s-t)⁻¹ * (dist z (F (G s))-dist z (F (G t))) ≤ _
  calc
    _ ≤ (s-t)⁻¹ * dist (G t) (G s) := by
      apply mul_le_mul_of_nonneg_left _ hd
      linarith [dist_triangle z (F (G t)) (F (G s))]
    _ = slope (fun u => dist (G t) (G u)) t s := by simp [slope]
    _ ≤ _ := distance_slope_le G (G t) t s hts

/-- Local radial distance preservation controls the actual right-hand Dini slopes. -/
theorem local_slope_bound (F : ℍ → ℍ)
    (hl : ∀ z, ∀ᶠ w in 𝓝 z, dist (F z) (F w) = dist z w)
    (G : ℝ → ℍ) (hG : ContMDiff R C 1 G) (z : ℍ) (t r : ℝ)
    (hr : speed G t < r) :
    ∃ᶠ s in nhdsWithin t (Ioi t), slope (fun u => dist z (F (G u))) t s < r := by
  have he := (hG.continuous.continuousAt.tendsto.eventually (hl (G t))).filter_mono
    (nhdsWithin_le_nhds : nhdsWithin t (Ioi t) ≤ 𝓝 t)
  have hq := (norm_slope_limit G hG t) (isOpen_Iio.mem_nhds hr)
  have hh : ∀ᶠ s in nhdsWithin t (Ioi t), slope (fun u => dist z (F (G u))) t s < r := by
    filter_upwards [he,hq,self_mem_nhdsWithin] with s hs hq hts
    exact (slope_le F G z t s hts hs).trans_lt hq
  exact hh.frequently

/-- Integrate local distance preservation along each actual C1 hyperbolic path. -/
theorem dist_le_speed (F : ℍ → ℍ) (hF : Continuous F)
    (hl : ∀ z, ∀ᶠ w in 𝓝 z, dist (F z) (F w) = dist z w)
    (G : ℝ → ℍ) (hG : ContMDiff R C 1 G) (a b : ℝ) (hab : a ≤ b) :
    dist (F (G a)) (F (G b)) ≤ ∫ t in a..b, speed G t := by
  have hc := speed_continuous G hG
  have hB (t : ℝ) : HasDerivAt (fun u => ∫ s in a..u, speed G s) (speed G t) t :=
    intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable a t)
      hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  have hBc : Continuous (fun u => ∫ s in a..u, speed G s) :=
    continuous_iff_continuousAt.mpr (fun t => (hB t).continuousAt)
  have hb := image_le_of_liminf_slope_right_le_deriv_boundary (a := a) (b := b)
    ((continuous_const.dist (hF.comp hG.continuous)).continuousOn)
    (by simp : dist (F (G a)) (F (G a)) ≤ ∫ s in a..a, speed G s) hBc.continuousOn
    (fun t _ => (hB t).hasDerivWithinAt)
    (fun t _ r hr => local_slope_bound F hl G hG (F (G a)) t r hr)
  exact hb ⟨hab,le_rfl⟩

/-- Genuine minimizing paths turn the local metric law into global nonexpansion. -/
theorem nonexpanding (F : ℍ → ℍ) (hF : Continuous F)
    (hl : ∀ z, ∀ᶠ w in 𝓝 z, dist (F z) (F w) = dist z w) (z w : ℍ) :
    dist (F z) (F w) ≤ dist z w := by
  obtain ⟨G,hG,h0,h1,hL⟩ := exists_minimizing_path z w
  have hi := dist_le_speed F hF hl G (hG.of_le (by simp)) 0 1 zero_le_one
  rw [h0,h1,intervalIntegral.integral_of_le zero_le_one,restrict_Ioc_eq_restrict_Icc] at hi
  have he := hL
  rw [conformalPathLength_eq_integral G (hG.of_le (by simp)),edist_dist] at he
  have hh := congrArg ENNReal.toReal he
  simp only [ENNReal.toReal_ofReal (integral_nonneg (fun _ => speed_nonneg G _)),
    ENNReal.toReal_ofReal dist_nonneg] at hh
  exact hi.trans_eq hh

section
variable {M : Type*} [PseudoEMetricSpace M] (π : ℍ → M)
variable (hπ : ∀ z, ∀ᶠ w in 𝓝 z, edist (π z) (π w) = edist z w)
include hπ

/-- The specified covering's local metric law and projection equation force the deck germ law. -/
theorem deck_local_distance (g : deck π) (z : ℍ) :
    ∀ᶠ w in 𝓝 z, dist (g • z) (g • w) = dist z w := by
  have hg := ((g : ℍ ≃ₜ ℍ).continuous.continuousAt.tendsto.eventually (hπ (g • z)))
  filter_upwards [hπ z,hg] with w hw hgw
  have hgw' : edist (π (g • z)) (π (g • w)) = edist (g • z) (g • w) := hgw
  have he : edist (g • z) (g • w) = edist z w := by
    calc
      _ = edist (π (g • z)) (π (g • w)) := hgw'.symm
      _ = edist (π z) (π w) :=
        congrArg₂ (fun a b : M => edist a b) (deck.proj_smul g z) (deck.proj_smul g w)
      _ = edist z w := hw
  have hh := congrArg ENNReal.toReal he
  simpa only [edist_dist,ENNReal.toReal_ofReal dist_nonneg] using hh

/-- Apply nonexpansion to both actual inverse deck homeomorphisms. -/
theorem deck_isometry (g : deck π) : Isometry (fun z : ℍ => g • z) := by
  apply Isometry.of_dist_eq
  intro z w
  apply le_antisymm
  · exact nonexpanding (fun z => g • z) (g : ℍ ≃ₜ ℍ).continuous (deck_local_distance π hπ g) z w
  · have hi := nonexpanding (fun z => g⁻¹ • z) (g⁻¹ : ℍ ≃ₜ ℍ).continuous
      (deck_local_distance π hπ g⁻¹) (g • z) (g • w)
    simpa only [inv_smul_smul] using hi

/-- The entire deck group has a coherent effective representation by actual native isometries. -/
def representation : deck π →* (ℍ ≃ᵢ ℍ) where
  toFun g := { (g : ℍ ≃ₜ ℍ).toEquiv with isometry_toFun := deck_isometry π hπ g }
  map_one' := by ext z; rfl
  map_mul' g k := by ext z; rfl

theorem representation_apply (g : deck π) (z : ℍ) : representation π hπ g z = g • z := rfl

theorem representation_injective : Function.Injective (representation π hπ) := by
  intro g k he
  apply Subtype.ext
  apply Homeomorph.ext
  intro z
  exact congrArg (fun e : ℍ ≃ᵢ ℍ => e z) he

/-- The full effective native image, without a pointwise SL2 choice. -/
def nativeGroup : Subgroup (ℍ ≃ᵢ ℍ) := (representation π hπ).range

/-- The explicitly constructed lift between fiber points is globally a hyperbolic isometry. -/
theorem constructed_lift_isometry (cov : IsCoveringMap π) (a b : ℍ) (hab : π a = π b) :
    Isometry (ThinPartUniversalCover.deckHomeomorph π cov a b hab) :=
  deck_isometry π hπ (ThinPartUniversalCover.deckOf π cov a b hab)

/-- Fiber equivalence for the complete native image uses the constructed deck lift. -/
theorem fiber_native (cov : IsCoveringMap π) (a b : ℍ) :
    π a = π b ↔ ∃ g : nativeGroup π hπ, (g : ℍ ≃ᵢ ℍ) a = b := by
  constructor
  · intro hab
    let g := ThinPartUniversalCover.deckOf π cov a b hab
    exact ⟨⟨representation π hπ g,⟨g,rfl⟩⟩,ThinPartUniversalCover.deckOf_base π cov a b hab⟩
  · rintro ⟨⟨g,hg⟩,he⟩
    obtain ⟨k,rfl⟩ := hg
    exact (deck.proj_smul k a).symm.trans (congrArg π he)

/-- The effective isometry image inherits actual disjoint neighborhoods from the covering. -/
theorem native_localDisjoint (cov : IsCoveringMap π) (surj : Function.Surjective π) :
    ThinPartAmbientCharts.LocalDisjoint (nativeGroup π hπ) := by
  intro z
  obtain ⟨U,hU,hh⟩ := ThinPartUniversalCover.deck_disjoint π cov surj z
  refine ⟨U,hU,?_⟩
  rintro ⟨g,hg⟩ hi
  obtain ⟨k,rfl⟩ := hg
  have hk : k = 1 := hh k hi
  apply Subtype.ext
  exact (congrArg (representation π hπ) hk).trans (representation π hπ).map_one

/-- The entire native isometry orbit quotient recovers the specified covered source. -/
def nativeSourceHomeomorph (cov : IsCoveringMap π) (surj : Function.Surjective π) :
    ThinPartEmbeddedCollar.Ambient (nativeGroup π hπ) ≃ₜ M := by
  let e : ThinPartEmbeddedCollar.Ambient (nativeGroup π hπ) ≃ₜ Quotient (Setoid.ker π) :=
    Homeomorph.Quotient.congrRight (fun a b => (fiber_native π hπ cov a b).symm)
  exact e.trans (Topology.IsQuotientMap.homeomorph (f := ⟨π,cov.continuous⟩) (cov.isQuotientMap surj))

theorem nativeSourceHomeomorph_projection (cov : IsCoveringMap π) (surj : Function.Surjective π) (z : ℍ) :
    nativeSourceHomeomorph π hπ cov surj (ThinPartEmbeddedCollar.ambientProjection (nativeGroup π hπ) z) = π z := rfl

/-- Compactness transfers to the entire constructed native quotient. -/
theorem native_compact (cov : IsCoveringMap π) (surj : Function.Surjective π) [CompactSpace M] :
    CompactSpace (ThinPartEmbeddedCollar.Ambient (nativeGroup π hπ)) :=
  (nativeSourceHomeomorph π hπ cov surj).symm.compactSpace

end

/-- The existing actual analytic quotient supplies the metric premise from its derived intrinsic distance. -/
theorem ambient_metric_input (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : ThinPartAmbientCharts.LocalDisjoint Γ)
    (ha : ThinPartAmbientCharts.AnalyticAction Γ) :
    letI := ThinPartAmbientLengthMetric.emetric Γ h ha
    ∀ z, ∀ᶠ w in 𝓝 z,
      edist (ThinPartEmbeddedCollar.ambientProjection Γ z) (ThinPartEmbeddedCollar.ambientProjection Γ w) = edist z w := by
  letI := ThinPartAmbientLengthMetric.emetric Γ h ha
  intro z
  obtain ⟨r,hr,hh⟩ := ThinPartAmbientLengthMetric.projection_local_distance Γ h ha z
  filter_upwards [Metric.ball_mem_nhds z hr] with w hw
  exact hh z (Metric.mem_ball_self hr) w hw

/-- Every deck map of the constructed analytic quotient is metrically controlled by the new adapter. -/
theorem ambient_deck_isometry (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : ThinPartAmbientCharts.LocalDisjoint Γ)
    (ha : ThinPartAmbientCharts.AnalyticAction Γ)
    (g : deck (ThinPartEmbeddedCollar.ambientProjection Γ)) : Isometry (fun z : ℍ => g • z) := by
  letI := ThinPartAmbientLengthMetric.emetric Γ h ha
  exact deck_isometry (ThinPartEmbeddedCollar.ambientProjection Γ) (ambient_metric_input Γ h ha) g

/-- A literal unit-period lift is nontrivial and realizes the new metric adapter. -/
theorem genuine_cyclic_metric_deck :
    let Γ := ThinPartEmbeddedCollar.periodGroup 1
    let π := ThinPartEmbeddedCollar.ambientProjection Γ
    ∃ g : deck π, g ≠ 1 ∧ dist (g • UpperHalfPlane.I) UpperHalfPlane.I = 1 ∧
      Isometry (fun z : ℍ => g • z) := by
  let Γ := ThinPartEmbeddedCollar.periodGroup 1
  let π := ThinPartEmbeddedCollar.ambientProjection Γ
  let h := ThinPartAmbientCharts.cyclic_localDisjoint 1
  let ha := ThinPartAmbientCharts.cyclic_analytic 1
  let cov := ThinPartAmbientCharts.projection_covering Γ h
  let b := ThinPartFermiQuotient.shift 1 1 UpperHalfPlane.I
  have hab : π UpperHalfPlane.I = π b := by
    apply (ThinPartEmbeddedCollar.ambientProjection_eq_iff Γ _ _).mpr
    exact ⟨⟨ThinPartEmbeddedCollar.shiftEquiv 1 1,
      (ThinPartEmbeddedCollar.periodGroup_iff 1 _).mpr ⟨1,by simp only [Int.cast_one]⟩⟩,rfl⟩
  let g := ThinPartUniversalCover.deckOf π cov UpperHalfPlane.I b hab
  have hg : g • UpperHalfPlane.I = b := ThinPartUniversalCover.deckOf_base π cov _ _ hab
  have hd : dist b UpperHalfPlane.I = 1 := by
    have hh := ThinPartUniformizingAction.periodMatrix_displacement 1 (by norm_num)
    rw [ThinPartUniformizingAction.periodMatrix_native] at hh
    change dist UpperHalfPlane.I b = 1 at hh
    exact (dist_comm b UpperHalfPlane.I).trans hh
  refine ⟨g,?_,?_,ambient_deck_isometry Γ h ha g⟩
  · intro he
    have hh := hg
    rw [he,one_smul] at hh
    rw [← hh,dist_self] at hd
    norm_num at hd
  · rw [hg]; exact hd

end Bolza.ThinPartDeckMetric
