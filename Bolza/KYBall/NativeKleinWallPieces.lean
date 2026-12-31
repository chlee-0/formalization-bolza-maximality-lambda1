/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.NativeKleinPatchAtlas
import Bolza.KYBall.TrialWallChart

/-! The two closed halves of a rectangle in an actual marked Klein chart. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Bolza.KYBall.NativeKleinWallPieces

open Bundle GluedCurve MeasureTheory Set
open scoped ContDiff Manifold UpperHalfPlane
open WPNativeBolzaEvaluation (Geometry)
open ThinPartFermi (Plane)
open NativeKleinPatch (chart)
open NativeKleinPatchAtlas (chart_maximal)

attribute [local instance] T3AxialBaseline.sourcePseudoMetric
  T3AxialBaseline.sourceCharts T3AxialBaseline.sourceManifold

local notation "P" => 𝓘(ℝ, Plane)
local notation "μ[" G "]" => BolzaSpectralInput.nativeVolume G

variable (G : Geometry) (I : ℍ ≃ᵢ ℍ) (z : ℍ)

local notation "C" => chart G I z

/-- The inverse image piece has the exact coordinate set and is measurable
when the coordinate set is compact in the marked chart. -/
theorem compact_piece (T : Set Plane) (hT : IsCompact T) (hsub : T ⊆ (C).target) :
    MeasurableSet ((C).symm '' T) ∧ (C).symm '' T ⊆ (C).source ∧
      T = (C).target ∩ (C).symm ⁻¹' ((C).symm '' T) := by
  letI : T2Space Space := CurveAtlas.topology_model.2.1
  refine ⟨(hT.image_of_continuousOn ((C).continuousOn_symm.mono hsub)).isClosed.measurableSet,
    ?_, ?_⟩
  · rintro _ ⟨p, hp, rfl⟩
    exact (C).map_target (hsub hp)
  · ext p
    constructor
    · intro hp
      exact ⟨hsub hp, mem_image_of_mem _ hp⟩
    · rintro ⟨hp, q, hq, he⟩
      exact ((C).symm.injOn (hsub hq) hp he) ▸ hq

/-- A compact planar null set has zero native volume in the same chart. -/
theorem compact_piece_null (T : Set Plane) (hT : IsCompact T) (hsub : T ⊆ (C).target)
    (hzero : (volume : Measure Plane) T = 0) : μ[G] ((C).symm '' T) = 0 := by
  letI := LocalMaximalityModelMetric.bundle (gC := G.metric)
  let hg := LocalMaximalityCurveDensityRegularity.cover_isometry
    G.metric G.projection G.localDiffeo G.pullback
  obtain ⟨hS, hs, he⟩ := compact_piece G I z T hT hsub
  let ν := ThinPartSourceAtlasVolume.coordinateVolume C
  have hν : ν T = 0 := (withDensity_absolutelyContinuous _ _) hzero
  have hr := ThinPartSourceAtlasVolume.chartMeasure_restrict G.group G.disjoint
    G.projection G.quotient G.projection_eq G.localDiffeo hg C ((C).symm '' T) hS
  rw [ThinPartSourceAtlasVolume.chartMeasure_eq_restrict G.group G.disjoint
      G.projection G.quotient G.projection_eq G.localDiffeo hg C (chart_maximal G I z),
    Measure.restrict_restrict hS, inter_eq_left.mpr hs, ← he,
    Measure.restrict_eq_zero.mpr hν, Measure.map_zero] at hr
  exact Measure.restrict_eq_zero.mp hr

/-- The common edge of the two closed rectangles contributes no native volume. -/
theorem wall_overlap_null {a m b c h : ℝ}
    (h₁ : Icc ((a,c) : Plane) (m,h) ⊆ (C).target)
    (h₂ : Icc ((m,c) : Plane) (b,h) ⊆ (C).target) :
    μ[G] (((C).symm '' Icc ((a,c) : Plane) (m,h)) ∩
      ((C).symm '' Icc ((m,c) : Plane) (b,h))) = 0 := by
  let R₁ := Icc ((a,c) : Plane) (m,h)
  let R₂ := Icc ((m,c) : Plane) (b,h)
  have hn : (volume : Measure Plane) (R₁ ∩ R₂) = 0 := by
    apply measure_mono_null (t := ({m} : Set ℝ) ×ˢ (univ : Set ℝ))
    · intro p hp
      exact ⟨le_antisymm hp.1.2.1 hp.2.1.1, mem_univ _⟩
    · change ((volume : Measure ℝ).prod volume) (({m} : Set ℝ) ×ˢ (univ : Set ℝ)) = 0
      rw [Measure.prod_prod, measure_singleton, zero_mul]
  apply measure_mono_null _ (compact_piece_null G I z (R₁ ∩ R₂)
    (isCompact_Icc.inter_right isClosed_Icc) (inter_subset_left.trans h₁) hn)
  rintro y ⟨⟨p,hp,rfl⟩, q,hq,he⟩
  have hpq : q = p := (C).symm.injOn (h₂ hq) (h₁ hp) he
  exact ⟨p, ⟨hp, hpq ▸ hq⟩, rfl⟩

end Bolza.KYBall.NativeKleinWallPieces

#print axioms Bolza.KYBall.NativeKleinWallPieces.compact_piece
#print axioms Bolza.KYBall.NativeKleinWallPieces.compact_piece_null
#print axioms Bolza.KYBall.NativeKleinWallPieces.wall_overlap_null
