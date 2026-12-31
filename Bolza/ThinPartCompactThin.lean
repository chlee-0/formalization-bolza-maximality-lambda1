/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThinPartClosedLoops

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Bolza.ThinPartCompactThin
open Topology Set MeasureTheory Bundle
open scoped UpperHalfPlane MatrixGroups ContDiff Manifold ENNReal
open ThinPartFermi ThinPartEmbeddedCollar ThinPartAmbientCharts ThinPartUniformizingAction
open ThinPartHyperbolicNormalForm ThinPartConjugatedAction ThinPartConjugatedGeometry
open ThinPartAmbientScalarH1 ThinPartClosedLoops
local notation "P" => 𝓘(ℝ,Plane)
variable (Λ : Subgroup SL(2,ℝ)) [DiscreteTopology Λ] [IsMulTorsionFree Λ]
local notation "Γ" => nativeGroup Λ
local notation "h" => nativeGroup_localDisjoint Λ
local notation "ha" => nativeGroup_analytic Λ

/-- The named matrix normalization preserves the actual source C1 length infimum. -/
theorem normalized_systole (p : SL(2,ℝ)) :
    c1Systole (nativeGroup (normalizedGroup Λ p)) (normalized_localDisjoint Λ p)
      (nativeGroup_analytic (normalizedGroup Λ p)) = c1Systole Γ h ha := by
  have transfer (Δ : Subgroup (ℍ ≃ᵢ ℍ))
      (he : Δ = conjugated Γ (nativeSL2 p)) (hd : LocalDisjoint Δ) (had : AnalyticAction Δ) :
      c1Systole Δ hd had = c1Systole Γ h ha := by
    subst Δ
    exact c1Systole_conjugation Γ p h ha
  exact transfer _ (nativeGroup_normalized Λ p) (normalized_localDisjoint Λ p) (nativeGroup_analytic _)

open scoped Bundle in
/-- The literal full all-H1 variational input transfers to the named normalized matrix quotient. -/
theorem normalized_variational (p : SL(2,ℝ)) (A : ThinPartAmbientL2.Cover Γ h)
    (B : ThinPartAmbientL2.Cover (nativeGroup (normalizedGroup Λ p)) (normalized_localDisjoint Λ p))
    (lambda : ℝ) :
    letI := chartedSpace Γ h
    letI := analytic_manifold Γ h ha
    letI : RiemannianBundle (fun q : Ambient Γ => TangentSpace P q) := ThinPartAmbientMetric.bundle Γ h ha
    letI := chartedSpace (nativeGroup (normalizedGroup Λ p)) (normalized_localDisjoint Λ p)
    letI := analytic_manifold (nativeGroup (normalizedGroup Λ p)) (normalized_localDisjoint Λ p) (nativeGroup_analytic _)
    letI : RiemannianBundle (fun q : Ambient (nativeGroup (normalizedGroup Λ p)) => TangentSpace P q) :=
      ThinPartAmbientMetric.bundle _ (normalized_localDisjoint Λ p) (nativeGroup_analytic _)
    (∀ u : ScalarH1 A ha,
      (∫ q, value A ha u q ∂ThinPartAmbientVolume.metricVolume Γ h) = 0 →
      lambda*‖value A ha u‖^2 ≤ ∫ q, @norm (TangentSpace P q) _ (gradient A ha u q)^2
        ∂ThinPartAmbientVolume.metricVolume Γ h) →
    ∀ v : ScalarH1 B (nativeGroup_analytic (normalizedGroup Λ p)),
      (∫ q, value B (nativeGroup_analytic _) v q
        ∂ThinPartAmbientVolume.metricVolume _ (normalized_localDisjoint Λ p)) = 0 →
      lambda*‖value B (nativeGroup_analytic _) v‖^2 ≤
        ∫ q, @norm (TangentSpace P q) _ (gradient B (nativeGroup_analytic _) v q)^2
          ∂ThinPartAmbientVolume.metricVolume _ (normalized_localDisjoint Λ p) := by
  letI := chartedSpace Γ h
  letI := analytic_manifold Γ h ha
  letI : RiemannianBundle (fun q : Ambient Γ => TangentSpace P q) := ThinPartAmbientMetric.bundle Γ h ha
  have transfer (Δ : Subgroup (ℍ ≃ᵢ ℍ)) (he : Δ = conjugated Γ (nativeSL2 p))
      (hd : LocalDisjoint Δ) (had : AnalyticAction Δ) (D : ThinPartAmbientL2.Cover Δ hd) :
      letI := chartedSpace Δ hd
      letI := analytic_manifold Δ hd had
      letI : RiemannianBundle (fun q : Ambient Δ => TangentSpace P q) := ThinPartAmbientMetric.bundle Δ hd had
      (∀ u : ScalarH1 A ha,
        (∫ q, value A ha u q ∂ThinPartAmbientVolume.metricVolume Γ h) = 0 →
        lambda*‖value A ha u‖^2 ≤ ∫ q, @norm (TangentSpace P q) _ (gradient A ha u q)^2
          ∂ThinPartAmbientVolume.metricVolume Γ h) →
      ∀ v : ScalarH1 D had,
        (∫ q, value D had v q ∂ThinPartAmbientVolume.metricVolume Δ hd) = 0 →
        lambda*‖value D had v‖^2 ≤ ∫ q, @norm (TangentSpace P q) _ (gradient D had v q)^2
          ∂ThinPartAmbientVolume.metricVolume Δ hd := by
    subst Δ
    exact (ThinPartConjugatedH1.variational_iff Γ p h ha A D lambda).mp
  exact transfer _ (nativeGroup_normalized Λ p) (normalized_localDisjoint Λ p) (nativeGroup_analytic _) B

/-- Actual compact-source thin exclusion from its C1 length infimum, installed area and full H1
variational input. Physical genus/spectrum identification is not a premise hidden in a wrapper. -/
theorem source_thin_endpoint [CompactSpace (Ambient Γ)] (A : ThinPartAmbientL2.Cover Γ h)
    (hsys : c1Systole Γ h ha ≤ ENNReal.ofReal (31/20))
    (harea : (ThinPartAmbientVolume.metricVolume Γ h).real univ = 4*Real.pi)
    (lambda : ℝ) (hlambda : 0 ≤ lambda) :
    letI := chartedSpace Γ h
    letI := analytic_manifold Γ h ha
    letI : RiemannianBundle (fun q : Ambient Γ => TangentSpace P q) := ThinPartAmbientMetric.bundle Γ h ha
    (∀ u : ScalarH1 A ha,
      (∫ q, value A ha u q ∂ThinPartAmbientVolume.metricVolume Γ h) = 0 →
      lambda*‖value A ha u‖^2 ≤ ∫ q, @norm (TangentSpace P q) _ (gradient A ha u q)^2
        ∂ThinPartAmbientVolume.metricVolume Γ h) → lambda < 3823719/1000000 := by
  letI := chartedSpace Γ h
  letI := analytic_manifold Γ h ha
  letI : RiemannianBundle (fun q : Ambient Γ => TangentSpace P q) := ThinPartAmbientMetric.bundle Γ h ha
  intro hv
  obtain ⟨ell,hell,g,hg,p,hp,hroot,hΓ,hc,hm,hsep,hvol⟩ := ThinPartAxisSeparation.source_minimizing_collars_with_minimum Λ
  letI : NeZero ell := ⟨ne_of_gt hell⟩
  let Δ := nativeGroup (normalizedGroup Λ p)
  let hd := normalized_localDisjoint Λ p
  let had := nativeGroup_analytic (normalizedGroup Λ p)
  let B := ThinPartAmbientL2.canonicalCover Δ hd
  letI := hvol
  letI := chartedSpace Δ hd
  letI := analytic_manifold Δ hd had
  letI : RiemannianBundle (fun q : Ambient Δ => TangentSpace P q) := ThinPartAmbientMetric.bundle Δ hd had
  have hs := c1Systole_eq_period Δ ell hΓ hd had hell hm
  rw [normalized_systole Λ p] at hs
  have hb : ENNReal.ofReal ell ≤ ENNReal.ofReal (31/20) := hs.symm.trans_le hsys
  have hmax : ell ≤ 31/20 := by
    have hh := ENNReal.toReal_mono (by simp) hb
    simpa only [ENNReal.toReal_ofReal hell.le,ENNReal.toReal_ofReal (by norm_num : (0:ℝ) ≤ 31/20)] using hh
  obtain ⟨W,hW,hproduct⟩ := ThinPartFermiVolume.exists_larger_width ell hell.le hmax
  have hsepW := hsep W (lt_trans (by norm_num [ThinPartCollar.width]) hW) hproduct
  have harea' : (@ThinPartAmbientCentering.area Δ hd) = 4*Real.pi := by
    change (ThinPartAmbientVolume.metricVolume Δ hd univ).toReal = 4*Real.pi
    rw [normalized_total_volume Λ p]
    exact harea
  have hvar := normalized_variational Λ p A B lambda hv
  exact (ThinPartAmbientCentering.thin_endpoint B had ell hell hmax hΓ W hsepW hW harea' lambda hlambda hvar).2

end Bolza.ThinPartCompactThin
