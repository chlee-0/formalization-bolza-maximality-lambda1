/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThinPartHyperbolicNormalForm

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Bolza.ThinPartConjugatedAction
open Topology Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups
open ThinPartEmbeddedCollar ThinPartAmbientCharts ThinPartUniformizingAction
open ThinPartHyperbolicNormalForm

/-- Change actual native coordinates by an isometry, with no change of action inputs. -/
def conjugated (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (e : ℍ ≃ᵢ ℍ) : Subgroup (ℍ ≃ᵢ ℍ) :=
  Γ.map (MulAut.conj e⁻¹).toMonoidHom

theorem conjugated_mem (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (e k : ℍ ≃ᵢ ℍ) (hk : k ∈ Γ) :
    e⁻¹*k*e ∈ conjugated Γ e := by
  exact ⟨k,hk,by simp [MulAut.conj_apply]⟩

/-- The normalized matrix group has exactly the conjugated native image, including both lifts. -/
theorem nativeGroup_normalized (Λ : Subgroup SL(2,ℝ)) (p : SL(2,ℝ)) :
    nativeGroup (normalizedGroup Λ p) = conjugated (nativeGroup Λ) (nativeSL2 p) := by
  ext f
  constructor
  · rintro ⟨k,⟨g,hg,hgk⟩,hkf⟩
    refine ⟨nativeSL2 g,⟨g,hg,rfl⟩,?_⟩
    rw [← hkf,← hgk]
    simp [MulAut.conj_apply,map_mul,map_inv]
  · rintro ⟨k,⟨g,hg,hgk⟩,hkf⟩
    refine ⟨p⁻¹*g*p,conjugate_mem Λ p g hg,?_⟩
    rw [← hkf,← hgk]
    simp [MulAut.conj_apply,map_mul,map_inv]

/-- Literal intertwining of every conjugated native group element. -/
theorem element_lift (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (e : ℍ ≃ᵢ ℍ)
    (g : conjugated Γ e) :
    ∃ k : Γ, ∀ z : ℍ, e ((g : ℍ ≃ᵢ ℍ) z) = (k : ℍ ≃ᵢ ℍ) (e z) := by
  obtain ⟨k,hk,hkg⟩ := g.property
  change e⁻¹*k*(e⁻¹)⁻¹ = (g : ℍ ≃ᵢ ℍ) at hkg
  have he : e⁻¹*k*e = (g : ℍ ≃ᵢ ℍ) := by
    simpa only [inv_inv] using hkg
  refine ⟨⟨k,hk⟩,fun z => ?_⟩
  rw [← he]
  change e (e.symm (k (e z))) = k (e z)
  exact e.apply_symm_apply _

/-- Conjugation transports the literal orbit relation in both directions. -/
theorem orbit_iff (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (e : ℍ ≃ᵢ ℍ) (z u : ℍ) :
    (ambientOrbit (conjugated Γ e)).r z u ↔ (ambientOrbit Γ).r (e z) (e u) := by
  constructor
  · rintro ⟨g,hg⟩
    obtain ⟨k,hk⟩ := element_lift Γ e g
    exact ⟨k,(hk z).symm.trans (congrArg e hg)⟩
  · rintro ⟨g,hg⟩
    refine ⟨⟨e⁻¹*(g : ℍ ≃ᵢ ℍ)*e,conjugated_mem Γ e g g.property⟩,?_⟩
    change e.symm ((g : ℍ ≃ᵢ ℍ) (e z)) = u
    rw [hg,e.symm_apply_apply]

/-- The actual quotient map induced by the native coordinate change. -/
def quotientForward (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (e : ℍ ≃ᵢ ℍ) :
    Ambient (conjugated Γ e) → Ambient Γ :=
  Quotient.map e (fun z u h => (orbit_iff Γ e z u).mp h)

def quotientBackward (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (e : ℍ ≃ᵢ ℍ) :
    Ambient Γ → Ambient (conjugated Γ e) :=
  Quotient.map e.symm (by
    intro z u h
    apply (orbit_iff Γ e (e.symm z) (e.symm u)).mpr
    simpa only [e.apply_symm_apply] using h)

theorem quotientForward_mk (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (e : ℍ ≃ᵢ ℍ) (z : ℍ) :
    quotientForward Γ e (ambientProjection (conjugated Γ e) z) =
      ambientProjection Γ (e z) := rfl

theorem quotientBackward_mk (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (e : ℍ ≃ᵢ ℍ) (z : ℍ) :
    quotientBackward Γ e (ambientProjection Γ z) =
      ambientProjection (conjugated Γ e) (e.symm z) := rfl

/-- The original quotient topology is unchanged by native axis normalization.
This topological statement does not assert metric-volume or scalar H1 transport. -/
def quotientHomeomorph (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (e : ℍ ≃ᵢ ℍ) :
    Ambient (conjugated Γ e) ≃ₜ Ambient Γ where
  toFun := quotientForward Γ e
  invFun := quotientBackward Γ e
  left_inv := by
    intro q
    induction q using Quotient.inductionOn with | h z =>
      change ambientProjection (conjugated Γ e) (e.symm (e z)) = _
      rw [e.symm_apply_apply]
      rfl
  right_inv := by
    intro q
    induction q using Quotient.inductionOn with | h z =>
      change ambientProjection Γ (e (e.symm z)) = _
      rw [e.apply_symm_apply]
      rfl
  continuous_toFun := by
    apply (isQuotientMap_quotient_mk' (s := ambientOrbit (conjugated Γ e))).continuous_iff.mpr
    exact (ambientProjection_continuous Γ).comp e.continuous
  continuous_invFun := by
    apply (isQuotientMap_quotient_mk' (s := ambientOrbit Γ)).continuous_iff.mpr
    exact (ambientProjection_continuous (conjugated Γ e)).comp e.symm.continuous

/-- Actual local disjointness is preserved, rather than assumed again after normalization. -/
theorem localDisjoint (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (e : ℍ ≃ᵢ ℍ)
    (h : LocalDisjoint Γ) : LocalDisjoint (conjugated Γ e) := by
  intro z
  obtain ⟨U,hU,hd⟩ := h (e z)
  refine ⟨e ⁻¹' U,e.continuous.continuousAt.preimage_mem_nhds hU,?_⟩
  intro g hi
  obtain ⟨k,hk⟩ := element_lift Γ e g
  obtain ⟨x,⟨u,hu,hgu⟩,hx⟩ := hi
  have hku : (k : ℍ ≃ᵢ ℍ) (e u) = e x := (hk u).symm.trans (congrArg e hgu)
  have hk1 : k = 1 := hd k ⟨e x,⟨e u,hu,hku⟩,hx⟩
  apply Subtype.ext
  apply IsometryEquiv.ext
  intro v
  apply e.injective
  calc
    e ((g : ℍ ≃ᵢ ℍ) v) = (k : ℍ ≃ᵢ ℍ) (e v) := hk v
    _ = e v := by rw [hk1]; rfl

/-- The compact fundamental orbit-cover set is transported by the actual inverse isometry. -/
theorem compact_orbits (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (e : ℍ ≃ᵢ ℍ)
    (K : Set ℍ) (hK : IsCompact K)
    (hc : ∀ z : ℍ, ∃ g : Γ, ∃ u ∈ K, (g : ℍ ≃ᵢ ℍ) u = z) :
    IsCompact (e.symm '' K) ∧
      ∀ z : ℍ, ∃ g : conjugated Γ e, ∃ u ∈ e.symm '' K, (g : ℍ ≃ᵢ ℍ) u = z := by
  refine ⟨hK.image e.symm.continuous,?_⟩
  intro z
  obtain ⟨g,u,hu,hgu⟩ := hc (e z)
  refine ⟨⟨e⁻¹*(g : ℍ ≃ᵢ ℍ)*e,conjugated_mem Γ e g g.property⟩,
    e.symm u,⟨u,hu,rfl⟩,?_⟩
  change e.symm ((g : ℍ ≃ᵢ ℍ) (e (e.symm u))) = z
  rw [e.apply_symm_apply,hgu,e.symm_apply_apply]

/-- Normalization preserves the actual action input from a discrete torsion-free source group. -/
theorem normalized_localDisjoint (Λ : Subgroup SL(2,ℝ)) (p : SL(2,ℝ))
    [DiscreteTopology Λ] [IsMulTorsionFree Λ] :
    LocalDisjoint (nativeGroup (normalizedGroup Λ p)) := by
  rw [nativeGroup_normalized]
  exact localDisjoint _ _ (nativeGroup_localDisjoint Λ)

/-- Explicit source compact orbit data survive matrix axis normalization. -/
theorem normalized_compact_orbits (Λ : Subgroup SL(2,ℝ)) (p : SL(2,ℝ))
    (K : Set ℍ) (hK : IsCompact K)
    (hc : ∀ z : ℍ, ∃ g : nativeGroup Λ, ∃ u ∈ K, (g : ℍ ≃ᵢ ℍ) u = z) :
    IsCompact ((nativeSL2 p).symm '' K) ∧
      ∀ z : ℍ, ∃ g : nativeGroup (normalizedGroup Λ p),
        ∃ u ∈ (nativeSL2 p).symm '' K, (g : ℍ ≃ᵢ ℍ) u = z := by
  rw [nativeGroup_normalized]
  exact compact_orbits _ _ K hK hc

/-- The matrix normalization acts by an actual homeomorphism on the orbit quotients. -/
def normalizedHomeomorph (Λ : Subgroup SL(2,ℝ)) (p : SL(2,ℝ)) :
    Ambient (nativeGroup (normalizedGroup Λ p)) ≃ₜ Ambient (nativeGroup Λ) := by
  rw [nativeGroup_normalized]
  exact quotientHomeomorph _ _

/-- Actual finite Gram volume in normalized coordinates follows from transported source data. -/
theorem normalized_finite_volume (Λ : Subgroup SL(2,ℝ)) (p : SL(2,ℝ))
    [DiscreteTopology Λ] [IsMulTorsionFree Λ]
    (K : Set ℍ) (hK : IsCompact K)
    (hc : ∀ z : ℍ, ∃ g : nativeGroup Λ, ∃ u ∈ K, (g : ℍ ≃ᵢ ℍ) u = z) :
    IsFiniteMeasure (ThinPartAmbientVolume.metricVolume
      (nativeGroup (normalizedGroup Λ p)) (normalized_localDisjoint Λ p)) := by
  obtain ⟨hK',hc'⟩ := normalized_compact_orbits Λ p K hK hc
  exact finite_volume_of_compact_orbits _ (normalized_localDisjoint Λ p)
    (nativeGroup_analytic _) _ hK' hc'

/-- A source hyperbolic element supplies the normalized analytic action and actual integer periods.
Primitivity, compact orbit data and the simple-geodesic collar theorem are not inferred. -/
theorem normalized_period_action (Λ : Subgroup SL(2,ℝ))
    [DiscreteTopology Λ] [IsMulTorsionFree Λ]
    (g : SL(2,ℝ)) (hg : g ∈ Λ) (ht : 2 < |trace g|) :
    ∃ ell, ∃ hell : 0 < ell, letI : NeZero ell := ⟨ne_of_gt hell⟩;
      ∃ p : SL(2,ℝ), LocalDisjoint (nativeGroup (normalizedGroup Λ p)) ∧
      AnalyticAction (nativeGroup (normalizedGroup Λ p)) ∧
      periodGroup ell ≤ nativeGroup (normalizedGroup Λ p) := by
  obtain ⟨ell,hell,p,hp⟩ := subgroup_period Λ g hg ht
  refine ⟨ell,hell,?_⟩
  letI : NeZero ell := ⟨ne_of_gt hell⟩
  exact ⟨p,normalized_localDisjoint Λ p,nativeGroup_analytic _,
    periodGroup_le_signed_nativeGroup ell _ hp⟩

/-- The construction is nonvacuous on the actual cyclic native group. -/
theorem cyclic_transport (ell : ℝ) [NeZero ell] (p : SL(2,ℝ)) :
    LocalDisjoint (conjugated (periodGroup ell) (nativeSL2 p)) :=
  localDisjoint _ _ (ThinPartAmbientCharts.cyclic_localDisjoint ell)

/-- A nondiagonal actual coordinate change instantiates positive-period cyclic transport. -/
theorem genuine_cyclic :
    LocalDisjoint (conjugated (periodGroup 1) (nativeSL2 genuineMatrix)) :=
  cyclic_transport 1 genuineMatrix

end Bolza.ThinPartConjugatedAction
