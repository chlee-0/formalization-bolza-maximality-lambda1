/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.BolzaSystoleRigidity
public import Bolza.T3NativeWPCover
public import Bolza.ThinPartCayleySchwarz

/-! # Uniqueness of the witness cover up to an isometry

* Part A (any two covers `pr pr' : ℍ → M`). `coverLift` lifts a continuous map through a
  covering (`IsCoveringMap.existsUnique_continuousMap_lifts`; `ℍ` is simply connected).
  `coverHomeomorph` is the lift of `pr'` through `pr`, with the lift of `pr` through `pr'`
  as its inverse. `cover_holomorphic` and `coverDiffeomorph` make it biholomorphic when both
  covers are complex local diffeomorphisms, and `coverIsometry` is the resulting element of
  `ℍ ≃ᵢ ℍ` (`ThinPartCayleySchwarz.nativeIsometry`). The proofs are copies of
  `ThinPartAutomorphismLift.mapLift` and `lift_holomorphic` with `F ∘ pr` replaced by `pr'`;
  that accepted module is not edited.
* Part B (witnesses). `deck_mem`: an isometry `k` with `G.projection ∘ k = G.projection`
  lies in `G.group`. `cover_uniqueness G G'` is (R1): some `φ : ℍ ≃ᵢ ℍ` satisfies
  `G.projection ∘ φ = G'.projection` and `φ * g * φ⁻¹ ∈ G.group` for every `g ∈ G'.group`.
  The complex charts on `Space` are the global `CurveAtlas` instances, the same for every
  witness, and `T3NativeWPCover` supplies the covering and the complex local diffeomorphism.
* Part C. `R2` (a `def`, never an axiom) says that some witness has its deck group inside
  `nativeGroup lambdaB`. `R_B_of_R2 : R2 → R_B` gives the accepted inclusion form of `R_B`,
  `U_B_of_R2 : R2 → U_B` gives the witness, and `S_B_of_R2 : R2 → S_B` goes through
  `S_B_of_R_B`.

(R2), the explicit uniformization of the Bolza curve `y² = x⁵ - x` by `Λ_B`, stays a named
input. A proof of `R2` also supplies a `Geometry` witness (`U_B_of_R2`), so `S_B_of_R2` is
then not vacuous. `S_B` stays the consumer premise everywhere; no consumer changes here.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Bolza.BolzaCoverUniqueness
open Topology Filter
open scoped UpperHalfPlane ContDiff Manifold
open ThinPartUniformizingAction (nativeGroup)
local notation "CC" => 𝓘(ℂ,ℂ)

section Generic
variable {M : Type*} [TopologicalSpace M] (pr pr' : ℍ → M)

/-- The lift of a continuous map through a covering, with a prescribed base point. -/
def coverLift (cov : IsCoveringMap pr) (f : C(ℍ, M)) (a b : ℍ) (hab : pr b = f a) : C(ℍ, ℍ) :=
  (cov.existsUnique_continuousMap_lifts f a b hab).choose

theorem coverLift_base (cov : IsCoveringMap pr) (f : C(ℍ, M)) (a b : ℍ) (hab : pr b = f a) :
    coverLift pr cov f a b hab a = b :=
  (cov.existsUnique_continuousMap_lifts f a b hab).choose_spec.1.1

theorem coverLift_projection (cov : IsCoveringMap pr) (f : C(ℍ, M)) (a b : ℍ)
    (hab : pr b = f a) : pr ∘ coverLift pr cov f a b hab = f :=
  (cov.existsUnique_continuousMap_lifts f a b hab).choose_spec.1.2

theorem coverLift_project (cov : IsCoveringMap pr) (f : C(ℍ, M)) (a b : ℍ)
    (hab : pr b = f a) (z : ℍ) : pr (coverLift pr cov f a b hab z) = f z :=
  congrFun (coverLift_projection pr cov f a b hab) z

theorem coverLift_unique (cov : IsCoveringMap pr) (f : C(ℍ, M)) (a b : ℍ) (hab : pr b = f a)
    (L : C(ℍ, ℍ)) (hL : pr ∘ L = f) (hb : L a = b) : L = coverLift pr cov f a b hab := by
  apply DFunLike.coe_injective
  exact cov.eq_of_comp_eq L.continuous (coverLift pr cov f a b hab).continuous
    (hL.trans (coverLift_projection pr cov f a b hab).symm) a
    (hb.trans (coverLift_base pr cov f a b hab).symm)

/-- A point of `ℍ` over `pr' I` for the cover `pr`. -/
def coverBase (surj : Function.Surjective pr) : ℍ := (surj (pr' UpperHalfPlane.I)).choose

theorem coverBase_spec (surj : Function.Surjective pr) :
    pr (coverBase pr pr' surj) = pr' UpperHalfPlane.I :=
  (surj (pr' UpperHalfPlane.I)).choose_spec

/-- The lift of `pr'` through `pr`, with `I ↦ coverBase`. -/
def coverForward (cov : IsCoveringMap pr) (cov' : IsCoveringMap pr')
    (surj : Function.Surjective pr) : C(ℍ, ℍ) :=
  coverLift pr cov ⟨pr', cov'.continuous⟩ UpperHalfPlane.I (coverBase pr pr' surj)
    (coverBase_spec pr pr' surj)

/-- The lift of `pr` through `pr'`, with `coverBase ↦ I`. -/
def coverBackward (cov : IsCoveringMap pr) (cov' : IsCoveringMap pr')
    (surj : Function.Surjective pr) : C(ℍ, ℍ) :=
  coverLift pr' cov' ⟨pr, cov.continuous⟩ (coverBase pr pr' surj) UpperHalfPlane.I
    (coverBase_spec pr pr' surj).symm

theorem coverForward_project (cov : IsCoveringMap pr) (cov' : IsCoveringMap pr')
    (surj : Function.Surjective pr) (z : ℍ) :
    pr (coverForward pr pr' cov cov' surj z) = pr' z :=
  congrFun (coverLift_projection pr cov ⟨pr', cov'.continuous⟩ UpperHalfPlane.I
    (coverBase pr pr' surj) (coverBase_spec pr pr' surj)) z

theorem coverBackward_project (cov : IsCoveringMap pr) (cov' : IsCoveringMap pr')
    (surj : Function.Surjective pr) (z : ℍ) :
    pr' (coverBackward pr pr' cov cov' surj z) = pr z :=
  congrFun (coverLift_projection pr' cov' ⟨pr, cov.continuous⟩ (coverBase pr pr' surj)
    UpperHalfPlane.I (coverBase_spec pr pr' surj).symm) z

theorem coverForward_base (cov : IsCoveringMap pr) (cov' : IsCoveringMap pr')
    (surj : Function.Surjective pr) :
    coverForward pr pr' cov cov' surj UpperHalfPlane.I = coverBase pr pr' surj :=
  coverLift_base pr cov ⟨pr', cov'.continuous⟩ UpperHalfPlane.I (coverBase pr pr' surj)
    (coverBase_spec pr pr' surj)

theorem coverBackward_base (cov : IsCoveringMap pr) (cov' : IsCoveringMap pr')
    (surj : Function.Surjective pr) :
    coverBackward pr pr' cov cov' surj (coverBase pr pr' surj) = UpperHalfPlane.I :=
  coverLift_base pr' cov' ⟨pr, cov.continuous⟩ (coverBase pr pr' surj) UpperHalfPlane.I
    (coverBase_spec pr pr' surj).symm

/-- The backward lift is a left inverse of the forward lift on all of `ℍ`. -/
theorem coverBackward_forward (cov : IsCoveringMap pr) (cov' : IsCoveringMap pr')
    (surj : Function.Surjective pr) (z : ℍ) :
    coverBackward pr pr' cov cov' surj (coverForward pr pr' cov cov' surj z) = z := by
  have he := cov'.eq_of_comp_eq
    ((coverBackward pr pr' cov cov' surj).continuous.comp
      (coverForward pr pr' cov cov' surj).continuous) continuous_id (g₁ := fun w =>
        coverBackward pr pr' cov cov' surj (coverForward pr pr' cov cov' surj w))
      (g₂ := id) (by
        funext w
        change pr' (coverBackward pr pr' cov cov' surj (coverForward pr pr' cov cov' surj w)) =
          pr' w
        exact (coverBackward_project pr pr' cov cov' surj _).trans
          (coverForward_project pr pr' cov cov' surj w)) UpperHalfPlane.I (by
        change coverBackward pr pr' cov cov' surj
          (coverForward pr pr' cov cov' surj UpperHalfPlane.I) = UpperHalfPlane.I
        rw [coverForward_base, coverBackward_base])
  exact congrFun he z

/-- The forward lift is a left inverse of the backward lift on all of `ℍ`. -/
theorem coverForward_backward (cov : IsCoveringMap pr) (cov' : IsCoveringMap pr')
    (surj : Function.Surjective pr) (z : ℍ) :
    coverForward pr pr' cov cov' surj (coverBackward pr pr' cov cov' surj z) = z := by
  have he := cov.eq_of_comp_eq
    ((coverForward pr pr' cov cov' surj).continuous.comp
      (coverBackward pr pr' cov cov' surj).continuous) continuous_id (g₁ := fun w =>
        coverForward pr pr' cov cov' surj (coverBackward pr pr' cov cov' surj w))
      (g₂ := id) (by
        funext w
        change pr (coverForward pr pr' cov cov' surj (coverBackward pr pr' cov cov' surj w)) =
          pr w
        exact (coverForward_project pr pr' cov cov' surj _).trans
          (coverBackward_project pr pr' cov cov' surj w)) (coverBase pr pr' surj) (by
        change coverForward pr pr' cov cov' surj
          (coverBackward pr pr' cov cov' surj (coverBase pr pr' surj)) = coverBase pr pr' surj
        rw [coverBackward_base, coverForward_base])
  exact congrFun he z

/-- The homeomorphism of `ℍ` that carries the cover `pr` to the cover `pr'`. -/
def coverHomeomorph (cov : IsCoveringMap pr) (cov' : IsCoveringMap pr')
    (surj : Function.Surjective pr) : ℍ ≃ₜ ℍ where
  toFun := coverForward pr pr' cov cov' surj
  invFun := coverBackward pr pr' cov cov' surj
  left_inv := coverBackward_forward pr pr' cov cov' surj
  right_inv := coverForward_backward pr pr' cov cov' surj
  continuous_toFun := (coverForward pr pr' cov cov' surj).continuous
  continuous_invFun := (coverBackward pr pr' cov cov' surj).continuous

theorem coverHomeomorph_project (cov : IsCoveringMap pr) (cov' : IsCoveringMap pr')
    (surj : Function.Surjective pr) (z : ℍ) :
    pr (coverHomeomorph pr pr' cov cov' surj z) = pr' z :=
  coverForward_project pr pr' cov cov' surj z

theorem coverHomeomorph_symm_project (cov : IsCoveringMap pr) (cov' : IsCoveringMap pr')
    (surj : Function.Surjective pr) (z : ℍ) :
    pr' ((coverHomeomorph pr pr' cov cov' surj).symm z) = pr z :=
  coverBackward_project pr pr' cov cov' surj z

section Holomorphic
variable [ChartedSpace ℂ M] [IsManifold CC ω M]

omit [IsManifold CC ω M] in
/-- A continuous lift `L` of a holomorphic map `f` through a complex local diffeomorphism
`pr` is holomorphic. This is `ThinPartAutomorphismLift.lift_holomorphic` with `F ∘ pr`
replaced by `f`. -/
theorem cover_holomorphic (sm : IsLocalDiffeomorph CC CC ω pr) (f : ℍ → M)
    (hf : ContMDiff CC CC ω f) (L : ℍ ≃ₜ ℍ) (hL : ∀ z, pr (L z) = f z) :
    ContMDiff CC CC ω L := by
  intro z
  have hu := (sm (L z)).localInverse.open_target.mem_nhds (sm (L z)).localInverse_mem_target
  have he : (L : ℍ → ℍ) =ᶠ[𝓝 z] (sm (L z)).localInverse ∘ f := by
    filter_upwards [L.continuous.continuousAt.tendsto.eventually hu] with w hw
    have hi := (sm (L z)).localInverse_left_inv hw
    rw [hL] at hi
    exact hi.symm
  have hi := (sm (L z)).contMDiffAt_localInverse
  rw [hL] at hi
  exact (hi.comp z (hf z)).congr_of_eventuallyEq he

/-- The cover homeomorphism is biholomorphic when both covers are complex local
diffeomorphisms. -/
def coverDiffeomorph (cov : IsCoveringMap pr) (cov' : IsCoveringMap pr')
    (surj : Function.Surjective pr) (sm : IsLocalDiffeomorph CC CC ω pr)
    (sm' : IsLocalDiffeomorph CC CC ω pr') : Diffeomorph CC CC ℍ ℍ ω where
  toEquiv := (coverHomeomorph pr pr' cov cov' surj).toEquiv
  contMDiff_toFun := cover_holomorphic pr sm pr' sm'.contMDiff
    (coverHomeomorph pr pr' cov cov' surj) (coverHomeomorph_project pr pr' cov cov' surj)
  contMDiff_invFun := cover_holomorphic pr' sm' pr sm.contMDiff
    (coverHomeomorph pr pr' cov cov' surj).symm
    (coverHomeomorph_symm_project pr pr' cov cov' surj)

/-- The hyperbolic isometry that carries the cover `pr` to the cover `pr'`. -/
def coverIsometry (cov : IsCoveringMap pr) (cov' : IsCoveringMap pr')
    (surj : Function.Surjective pr) (sm : IsLocalDiffeomorph CC CC ω pr)
    (sm' : IsLocalDiffeomorph CC CC ω pr') : ℍ ≃ᵢ ℍ :=
  ThinPartCayleySchwarz.nativeIsometry (coverDiffeomorph pr pr' cov cov' surj sm sm')

omit [IsManifold CC ω M] in
theorem coverIsometry_project (cov : IsCoveringMap pr) (cov' : IsCoveringMap pr')
    (surj : Function.Surjective pr) (sm : IsLocalDiffeomorph CC CC ω pr)
    (sm' : IsLocalDiffeomorph CC CC ω pr') (z : ℍ) :
    pr (coverIsometry pr pr' cov cov' surj sm sm' z) = pr' z := by
  rw [coverIsometry, ThinPartCayleySchwarz.nativeIsometry_apply]
  exact coverHomeomorph_project pr pr' cov cov' surj z

end Holomorphic
end Generic

section Witness
open WPNativeBolzaEvaluation
attribute [local instance] T3AxialBaseline.sourcePseudoMetric

/-- Every element of the deck group of a witness fixes its projection. -/
theorem deck_project (G : Geometry) (γ : G.group) (z : ℍ) :
    G.projection ((γ : ℍ ≃ᵢ ℍ) z) = G.projection z := by
  rw [← G.projection_eq, ← G.projection_eq, ThinPartAmbientCharts.projection_invariant]

/-- An isometry that fixes the projection of a witness lies in its deck group. -/
theorem deck_mem (G : Geometry) (k : ℍ ≃ᵢ ℍ)
    (hk : ∀ z, G.projection (k z) = G.projection z) : k ∈ G.group := by
  have hq : ThinPartEmbeddedCollar.ambientProjection G.group UpperHalfPlane.I =
      ThinPartEmbeddedCollar.ambientProjection G.group (k UpperHalfPlane.I) := by
    apply G.quotient.injective
    rw [G.projection_eq, G.projection_eq]
    exact (hk UpperHalfPlane.I).symm
  obtain ⟨γ, hγ⟩ := (ThinPartEmbeddedCollar.ambientProjection_eq_iff G.group _ _).mp hq
  have he := (T3NativeWPCover.covering G).eq_of_comp_eq k.continuous
    (γ : ℍ ≃ᵢ ℍ).continuous (funext fun z =>
      show G.projection (k z) = G.projection ((γ : ℍ ≃ᵢ ℍ) z) from
        (hk z).trans (deck_project G γ z).symm)
    UpperHalfPlane.I hγ.symm
  have hkγ : k = (γ : ℍ ≃ᵢ ℍ) := IsometryEquiv.ext (congrFun he)
  rw [hkγ]
  exact γ.2

/-- The isometry that carries the cover of `G` to the cover of `G'`. -/
def witnessIsometry (G G' : Geometry) : ℍ ≃ᵢ ℍ :=
  coverIsometry G.projection G'.projection (T3NativeWPCover.covering G)
    (T3NativeWPCover.covering G') (T3NativeWPCover.surjective G)
    (T3NativeWPCover.complex_localDiffeo G) (T3NativeWPCover.complex_localDiffeo G')

theorem witnessIsometry_project (G G' : Geometry) (z : ℍ) :
    G.projection (witnessIsometry G G' z) = G'.projection z :=
  coverIsometry_project G.projection G'.projection (T3NativeWPCover.covering G)
    (T3NativeWPCover.covering G') (T3NativeWPCover.surjective G)
    (T3NativeWPCover.complex_localDiffeo G) (T3NativeWPCover.complex_localDiffeo G') z

/-- Conjugation by the witness isometry carries `G'.group` into `G.group`. -/
theorem conj_mem (G G' : Geometry) (g : ℍ ≃ᵢ ℍ) (hg : g ∈ G'.group) :
    witnessIsometry G G' * g * (witnessIsometry G G')⁻¹ ∈ G.group := by
  apply deck_mem G
  intro z
  have hg' : ∀ w, G'.projection (g w) = G'.projection w := deck_project G' ⟨g, hg⟩
  rw [IsometryEquiv.mul_apply, IsometryEquiv.mul_apply, witnessIsometry_project, hg',
    ← witnessIsometry_project G G', IsometryEquiv.apply_inv_self]

/-- (R1): any two witness covers differ by an isometry of `ℍ`, which conjugates the deck
group of the second witness into the deck group of the first. -/
theorem cover_uniqueness (G G' : Geometry) : ∃ φ : ℍ ≃ᵢ ℍ,
    (∀ z, G.projection (φ z) = G'.projection z) ∧ ∀ g ∈ G'.group, φ * g * φ⁻¹ ∈ G.group :=
  ⟨witnessIsometry G G', witnessIsometry_project G G', conj_mem G G'⟩

/-- (R2) as a named `Prop`, not an axiom: some witness has its deck group inside
`nativeGroup lambdaB`. -/
def R2 : Prop := ∃ G₀ : Geometry, G₀.group ≤ nativeGroup BolzaQuaternionOrder.lambdaB

/-- (R1) and (R2) give the accepted inclusion form of `R_B`. -/
theorem R_B_of_R2 (h : R2) : BolzaSystoleRigidity.R_B := by
  obtain ⟨G₀, hG₀⟩ := h
  intro G
  obtain ⟨φ, -, hφ⟩ := cover_uniqueness G₀ G
  refine ⟨φ⁻¹, fun g hg => hG₀ ?_⟩
  -- With `h := φ⁻¹`, `h⁻¹ * g * h` acts as `z ↦ φ (g (φ⁻¹ z))` under the convention
  -- `(e₁ * e₂) z = e₁ (e₂ z)` (`IsometryEquiv.mul_apply`): the conjugate of `cover_uniqueness`.
  have hc : φ⁻¹⁻¹ * g * φ⁻¹ = φ * g * φ⁻¹ :=
    IsometryEquiv.ext fun z => by simp only [IsometryEquiv.mul_apply, inv_inv]
  rw [hc]
  exact hφ g hg

/-- (R2) gives a witness: `U_B` holds. -/
theorem U_B_of_R2 (h : R2) : WPNativeBolzaEvaluation.U_B :=
  h.elim fun G₀ _ => ⟨G₀⟩

/-- The systole bound `S_B` from (R2). -/
theorem S_B_of_R2 (h : R2) : WPNativeBolzaEvaluation.S_B :=
  BolzaSystoleRigidity.S_B_of_R_B (R_B_of_R2 h)

end Witness
end Bolza.BolzaCoverUniqueness

#print axioms Bolza.BolzaCoverUniqueness.coverLift_unique
#print axioms Bolza.BolzaCoverUniqueness.coverHomeomorph_project
#print axioms Bolza.BolzaCoverUniqueness.coverHomeomorph_symm_project
#print axioms Bolza.BolzaCoverUniqueness.cover_holomorphic
#print axioms Bolza.BolzaCoverUniqueness.coverDiffeomorph
#print axioms Bolza.BolzaCoverUniqueness.coverIsometry
#print axioms Bolza.BolzaCoverUniqueness.coverIsometry_project
#print axioms Bolza.BolzaCoverUniqueness.deck_project
#print axioms Bolza.BolzaCoverUniqueness.deck_mem
#print axioms Bolza.BolzaCoverUniqueness.witnessIsometry_project
#print axioms Bolza.BolzaCoverUniqueness.conj_mem
#print axioms Bolza.BolzaCoverUniqueness.cover_uniqueness
#print axioms Bolza.BolzaCoverUniqueness.R2
#print axioms Bolza.BolzaCoverUniqueness.R_B_of_R2
#print axioms Bolza.BolzaCoverUniqueness.U_B_of_R2
#print axioms Bolza.BolzaCoverUniqueness.S_B_of_R2
