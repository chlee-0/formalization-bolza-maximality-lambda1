/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThinPartSourceLiftSymmetry

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Bolza.ThinPartAutomorphismLift
open Topology Set Filter
open scoped UpperHalfPlane ContDiff Manifold

variable {M : Type*} [TopologicalSpace M] (pr : ℍ → M) (cov : IsCoveringMap pr)

/-- Lift the literal composite of a source homeomorphism and its H-cover, with
an actual prescribed pair of upstairs points. -/
def mapLift (F : M ≃ₜ M) (a b : ℍ) (hab : F (pr a)=pr b) : C(ℍ,ℍ) :=
  (cov.existsUnique_continuousMap_lifts ⟨F ∘ pr,F.continuous.comp cov.continuous⟩ a b hab.symm).choose

theorem mapLift_base (F : M ≃ₜ M) (a b : ℍ) (hab : F (pr a)=pr b) :
    mapLift pr cov F a b hab a=b :=
  (cov.existsUnique_continuousMap_lifts ⟨F ∘ pr,F.continuous.comp cov.continuous⟩ a b hab.symm).choose_spec.1.1

theorem mapLift_projection (F : M ≃ₜ M) (a b : ℍ) (hab : F (pr a)=pr b) :
    pr ∘ mapLift pr cov F a b hab=F ∘ pr :=
  (cov.existsUnique_continuousMap_lifts ⟨F ∘ pr,F.continuous.comp cov.continuous⟩ a b hab.symm).choose_spec.1.2

/-- Pointwise form of the actual lifted projection identity. -/
theorem mapLift_project (F : M ≃ₜ M) (a b : ℍ) (hab : F (pr a)=pr b) (z : ℍ) :
    pr (mapLift pr cov F a b hab z)=F (pr z) :=
  congrFun (mapLift_projection pr cov F a b hab) z

include cov in
theorem mapLift_unique (F : M ≃ₜ M) (a b : ℍ) (hab : F (pr a)=pr b)
    (L : C(ℍ,ℍ)) (hL : pr ∘ L=F ∘ pr) (hb : L a=b) : L=mapLift pr cov F a b hab := by
  apply DFunLike.coe_injective
  exact cov.eq_of_comp_eq L.continuous (mapLift pr cov F a b hab).continuous
    (hL.trans (mapLift_projection pr cov F a b hab).symm) a
    (hb.trans (mapLift_base pr cov F a b hab).symm)

/-- Composition holds with the actual transported prescribed base point. It is
not a coherent choice of a lift for every element of a source group. -/
theorem mapLift_trans (F G : M ≃ₜ M) (a b c : ℍ)
    (hab : F (pr a)=pr b) (hbc : G (pr b)=pr c) :
    (mapLift pr cov G b c hbc).comp (mapLift pr cov F a b hab)=
      mapLift pr cov (F.trans G) a c ((congrArg G hab).trans hbc) := by
  apply mapLift_unique
  · funext z
    change pr (mapLift pr cov G b c hbc (mapLift pr cov F a b hab z))=G (F (pr z))
    rw [mapLift_project pr cov G b c hbc,mapLift_project pr cov F a b hab]
  · change mapLift pr cov G b c hbc (mapLift pr cov F a b hab a)=c
    rw [mapLift_base,mapLift_base]

theorem inverse_base (F : M ≃ₜ M) (a b : ℍ) (hab : F (pr a)=pr b) :
    F.symm (pr b)=pr a := by rw [← hab,F.symm_apply_apply]

/-- The reversed prescribed lift is a genuine left inverse on all of H. -/
theorem mapLift_inverse_left (F : M ≃ₜ M) (a b : ℍ) (hab : F (pr a)=pr b) (z : ℍ) :
    mapLift pr cov F.symm b a (inverse_base pr F a b hab) (mapLift pr cov F a b hab z)=z := by
  have he := cov.eq_of_comp_eq
    ((mapLift pr cov F.symm b a (inverse_base pr F a b hab)).continuous.comp
      (mapLift pr cov F a b hab).continuous) continuous_id (g₁ := fun w =>
        mapLift pr cov F.symm b a (inverse_base pr F a b hab) (mapLift pr cov F a b hab w))
      (g₂ := id) (by
        funext w
        change pr (mapLift pr cov F.symm b a _ (mapLift pr cov F a b hab w))=pr w
        rw [mapLift_project pr cov F.symm b a (inverse_base pr F a b hab),
          mapLift_project pr cov F a b hab,F.symm_apply_apply]) a (by
        change mapLift pr cov F.symm b a _ (mapLift pr cov F a b hab a)=a
        rw [mapLift_base,mapLift_base])
  exact congrFun he z

/-- The same actual construction gives the inverse in both directions. -/
def homeomorph (F : M ≃ₜ M) (a b : ℍ) (hab : F (pr a)=pr b) : ℍ ≃ₜ ℍ where
  toFun := mapLift pr cov F a b hab
  invFun := mapLift pr cov F.symm b a (inverse_base pr F a b hab)
  left_inv := mapLift_inverse_left pr cov F a b hab
  right_inv := by
    intro z
    exact mapLift_inverse_left pr cov F.symm b a (inverse_base pr F a b hab) z
  continuous_toFun := (mapLift pr cov F a b hab).continuous
  continuous_invFun := (mapLift pr cov F.symm b a _).continuous

theorem homeomorph_base (F : M ≃ₜ M) (a b : ℍ) (hab : F (pr a)=pr b) :
    homeomorph pr cov F a b hab a=b := mapLift_base pr cov F a b hab

theorem homeomorph_projection (F : M ≃ₜ M) (a b : ℍ) (hab : F (pr a)=pr b) (z : ℍ) :
    pr (homeomorph pr cov F a b hab z)=F (pr z) :=
  congrFun (mapLift_projection pr cov F a b hab) z

include cov in
/-- Once the source H-cover is supplied, topological lift existence has no
extra automorphism-lifting hypothesis. -/
theorem exists_homeomorph (surj : Function.Surjective pr) (F : M ≃ₜ M) (a : ℍ) :
    ∃ L : ℍ ≃ₜ ℍ,∀ z,pr (L z)=F (pr z) := by
  obtain ⟨b,hb⟩ := surj (F (pr a))
  exact ⟨homeomorph pr cov F a b hb.symm,homeomorph_projection pr cov F a b hb.symm⟩

/-- The inverse of any actual commuting homeomorphic lift obeys the inverse square. -/
theorem inverse_projection (F : M ≃ₜ M) (L : ℍ ≃ₜ ℍ) (hL : ∀ z,pr (L z)=F (pr z)) (z : ℍ) :
    pr (L.symm z)=F.symm (pr z) := by
  have hh := hL (L.symm z)
  rw [L.apply_symm_apply] at hh
  simpa only [F.symm_apply_apply] using (congrArg F.symm hh).symm

/-- Every actual lift conjugates the entire deck subgroup into itself. -/
theorem conjugate_deck (F : M ≃ₜ M) (L : ℍ ≃ₜ ℍ) (hL : ∀ z,pr (L z)=F (pr z))
    (k : deck pr) : pr ∘ ((L.symm.trans (k : ℍ ≃ₜ ℍ)).trans L)=pr := by
  funext z
  change pr (L (k • (L.symm z)))=pr z
  rw [hL,deck.proj_smul k (L.symm z)]
  have hh := hL (L.symm z)
  rw [L.apply_symm_apply] at hh
  exact hh.symm

/-- Actual conjugation is an automorphism of the entire deck subgroup, including
surjectivity from the inverse square. -/
def deckConjugacy (F : M ≃ₜ M) (L : ℍ ≃ₜ ℍ) (hL : ∀ z,pr (L z)=F (pr z)) :
    deck pr ≃* deck pr where
  toFun k := ⟨(L.symm.trans (k : ℍ ≃ₜ ℍ)).trans L,conjugate_deck pr F L hL k⟩
  invFun k := ⟨(L.trans (k : ℍ ≃ₜ ℍ)).trans L.symm,
    conjugate_deck pr F.symm L.symm (inverse_projection pr F L hL) k⟩
  left_inv k := by
    apply Subtype.ext
    apply Homeomorph.ext
    intro z
    change L.symm (L (k • (L.symm (L z))))=k • z
    rw [L.symm_apply_apply,L.symm_apply_apply]
  right_inv k := by
    apply Subtype.ext
    apply Homeomorph.ext
    intro z
    change L (L.symm (k • (L (L.symm z))))=k • z
    rw [L.apply_symm_apply,L.apply_symm_apply]
  map_mul' k m := by
    apply Subtype.ext
    apply Homeomorph.ext
    intro z
    change L (k • (m • (L.symm z)))=L (k • (L.symm (L (m • (L.symm z)))))
    rw [L.symm_apply_apply]

theorem deckConjugacy_apply (F : M ≃ₜ M) (L : ℍ ≃ₜ ℍ) (hL : ∀ z,pr (L z)=F (pr z))
    (k : deck pr) (z : ℍ) : deckConjugacy pr F L hL k • z=L (k • (L.symm z)) := rfl

/-- Two actual lifts differ by a literal deck homeomorphism. This retains the
ambiguity instead of assuming a globally coherent lift choice. -/
def differenceDeck (F : M ≃ₜ M) (L K : ℍ ≃ₜ ℍ)
    (hL : ∀ z,pr (L z)=F (pr z)) (hK : ∀ z,pr (K z)=F (pr z)) : deck pr :=
  ⟨K.symm.trans L,by
    funext z
    change pr (L (K.symm z))=pr z
    rw [hL]
    have hh := hK (K.symm z)
    rw [K.apply_symm_apply] at hh
    exact hh.symm⟩

theorem differenceDeck_apply (F : M ≃ₜ M) (L K : ℍ ≃ₜ ℍ)
    (hL : ∀ z,pr (L z)=F (pr z)) (hK : ∀ z,pr (K z)=F (pr z)) (z : ℍ) :
    differenceDeck pr F L K hL hK • (K z)=L z := by
  change L (K.symm (K z))=L z
  rw [K.symm_apply_apply]

include cov in
/-- The actual prescribed base point determines the whole lifted homeomorphism. -/
theorem homeomorph_unique (F : M ≃ₜ M) (a b : ℍ) (hab : F (pr a)=pr b)
    (L : ℍ ≃ₜ ℍ) (hL : ∀ z,pr (L z)=F (pr z)) (ha : L a=b) :
    L=homeomorph pr cov F a b hab := by
  apply Homeomorph.ext
  intro z
  exact congrFun (cov.eq_of_comp_eq L.continuous (homeomorph pr cov F a b hab).continuous
    ((funext hL).trans (funext (homeomorph_projection pr cov F a b hab)).symm) a
    (ha.trans (homeomorph_base pr cov F a b hab).symm)) z

/-- The identity-source specialization preserves the existing actual fiber deck map. -/
theorem identity_lift (a b : ℍ) (hab : pr a=pr b) :
    homeomorph pr cov (Homeomorph.refl M) a b hab=
      ThinPartUniversalCover.deckHomeomorph pr cov a b hab := by
  apply (homeomorph_unique pr cov (Homeomorph.refl M) a b hab
    (ThinPartUniversalCover.deckHomeomorph pr cov a b hab) _
    (ThinPartUniversalCover.deckHomeomorph_base pr cov a b hab)).symm
  intro z
  exact congrFun (ThinPartUniversalCover.deckHomeomorph_projection pr cov a b hab) z

section Analytic
local notation "P" => 𝓘(ℝ,ThinPartFermi.Plane)
local notation "C" => 𝓘(ℝ,ℂ)
variable [ChartedSpace ThinPartFermi.Plane M] [IsManifold P ω M]
    (sm : IsLocalDiffeomorph C P ω pr)

include sm in
/-- The actual continuous lift is analytic whenever the source map is analytic;
this is local inverse-branch reconstruction, not an isometry claim. -/
theorem lift_analytic (F : M ≃ₜ M) (hF : ContMDiff P P ω F)
    (L : ℍ ≃ₜ ℍ) (hL : ∀ z,pr (L z)=F (pr z)) : ContMDiff C C ω L := by
  intro z
  have hu := (sm (L z)).localInverse.open_target.mem_nhds (sm (L z)).localInverse_mem_target
  have he : (L : ℍ → ℍ) =ᶠ[𝓝 z] (sm (L z)).localInverse ∘ F ∘ pr := by
    filter_upwards [L.continuous.continuousAt.tendsto.eventually hu] with w hw
    have hi := (sm (L z)).localInverse_left_inv hw
    rw [hL] at hi
    exact hi.symm
  have hi := (sm (L z)).contMDiffAt_localInverse
  rw [hL] at hi
  exact (hi.comp z ((hF.comp sm.contMDiff) z)).congr_of_eventuallyEq he

/-- The constructed actual homeomorphic lift has analytic inverse as well. -/
def diffeomorph (F : Diffeomorph P P M M ω) (a b : ℍ) (hab : F (pr a)=pr b) :
    Diffeomorph C C ℍ ℍ ω where
  toEquiv := (homeomorph pr cov F.toHomeomorph a b hab).toEquiv
  contMDiff_toFun := lift_analytic pr sm F.toHomeomorph F.contMDiff
    (homeomorph pr cov F.toHomeomorph a b hab) (homeomorph_projection pr cov F.toHomeomorph a b hab)
  contMDiff_invFun := lift_analytic pr sm F.symm.toHomeomorph F.symm.contMDiff
    (homeomorph pr cov F.toHomeomorph a b hab).symm
    (inverse_projection pr F.toHomeomorph (homeomorph pr cov F.toHomeomorph a b hab)
      (homeomorph_projection pr cov F.toHomeomorph a b hab))

end Analytic
section Holomorphic
local notation "C" => 𝓘(ℂ,ℂ)
variable [ChartedSpace ℂ M] [IsManifold C ω M] (sm : IsLocalDiffeomorph C C ω pr)

include sm in
/-- With actual complex-analytic cover and source data, the actual continuous lift
is complex analytic. Real analyticity alone is deliberately not substituted. -/
theorem lift_holomorphic (F : M ≃ₜ M) (hF : ContMDiff C C ω F)
    (L : ℍ ≃ₜ ℍ) (hL : ∀ z,pr (L z)=F (pr z)) : ContMDiff C C ω L := by
  intro z
  have hu := (sm (L z)).localInverse.open_target.mem_nhds (sm (L z)).localInverse_mem_target
  have he : (L : ℍ → ℍ) =ᶠ[𝓝 z] (sm (L z)).localInverse ∘ F ∘ pr := by
    filter_upwards [L.continuous.continuousAt.tendsto.eventually hu] with w hw
    have hi := (sm (L z)).localInverse_left_inv hw
    rw [hL] at hi
    exact hi.symm
  have hi := (sm (L z)).contMDiffAt_localInverse
  rw [hL] at hi
  exact (hi.comp z ((hF.comp sm.contMDiff) z)).congr_of_eventuallyEq he

/-- The prescribed actual lift is a biholomorphic H-automorphism when both
physical source maps and their cover are genuinely complex analytic. -/
def holomorphicDiffeomorph (F : Diffeomorph C C M M ω) (a b : ℍ) (hab : F (pr a)=pr b) :
    Diffeomorph C C ℍ ℍ ω where
  toEquiv := (homeomorph pr cov F.toHomeomorph a b hab).toEquiv
  contMDiff_toFun := lift_holomorphic pr sm F.toHomeomorph F.contMDiff
    (homeomorph pr cov F.toHomeomorph a b hab) (homeomorph_projection pr cov F.toHomeomorph a b hab)
  contMDiff_invFun := lift_holomorphic pr sm F.symm.toHomeomorph F.symm.contMDiff
    (homeomorph pr cov F.toHomeomorph a b hab).symm
    (inverse_projection pr F.toHomeomorph (homeomorph pr cov F.toHomeomorph a b hab)
      (homeomorph_projection pr cov F.toHomeomorph a b hab))

end Holomorphic

section Countermodel
open ThinPartFermi
open scoped Bundle
local notation "P" => 𝓘(ℝ,Plane)
local notation "C" => 𝓘(ℝ,ℂ)

/-- Literal radial stretching is analytic and invertible but does not preserve
the actual hyperbolic Fermi metric. -/
def stretchLinear : Plane ≃L[ℝ] Plane where
  toLinearEquiv := {
    toFun := fun p => (2*p.1,p.2)
    invFun := fun p => (p.1/2,p.2)
    left_inv := by intro p; ext <;> simp
    right_inv := by intro p; ext <;> simp <;> ring
    map_add' := by intro p q; ext <;> simp [mul_add]
    map_smul' := by intro r p; ext <;> simp <;> ring }
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

def stretch : Diffeomorph P P Plane Plane ω where
  toEquiv := stretchLinear.toLinearEquiv.toEquiv
  contMDiff_toFun := stretchLinear.contDiff.contMDiff
  contMDiff_invFun := stretchLinear.symm.contDiff.contMDiff

theorem stretch_derivative (p : Plane) :
    mfderiv P P stretch p=stretchLinear.toContinuousLinearMap := by
  rw [mfderiv_eq_fderiv]
  exact stretchLinear.hasFDerivAt.fderiv

theorem stretch_metric_failure :
    letI : Bundle.RiemannianBundle (fun p : Plane => TangentSpace P p) := ThinPartFermiCurvature.bundle
    @inner ℝ (TangentSpace P (stretch (0,0))) _
      (mfderiv P P stretch (0,0) (1,0)) (mfderiv P P stretch (0,0) (1,0))=4 ∧
    @inner ℝ (TangentSpace P ((0,0) : Plane)) _ (1,0) (1,0)=1 := by
  letI : Bundle.RiemannianBundle (fun p : Plane => TangentSpace P p) := ThinPartFermiCurvature.bundle
  rw [ThinPartFermiCurvature.installed_inner,ThinPartFermiCurvature.installed_inner,stretch_derivative]
  change ThinPartFermiCurvature.metric (2*(0:ℝ),0) (2*(1:ℝ),0) (2*(1:ℝ),0)=4 ∧
    ThinPartFermiCurvature.metric (0,0) (1,0) (1,0)=1
  norm_num [ThinPartFermiCurvature.metric,ThinPartCollarCylinder.metric]


/-- A genuine real analytic H-automorphism carrying the same failure upstairs. -/
def stretchLift : Diffeomorph C C ℍ ℍ ω :=
  (ThinPartSourceLiftSymmetry.fermiDiffeomorph.symm.trans stretch).trans
    ThinPartSourceLiftSymmetry.fermiDiffeomorph

theorem stretch_projection (z : ℍ) : inverse 1 (stretchLift z)=stretch (inverse 1 z) := by
  change inverse 1 (lift 1 (stretch (inverse 1 z)))=stretch (inverse 1 z)
  rw [inverse_left 1 one_ne_zero]

/-- Real analyticity and the full commuting cover equation do not imply a native
hyperbolic isometry. The source and cover here are actual, not abstract predicates. -/
theorem stretch_not_isometry : ¬ Isometry stretchLift := by
  intro hi
  let g : ℍ ≃ᵢ ℍ := { stretchLift.toEquiv with isometry_toFun := hi }
  letI : Bundle.RiemannianBundle (fun p : Plane => TangentSpace P p) := ThinPartFermiCurvature.bundle
  have hm := ThinPartSourceLiftSymmetry.metric (inverse 1)
    ThinPartSourceLiftSymmetry.fermiDiffeomorph.symm.isLocalDiffeomorph
    (ThinPartFermi.homeomorph 1 one_ne_zero).symm.surjective stretch.toHomeomorph g
    (fun z => (stretch_projection z).symm) ThinPartSourceLiftSymmetry.fermi_cover_metric
    (0,0) (1,0) (1,0)
  change @inner ℝ (TangentSpace P (stretch ((0,0) : Plane))) _
    (mfderiv P P stretch (0,0) (1,0)) (mfderiv P P stretch (0,0) (1,0))=
      @inner ℝ (TangentSpace P ((0,0) : Plane)) _ (1,0) (1,0) at hm
  have hs := stretch_metric_failure
  rw [hs.1,hs.2] at hm
  norm_num at hm

/-- Nonidentity deck lifts already occur over the identity map of the genuine
noncompact cyclic source. Choosing source automorphisms does not force unique lifts. -/
theorem genuine_cyclic_ambiguity :
    let pr := ThinPartFermiQuotient.quotientMap 1
    ∃ L : ℍ ≃ₜ ℍ,L≠Homeomorph.refl ℍ ∧ ∀ z,pr (L z)=pr z := by
  obtain ⟨k,hk,hproj⟩ := ThinPartUniversalCover.genuine_cyclic_deck
  refine ⟨(k : ℍ ≃ₜ ℍ),?_,fun z => deck.proj_smul k z⟩
  intro he
  apply hk
  exact Subtype.ext he

end Countermodel
end Bolza.ThinPartAutomorphismLift
