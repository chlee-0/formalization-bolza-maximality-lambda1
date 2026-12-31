/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThinPartConjugatedOperator
public import Mathlib.Topology.Covering.Deck
public import Mathlib.Topology.Homeomorph.Quotient

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Bolza.ThinPartUniversalCover
open Topology Set
open scoped UpperHalfPlane

section

variable {M : Type*} [TopologicalSpace M] (π : ℍ → M) (cov : IsCoveringMap π)
include cov

/-- Lift the actual covering projection with specified points in one fiber. -/
def mapLift (a b : ℍ) (hab : π a = π b) : C(ℍ, ℍ) :=
  (cov.existsUnique_continuousMap_lifts ⟨π,cov.continuous⟩ a b hab.symm).choose

theorem mapLift_base (a b : ℍ) (hab : π a = π b) : mapLift π cov a b hab a = b :=
  (cov.existsUnique_continuousMap_lifts ⟨π,cov.continuous⟩ a b hab.symm).choose_spec.1.1

theorem mapLift_projection (a b : ℍ) (hab : π a = π b) :
    π ∘ mapLift π cov a b hab = π :=
  (cov.existsUnique_continuousMap_lifts ⟨π,cov.continuous⟩ a b hab.symm).choose_spec.1.2

/-- Uniqueness uses the actual covering separation and connected upstairs space. -/
theorem mapLift_unique (a b : ℍ) (hab : π a = π b) (F : C(ℍ,ℍ))
    (hF : π ∘ F = π) (hFa : F a = b) : F = mapLift π cov a b hab := by
  apply DFunLike.coe_injective
  exact cov.eq_of_comp_eq F.continuous (mapLift π cov a b hab).continuous
    (hF.trans (mapLift_projection π cov a b hab).symm) a
    (hFa.trans (mapLift_base π cov a b hab).symm)

theorem mapLift_self (a : ℍ) : mapLift π cov a a rfl = ContinuousMap.id ℍ :=
  (mapLift_unique π cov a a rfl (ContinuousMap.id ℍ) rfl rfl).symm

theorem mapLift_trans (a b c : ℍ) (hab : π a = π b) (hbc : π b = π c) :
    (mapLift π cov b c hbc).comp (mapLift π cov a b hab) =
      mapLift π cov a c (hab.trans hbc) := by
  apply mapLift_unique π cov a c (hab.trans hbc)
  · funext z
    exact (congrFun (mapLift_projection π cov b c hbc) (mapLift π cov a b hab z)).trans
      (congrFun (mapLift_projection π cov a b hab) z)
  · change mapLift π cov b c hbc (mapLift π cov a b hab a) = c
    rw [mapLift_base,mapLift_base]

/-- The forward and reverse lifts are genuine inverse homeomorphisms. -/
def deckHomeomorph (a b : ℍ) (hab : π a = π b) : ℍ ≃ₜ ℍ where
  toFun := mapLift π cov a b hab
  invFun := mapLift π cov b a hab.symm
  left_inv z := by
    have he := congrArg (fun F : C(ℍ,ℍ) => F z) (mapLift_trans π cov a b a hab hab.symm)
    simpa only [ContinuousMap.comp_apply,mapLift_self,ContinuousMap.id_apply] using he
  right_inv z := by
    have he := congrArg (fun F : C(ℍ,ℍ) => F z) (mapLift_trans π cov b a b hab.symm hab)
    simpa only [ContinuousMap.comp_apply,mapLift_self,ContinuousMap.id_apply] using he
  continuous_toFun := (mapLift π cov a b hab).continuous
  continuous_invFun := (mapLift π cov b a hab.symm).continuous

theorem deckHomeomorph_base (a b : ℍ) (hab : π a = π b) :
    deckHomeomorph π cov a b hab a = b := mapLift_base π cov a b hab

theorem deckHomeomorph_projection (a b : ℍ) (hab : π a = π b) :
    π ∘ deckHomeomorph π cov a b hab = π := mapLift_projection π cov a b hab

/-- Construct an element of the actual library deck subgroup, without a fiber-action premise. -/
def deckOf (a b : ℍ) (hab : π a = π b) : deck π :=
  ⟨deckHomeomorph π cov a b hab,deckHomeomorph_projection π cov a b hab⟩

theorem deckOf_base (a b : ℍ) (hab : π a = π b) :
    deckOf π cov a b hab • a = b := mapLift_base π cov a b hab

/-- An actual deck transformation is determined by its value at any upstairs point. -/
theorem deck_ext (a : ℍ) (g k : deck π) (he : g • a = k • a) : g = k := by
  apply Subtype.ext
  apply Homeomorph.ext
  intro z
  have hh := cov.eq_of_comp_eq (g : ℍ ≃ₜ ℍ).continuous (k : ℍ ≃ₜ ℍ).continuous
    ((deck.comp_eq g).trans (deck.comp_eq k).symm) a he
  exact congrFun hh z

theorem deck_cancel : IsCancelSMul (deck π) ℍ where
  right_cancel' g k a he := deck_ext π cov a g k he

/-- Fiber transitivity is derived from simple connectedness and lifting, not assumed. -/
theorem fiber_orbit (a b : ℍ) : π a = π b ↔ a ∈ MulAction.orbit (deck π) b := by
  constructor
  · intro hab
    exact ⟨deckOf π cov b a hab.symm,deckOf_base π cov b a hab.symm⟩
  · rintro ⟨g,hg⟩
    exact (congrArg π hg).symm.trans (deck.proj_smul g b)

/-- Surjectivity and the derived entire deck action give an actual quotient covering. -/
theorem quotient_covering (surj : Function.Surjective π) : IsQuotientCoveringMap π (deck π) := by
  apply (isQuotientCoveringMap_iff_isCoveringMap_and π (deck π)).mpr
  exact ⟨cov,surj,inferInstance,deck_cancel π cov,fun {a b} => fiber_orbit π cov a b⟩

/-- Actual nonidentity deck translates have disjoint sufficiently small neighborhoods. -/
theorem deck_disjoint (surj : Function.Surjective π) (a : ℍ) :
    ∃ U ∈ 𝓝 a, ∀ g : deck π, ((g • ·) '' U ∩ U).Nonempty → g = 1 :=
  (quotient_covering π cov surj).disjoint a

/-- The specified covered base is homeomorphic to the entire actual deck-orbit quotient. -/
def sourceHomeomorph (surj : Function.Surjective π) :
    Quotient (MulAction.orbitRel (deck π) ℍ) ≃ₜ M := by
  let e : Quotient (MulAction.orbitRel (deck π) ℍ) ≃ₜ Quotient (Setoid.ker π) :=
    Homeomorph.Quotient.congrRight (fun a b => (fiber_orbit π cov a b).symm)
  exact e.trans (Topology.IsQuotientMap.homeomorph (f := ⟨π,cov.continuous⟩) (cov.isQuotientMap surj))

theorem sourceHomeomorph_projection (surj : Function.Surjective π) (z : ℍ) :
    sourceHomeomorph π cov surj (Quotient.mk'' z) = π z := rfl

theorem compact_quotient (surj : Function.Surjective π) [CompactSpace M] :
    CompactSpace (Quotient (MulAction.orbitRel (deck π) ℍ)) :=
  (sourceHomeomorph π cov surj).symm.compactSpace

end

/-- The genuine cyclic covering has a nonidentity deck element and exercises the source map. -/
theorem genuine_cyclic_deck :
    let π := ThinPartFermiQuotient.quotientMap 1
    ∃ g : deck π, g ≠ 1 ∧
      sourceHomeomorph π (ThinPartFermiPaths.quotient_isCoveringMap 1)
        (ThinPartFermiQuotient.quotientMap_surjective 1) (Quotient.mk'' (g • UpperHalfPlane.I)) = π UpperHalfPlane.I := by
  dsimp only
  let π := ThinPartFermiQuotient.quotientMap 1
  let cov := ThinPartFermiPaths.quotient_isCoveringMap 1
  let b := ThinPartFermiQuotient.shift 1 1 UpperHalfPlane.I
  have hab : π UpperHalfPlane.I = π b :=
    (ThinPartFermiQuotient.quotientMap_eq_iff 1 (by norm_num) _ _).mpr ⟨1,by simp only [b,Int.cast_one]⟩
  have hb : b ≠ UpperHalfPlane.I := by
    have hd := ThinPartUniformizingAction.periodMatrix_displacement 1 (by norm_num)
    rw [ThinPartUniformizingAction.periodMatrix_native] at hd
    change dist UpperHalfPlane.I b = 1 at hd
    intro he
    rw [he,dist_self] at hd
    norm_num at hd
  let g := deckOf π cov UpperHalfPlane.I b hab
  refine ⟨g,?_,?_⟩
  · intro he
    apply hb
    have hh : g • UpperHalfPlane.I = b := deckOf_base π cov UpperHalfPlane.I b hab
    simpa only [he,one_smul] using hh.symm
  · exact (sourceHomeomorph_projection π cov (ThinPartFermiQuotient.quotientMap_surjective 1) _).trans
      (deck.proj_smul g UpperHalfPlane.I)

end Bolza.ThinPartUniversalCover
