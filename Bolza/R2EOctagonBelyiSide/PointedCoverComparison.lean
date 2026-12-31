/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Mathlib.Topology.Homotopy.Lifting

/-! Pointed covering comparison through the fixed-point criterion for loop lifting. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.R2EOctagonBelyiSide.PointedCoverComparison

open Set Topology CategoryTheory
open Path.Homotopic.Quotient

universe u v w

variable {A : Type u} {D : Type v} {B : Type w}
  [TopologicalSpace A] [TopologicalSpace D] [TopologicalSpace B]

/-- The fixed loops are exactly the image of the pointed fundamental group.
This is the R2d closed-lift proof with an arbitrary covering projection. -/
theorem fixed_iff_mem_range {p : A → B} (cov : IsCoveringMap p)
    (a : A) {x : B} (ha : p a = x) (γ : FundamentalGroup B x) :
    cov.monodromyPerm x γ ⟨a, ha⟩ = ⟨a, ha⟩ ↔
      γ ∈ (FundamentalGroup.mapOfEq ⟨p, cov.continuous⟩ ha).range := by
  subst x
  let e : p ⁻¹' ({p a} : Set B) := ⟨a, rfl⟩
  let P : C(A, B) := ⟨p, cov.continuous⟩
  change cov.monodromy γ.asHom e = e ↔ _
  constructor
  · intro h
    have ht : a = (cov.monodromy γ.asHom e).val := (congrArg Subtype.val h).symm
    let Γ := cov.liftPathQuotient γ.asHom e
    refine ⟨FundamentalGroup.fromPath (Γ.cast rfl ht), ?_⟩
    apply End.ext
    rw [FundamentalGroup.mapOfEq_apply]
    change (((Γ.cast rfl ht).map P).cast rfl rfl) = γ.asHom
    rw [cast_rfl_rfl, map_cast]
    have hsource : p e.val = p a := rfl
    have htarget : p (cov.monodromy γ.asHom e).val = p a :=
      (cov.monodromy γ.asHom e).property
    have hmap : Γ.map P = Path.Homotopic.Quotient.cast γ.asHom hsource htarget :=
      cov.map_liftPathQuotient γ.asHom e
    rw [hmap]
    exact (cast_cast γ.asHom hsource htarget rfl (congrArg p ht)).trans (cast_rfl_rfl γ.asHom)
  · rintro ⟨Γ, rfl⟩
    rw [FundamentalGroup.mapOfEq_apply]
    change cov.monodromy ((Γ.asHom.map P).cast rfl rfl) e = e
    rw [cast_rfl_rfl]
    exact cov.monodromy_map Γ.asHom

theorem mapOfEq_rfl (p : C(A, B)) (a : A) :
    FundamentalGroup.mapOfEq p (x := a) rfl = FundamentalGroup.map p a := by
  apply MonoidHom.ext
  intro γ
  apply End.ext
  rw [FundamentalGroup.mapOfEq_apply]
  exact cast_rfl_rfl (γ.asHom.map p)

theorem exists_cover_lift {p : A → B} {q : D → B}
    (cp : IsCoveringMap p) (cq : IsCoveringMap q)
    [PathConnectedSpace A] [LocallyPathConnectedSpace A]
    {x : B} (a : p ⁻¹' {x}) (b : q ⁻¹' {x})
    (h : ∀ γ : FundamentalGroup B x,
      cp.monodromyPerm x γ a = a → cq.monodromyPerm x γ b = b) :
    ∃ F : C(A, D), F a.val = b.val ∧ q ∘ F = p := by
  rcases a with ⟨a, ha⟩
  change p a = x at ha
  subst x
  let P : C(A, B) := ⟨p, cp.continuous⟩
  let Q : C(D, B) := ⟨q, cq.continuous⟩
  have hr : (FundamentalGroup.map P a).range ≤
      (FundamentalGroup.mapOfEq Q b.property).range := by
    intro γ hγ
    apply (fixed_iff_mem_range cq b.val b.property γ).mp
    apply h γ
    apply (fixed_iff_mem_range cp a rfl γ).mpr
    rw [mapOfEq_rfl]
    exact hγ
  exact (cq.existsUnique_continuousMap_lifts_of_range_le (f := P) b.property hr).exists

private theorem inverse_of_cover_lifts {p : A → B} {q : D → B}
    [PreconnectedSpace A] (cp : IsCoveringMap p) (F : C(A, D)) (G : C(D, A))
    (hF : q ∘ F = p) (hG : p ∘ G = q) (a : A) (b : D)
    (hFa : F a = b) (hGb : G b = a) :
    ∀ a' : A, G (F a') = a' := by
  have hcomp : p ∘ (G ∘ F) = p ∘ id := by
    funext a'
    exact (congrFun hG (F a')).trans (congrFun hF a')
  have hpoint : (G ∘ F) a = id a := (congrArg G hFa).trans hGb
  have he := cp.eq_of_comp_eq (G.continuous.comp F.continuous) continuous_id hcomp a hpoint
  exact congrFun he

/-- An equivariant equivalence of ordinary fibers gives a homeomorphism over the common base. -/
theorem exists_cover_homeomorph {p : A → B} {q : D → B} (cp : IsCoveringMap p) (cq : IsCoveringMap q)
    [PathConnectedSpace A] [LocallyPathConnectedSpace A]
    [PathConnectedSpace D] [LocallyPathConnectedSpace D]
    {x : B} (a : p ⁻¹' {x}) (e : ↥(p ⁻¹' {x}) ≃ ↥(q ⁻¹' {x}))
    (he : ∀ (γ : FundamentalGroup B x) (u : p ⁻¹' {x}),
      e (cp.monodromyPerm x γ u) = cq.monodromyPerm x γ (e u)) :
    ∃ F : A ≃ₜ D, F a.val = (e a).val ∧ q ∘ F = p := by
  let b := e a
  have hforward (γ : FundamentalGroup B x) (h : cp.monodromyPerm x γ a = a) :
      cq.monodromyPerm x γ b = b := (he γ a).symm.trans (congrArg e h)
  have hback (γ : FundamentalGroup B x) (h : cq.monodromyPerm x γ b = b) :
      cp.monodromyPerm x γ a = a := e.injective ((he γ a).trans h)
  obtain ⟨F, hFa, hF⟩ := exists_cover_lift cp cq a b hforward
  obtain ⟨G, hGb, hG⟩ := exists_cover_lift cq cp b a hback
  exact ⟨{ toFun := F
           invFun := G
           left_inv := inverse_of_cover_lifts cp F G hF hG a.val b.val hFa hGb
           right_inv := inverse_of_cover_lifts cq G F hG hF b.val a.val hGb hFa
           continuous_toFun := F.continuous
           continuous_invFun := G.continuous }, hFa, hF⟩

end Bolza.R2EOctagonBelyiSide.PointedCoverComparison
