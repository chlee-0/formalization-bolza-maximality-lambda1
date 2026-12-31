/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Mathlib.Topology.Separation.Hausdorff
public import Mathlib.Topology.ContinuousOn

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.CutTopologyDenseGluing

open Set Topology

variable {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]

/-- A continuous extension of a map on a dense set, defined on an open patch. -/
structure ExtensionPatch {D : Set M} (f : D → N) where
  domain : Set M
  open_domain : IsOpen domain
  map : domain → N
  continuous_map : Continuous map
  agrees : ∀ (p : domain) (hp : p.val ∈ D), map p = f ⟨p.val, hp⟩

theorem dense_restrict_open {D U : Set M} (hd : Dense D) (ho : IsOpen U) :
    Dense ((Subtype.val : U → M) ⁻¹' D) := by
  intro p
  apply closure_subtype.mpr
  have he : (Subtype.val : U → M) '' ((Subtype.val : U → M) ⁻¹' D) = U ∩ D := by
    ext w
    constructor
    · rintro ⟨v, hv, rfl⟩
      exact ⟨v.property, hv⟩
    · rintro ⟨hw, hdw⟩
      exact ⟨⟨w, hw⟩, hdw, rfl⟩
  rw [he]
  exact hd.open_subset_closure_inter ho p.property

/-- The two local formulas agree everywhere on their common domain. -/
theorem extensionPatch_agree [T2Space N] {D : Set M} {f : D → N} (hd : Dense D)
    (P Q : ExtensionPatch f) (x : M) (hx : x ∈ P.domain) (hy : x ∈ Q.domain) :
    P.map ⟨x, hx⟩ = Q.map ⟨x, hy⟩ := by
  let U := P.domain ∩ Q.domain
  let a (p : U) : P.domain := ⟨p.val, p.property.1⟩
  let b (p : U) : Q.domain := ⟨p.val, p.property.2⟩
  have ha : Continuous a := continuous_subtypeVal.subtype_mk _
  have hb : Continuous b := continuous_subtypeVal.subtype_mk _
  let E : Set U := {p | P.map (a p) = Q.map (b p)}
  have hE : IsClosed E := isClosed_eq (P.continuous_map.comp ha) (Q.continuous_map.comp hb)
  have he : ((Subtype.val : U → M) ⁻¹' D) ⊆ E := by
    intro p hp
    exact (P.agrees (a p) hp).trans (Q.agrees (b p) hp).symm
  exact closure_minimal he hE
    (dense_restrict_open hd (P.open_domain.inter Q.open_domain) ⟨x, hx, hy⟩)

/-- A map with local continuous extensions around all points has a
continuous extension that agrees with every such local formula. -/
theorem exists_extension [T2Space N] {D : Set M} {f : D → N} (hd : Dense D)
    (cover : ∀ p : M, ∃ P : ExtensionPatch f, p ∈ P.domain) :
    ∃ F : M → N, Continuous F ∧ ∀ (P : ExtensionPatch f) (p : P.domain), F p.val = P.map p := by
  classical
  let F (p : M) : N := (cover p).choose.map ⟨p, (cover p).choose_spec⟩
  have hF (P : ExtensionPatch f) (p : P.domain) : F p.val = P.map p :=
    extensionPatch_agree hd _ P p.val (cover p.val).choose_spec p.property
  refine ⟨F, ?_, hF⟩
  have hlocal (P : ExtensionPatch f) : ContinuousOn F P.domain :=
    continuousOn_iff_continuous_restrict.mpr (P.continuous_map.congr fun p => (hF P p).symm)
  have hcover : (⋃ P : ExtensionPatch f, P.domain) = univ := by
    apply eq_univ_of_forall
    intro p
    exact mem_iUnion.mpr (cover p)
  exact continuous_of_continuousOn_iUnion_of_isOpen hlocal (fun P => P.open_domain) hcover

end Bolza.PaperSkeleton.BersDraft.CutTopologyDenseGluing
