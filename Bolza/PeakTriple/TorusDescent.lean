/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThinPartConjugatedAction
public import Bolza.HyperellipticQuotientG9SeparatorSideTransport
import Mathlib.Tactic.Group

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PeakTriple.TorusDescent

open scoped UpperHalfPlane ENNReal
open Set Topology
open Bolza.ThinPartConjugatedAction
open Bolza.ThinPartEmbeddedCollar (ambientOrbit)
open Bolza.HyperellipticQuotientG9SeparatorSideTransport (image_complement_component)

/-- The native isometry intertwining two pairs of marked generators
conjugates the entire subgroups they generate. -/
theorem conjugated_generated (e a b c d : ℍ ≃ᵢ ℍ) (ha : e * a = c * e) (hb : e * b = d * e) :
    conjugated (Subgroup.closure ({c, d} : Set (ℍ ≃ᵢ ℍ))) e = Subgroup.closure {a, b} := by
  have hc : e⁻¹ * c * e = a := by rw [mul_assoc, ← ha]; group
  have hd : e⁻¹ * d * e = b := by rw [mul_assoc, ← hb]; group
  rw [conjugated, MonoidHom.map_closure, Set.image_insert_eq, Set.image_singleton]
  change Subgroup.closure {e⁻¹ * c * (e⁻¹)⁻¹, e⁻¹ * d * (e⁻¹)⁻¹} = _
  rw [inv_inv, hc, hd]

/-- The full boundary walls of a one-holed torus lift are the translates
of a selected lift of its separating boundary. -/
def walls (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (K : Set ℍ) : Set ℍ :=
  ⋃ g : Γ, (g : ℍ ≃ᵢ ℍ) '' K

private theorem mem_walls_iff (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (K : Set ℍ) {z : ℍ} :
    z ∈ walls Γ K ↔ ∃ u ∈ K, (ambientOrbit Γ).r u z := by
  simp only [walls, mem_iUnion, mem_image]
  constructor
  · rintro ⟨g, u, hu, he⟩
    exact ⟨u, hu, g, he⟩
  · rintro ⟨u, hu, g, he⟩
    exact ⟨g, u, hu, he⟩

/-- Conjugation carries the walls and the closed component containing the
specified interior anchor. The interior condition rules out choosing a
different component of the cut. -/
theorem image_closed_component (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (e : ℍ ≃ᵢ ℍ) (K : Set ℍ)
    {z : ℍ} (hz : z ∈ (walls (conjugated Γ e) K)ᶜ) :
    e '' closure (connectedComponentIn (walls (conjugated Γ e) K)ᶜ z) =
      closure (connectedComponentIn (walls Γ (e '' K))ᶜ (e z)) := by
  have hw : e '' walls (conjugated Γ e) K = walls Γ (e '' K) := by
    ext w
    constructor
    · rintro ⟨v, hv, rfl⟩
      obtain ⟨u, hu, huv⟩ := (mem_walls_iff _ _).mp hv
      exact (mem_walls_iff _ _).mpr
        ⟨e u, mem_image_of_mem e hu, (orbit_iff Γ e u v).mp huv⟩
    · intro h
      obtain ⟨_, ⟨u, hu, rfl⟩, he⟩ := (mem_walls_iff _ _).mp h
      refine ⟨e.symm w, (mem_walls_iff _ _).mpr ⟨u, hu, ?_⟩, e.apply_symm_apply w⟩
      exact (orbit_iff Γ e u (e.symm w)).mpr (by simpa only [e.apply_symm_apply] using he)
  exact (e.toHomeomorph.image_closure _).trans
    (congrArg closure (image_complement_component e.toHomeomorph hw hz))

/-- The actual orbit infimum for a lift of a convex side is invariant
under conjugation. -/
theorem orbit_edist (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (e : ℍ ≃ᵢ ℍ) (x y : ℍ) :
    (⨅ g : conjugated Γ e, edist x ((g : ℍ ≃ᵢ ℍ) y)) =
      ⨅ g : Γ, edist (e x) ((g : ℍ ≃ᵢ ℍ) (e y)) := by
  apply le_antisymm
  · refine le_iInf fun k => ?_
    let g : conjugated Γ e := ⟨e⁻¹ * (k : ℍ ≃ᵢ ℍ) * e, conjugated_mem Γ e k k.property⟩
    refine (iInf_le _ g).trans_eq ?_
    calc
      edist x ((g : ℍ ≃ᵢ ℍ) y) = edist (e x) (e ((g : ℍ ≃ᵢ ℍ) y)) :=
        (e.edist_eq _ _).symm
      _ = edist (e x) ((k : ℍ ≃ᵢ ℍ) (e y)) := by
        change edist (e x) (e (e.symm ((k : ℍ ≃ᵢ ℍ) (e y)))) = _
        rw [e.apply_symm_apply]
  · refine le_iInf fun g => ?_
    obtain ⟨k, hk⟩ := element_lift Γ e g
    exact (iInf_le _ k).trans_eq (by rw [← hk y, e.edist_eq])

/-- The native projection of a homogeneous lifted side, with its
intrinsic quotient metric. The same metric law is needed independently
for either of the two sides. -/
structure SideProjection (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (R : Set ℍ)
    (T : Type*) [EMetricSpace T] where
  proj : R → T
  surjective : Function.Surjective proj
  edist_eq : ∀ x y : R, edist (proj x) (proj y) =
    ⨅ g : Γ, edist x.val ((g : ℍ ≃ᵢ ℍ) y.val)

/-- Descend to the intrinsic metric of the two sides. The projection
formula also transports every marked trace specified by its lifts. -/
theorem descend {T U : Type*} [EMetricSpace T] [EMetricSpace U]
    (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (e : ℍ ≃ᵢ ℍ) {R V : Set ℍ} (hV : e '' R = V)
    (P : SideProjection (conjugated Γ e) R T) (Q : SideProjection Γ V U) :
    ∃ F : T ≃ᵢ U, ∀ x : R,
      F (P.proj x) = Q.proj ⟨e x.val, hV ▸ mem_image_of_mem e x.property⟩ := by
  let f (x : R) : V := ⟨e x.val, hV ▸ mem_image_of_mem e x.property⟩
  have hf : Function.Surjective f := by
    intro y
    have hy : y.val ∈ e '' R := hV.symm ▸ y.property
    obtain ⟨z, hz, he⟩ := hy
    exact ⟨⟨z, hz⟩, Subtype.ext he⟩
  have hd (x y : R) : edist (P.proj x) (P.proj y) = edist (Q.proj (f x)) (Q.proj (f y)) := by
    rw [P.edist_eq, Q.edist_eq]
    exact orbit_edist Γ e x.val y.val
  let pick (t : T) : R := (P.surjective t).choose
  have hp (t : T) : P.proj (pick t) = t := (P.surjective t).choose_spec
  let ψ (t : T) : U := Q.proj (f (pick t))
  have hψ (x : R) : ψ (P.proj x) = Q.proj (f x) := by
    apply edist_eq_zero.mp
    change edist (Q.proj (f (pick (P.proj x)))) (Q.proj (f x)) = 0
    rw [← hd, hp, edist_self]
  have hiso : Isometry ψ := by
    intro x y
    obtain ⟨u, rfl⟩ := P.surjective x
    obtain ⟨v, rfl⟩ := P.surjective y
    rw [hψ, hψ, hd]
  have hsurj : Function.Surjective ψ := by
    intro y
    obtain ⟨v, rfl⟩ := Q.surjective y
    obtain ⟨x, rfl⟩ := hf v
    exact ⟨P.proj x, hψ x⟩
  exact ⟨⟨Equiv.ofBijective ψ ⟨hiso.injective, hsurj⟩, hiso⟩, hψ⟩

end Bolza.PeakTriple.TorusDescent
