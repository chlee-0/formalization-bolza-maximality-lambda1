/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Mathlib.Topology.Connected.Basic
public import Mathlib.Topology.Separation.Hausdorff
public import Mathlib.Topology.Homeomorph.Defs

/-! Extend an ordinary covering isomorphism by the closure of its graph.
Connected ordinary traces and finite fibers give single-valuedness. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.R2EOctagonBelyiSide.CompactGraphExtension

open Filter Set Topology

universe u v w

variable {X : Type u} {Y : Type v} {B : Type w}
  [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace B]

/-- Every neighborhood contains a neighborhood with a connected ordinary trace. -/
def ConnectedTraces (S : Set X) : Prop :=
  ∀ x : X, ∀ W ∈ 𝓝 x, ∃ V ∈ 𝓝 x, V ⊆ W ∧ IsConnected (V ∩ S)

theorem ConnectedTraces.dense {S : Set X} (h : ConnectedTraces S) : Dense S := by
  intro x
  apply mem_closure_iff_nhds.mpr
  intro W hW
  obtain ⟨V, _, hVW, hV⟩ := h x W hW
  obtain ⟨z, hzV, hzS⟩ := hV.nonempty
  exact ⟨z, hVW hzV, hzS⟩

def graphClosure {S : Set X} {T : Set Y} (F : S ≃ₜ T) : Set (X × Y) :=
  closure (range fun x : S => (x.val, (F x).val))

theorem graphClosure_graph {S : Set X} {T : Set Y} (F : S ≃ₜ T) (x : S) :
    (x.val, (F x).val) ∈ graphClosure F :=
  subset_closure (mem_range_self x)

theorem graphClosure_projection_eq [T2Space B] {S : Set X} {T : Set Y} (F : S ≃ₜ T)
    {p : X → B} {q : Y → B} (hp : Continuous p) (hq : Continuous q)
    (hF : ∀ x : S, q (F x).val = p x.val) {z : X × Y} (hz : z ∈ graphClosure F) :
    q z.2 = p z.1 := by
  have hclosed : IsClosed {v : X × Y | q v.2 = p v.1} :=
    isClosed_eq (hq.comp continuous_snd) (hp.comp continuous_fst)
  apply closure_minimal _ hclosed hz
  rintro _ ⟨x, rfl⟩
  exact hF x

private theorem graphClosure_point_in_trace {S : Set X} {T : Set Y} (F : S ≃ₜ T)
    {x : X} {y : Y} (h : (x, y) ∈ graphClosure F)
    {U : Set X} {V : Set Y} (hu : U ∈ 𝓝 x) (hv : V ∈ 𝓝 y) :
    ∃ a : S, a.val ∈ U ∧ (F a).val ∈ V := by
  obtain ⟨_, hmem, ⟨a, rfl⟩⟩ :=
    mem_closure_iff_nhds.mp h (U ×ˢ V) (prod_mem_nhds hu hv)
  exact ⟨a, hmem⟩

private theorem fiber_separated [T2Space Y] {q : Y → B} (b : B) (y : Y)
    (hf : (q ⁻¹' {b}).Finite) :
    SeparatedNhds ({y} : Set Y) ((q ⁻¹' {b}) \ {y}) :=
  SeparatedNhds.of_isCompact_isCompact isCompact_singleton (hf.sdiff).isCompact
    (Set.disjoint_left.mpr fun _ ha hb => hb.2 ha)

/-- A connected ordinary trace cannot accumulate on two distinct points of a finite fiber. -/
theorem graphClosure_single_valued [CompactSpace Y] [T2Space Y] [T2Space B]
    {S : Set X} {T : Set Y} (F : S ≃ₜ T) (hS : ConnectedTraces S)
    {p : X → B} {q : Y → B} (hp : Continuous p) (hq : Continuous q)
    (hF : ∀ x : S, q (F x).val = p x.val)
    (hfinite : ∀ b : B, (q ⁻¹' {b}).Finite)
    {x : X} {y z : Y} (hy : (x, y) ∈ graphClosure F) (hz : (x, z) ∈ graphClosure F) :
    y = z := by
  by_contra hyz
  have hzq := graphClosure_projection_eq F hp hq hF hz
  obtain ⟨U, V, hoU, hoV, hyU, hV, hd⟩ := fiber_separated (p x) y (hfinite (p x))
  have hzV : z ∈ V := hV ⟨hzq, fun he => hyz (show z = y from he).symm⟩
  let W := p ⁻¹' (q '' (U ∪ V)ᶜ)ᶜ
  have hoW : IsOpen W := ((hq.isClosedMap _ (hoU.union hoV).isClosed_compl).isOpen_compl).preimage hp
  have hxW : x ∈ W := by
    rintro ⟨w, hw, hwq⟩
    by_cases he : w = y
    · exact hw (Or.inl (he.symm ▸ hyU (mem_singleton y)))
    · exact hw (Or.inr (hV ⟨hwq, he⟩))
  obtain ⟨A, hA, hAW, hconn⟩ := hS x W (hoW.mem_nhds hxW)
  let f : S → Y := fun a => (F a).val
  let L : Set S := Subtype.val ⁻¹' A
  have him : (Subtype.val '' L : Set X) = A ∩ S := by
    ext a
    exact ⟨by rintro ⟨a, ha, rfl⟩; exact ⟨ha, a.property⟩,
      by rintro ⟨ha, hs⟩; exact ⟨⟨a, hs⟩, ha, rfl⟩⟩
  have hcL : IsPreconnected L :=
    IsInducing.subtypeVal.isPreconnected_image.mp (him.symm ▸ hconn.isPreconnected)
  have himage : IsPreconnected (f '' L) :=
    hcL.image f (continuous_subtypeVal.comp F.continuous).continuousOn
  have hsub : f '' L ⊆ U ∪ V := by
    rintro _ ⟨a, ha, rfl⟩
    by_contra hb
    exact hAW ha ⟨f a, hb, hF a⟩
  obtain ⟨a, ha, haU⟩ := graphClosure_point_in_trace F hy hA (hoU.mem_nhds (hyU (mem_singleton y)))
  obtain ⟨b, hb, hbV⟩ := graphClosure_point_in_trace F hz hA (hoV.mem_nhds hzV)
  rcases IsPreconnected.subset_or_subset hoU hoV hd hsub himage with hu | hv
  · exact Set.disjoint_left.mp hd (hu (mem_image_of_mem _ hb)) hbV
  · exact Set.disjoint_left.mp hd haU (hv (mem_image_of_mem _ ha))

theorem graphClosure_swap {S : Set X} {T : Set Y} (F : S ≃ₜ T) {x : X} {y : Y}
    (h : (x, y) ∈ graphClosure F) : (y, x) ∈ graphClosure F.symm := by
  have hswap : Prod.swap '' (range fun a : S => (a.val, (F a).val)) ⊆ graphClosure F.symm := by
    rintro _ ⟨_, ⟨a, rfl⟩, rfl⟩
    exact subset_closure ⟨F a, by simp⟩
  exact closure_minimal hswap isClosed_closure (image_closure_subset_closure_image continuous_swap
    (mem_image_of_mem Prod.swap h))

private theorem first_surjective [CompactSpace X] [CompactSpace Y] [T2Space X]
    {S : Set X} {T : Set Y} (F : S ≃ₜ T) (hS : Dense S) :
    Function.Surjective (fun z : graphClosure F => z.val.1) := by
  letI graphCompact : CompactSpace (graphClosure F) :=
    isCompact_iff_compactSpace.mp (isClosed_closure (s := range fun a : S => (a.val, (F a).val))).isCompact
  have hc : Continuous (fun z : graphClosure F => z.val.1) := continuous_fst.comp continuous_subtypeVal
  have hs : S ⊆ range (fun z : graphClosure F => z.val.1) := by
    intro x hx
    exact ⟨⟨(x, (F ⟨x, hx⟩).val), graphClosure_graph F ⟨x, hx⟩⟩, rfl⟩
  have ht := hc.isClosedMap.isClosed_range.closure_subset_iff.mpr hs
  exact (range_eq_univ).mp (Set.eq_univ_of_forall (fun x => ht (hS x)))

/-- The closure of the ordinary graph is the graph of a homeomorphism of the compact spaces. -/
theorem exists_filled_homeomorph [CompactSpace X] [CompactSpace Y] [T2Space X] [T2Space Y] [T2Space B]
    {S : Set X} {T : Set Y} (F : S ≃ₜ T) (hS : ConnectedTraces S) (hT : ConnectedTraces T)
    {p : X → B} {q : Y → B} (hp : Continuous p) (hq : Continuous q)
    (hF : ∀ x : S, q (F x).val = p x.val)
    (hpf : ∀ b : B, (p ⁻¹' {b}).Finite) (hqf : ∀ b : B, (q ⁻¹' {b}).Finite) :
    ∃ E : X ≃ₜ Y, (∀ x : S, E x.val = (F x).val) ∧ ∀ x, q (E x) = p x := by
  let R := graphClosure F
  letI graphCompact : CompactSpace R :=
    isCompact_iff_compactSpace.mp (isClosed_closure (s := range fun a : S => (a.val, (F a).val))).isCompact
  let first (z : R) := z.val.1
  let second (z : R) := z.val.2
  have hfirstC : Continuous first := continuous_fst.comp continuous_subtypeVal
  have hsecondC : Continuous second := continuous_snd.comp continuous_subtypeVal
  have hFs (y : T) : p (F.symm y).val = q y.val := by
    simpa only [F.apply_symm_apply] using (hF (F.symm y)).symm
  have hfi : Function.Injective first := by
    intro a b h
    change a.val.1 = b.val.1 at h
    have hb : (a.val.1, b.val.2) ∈ graphClosure F := by rw [h]; exact b.property
    exact Subtype.ext (Prod.ext h (graphClosure_single_valued F hS hp hq hF hqf a.property hb))
  have hsi : Function.Injective second := by
    intro a b h
    apply Subtype.ext
    have ha := graphClosure_swap F a.property
    have hb := graphClosure_swap F b.property
    change a.val.2 = b.val.2 at h
    have hb' : (a.val.2, b.val.1) ∈ graphClosure F.symm := by rw [h]; exact hb
    exact Prod.ext (graphClosure_single_valued F.symm hT hq hp hFs hpf ha hb') h
  have hss : Function.Surjective second := by
    intro y
    obtain ⟨z, hz⟩ := first_surjective F.symm hT.dense y
    have hswap : (z.val.2, z.val.1) ∈ graphClosure F := by
      simpa only [Homeomorph.symm_symm] using graphClosure_swap F.symm z.property
    exact ⟨⟨(z.val.2, z.val.1), hswap⟩, hz⟩
  let L : R ≃ₜ X := (Equiv.ofBijective first ⟨hfi, first_surjective F hS.dense⟩).toHomeomorphOfContinuousClosed
    hfirstC hfirstC.isClosedMap
  let M : R ≃ₜ Y := (Equiv.ofBijective second ⟨hsi, hss⟩).toHomeomorphOfContinuousClosed
    hsecondC hsecondC.isClosedMap
  let E := L.symm.trans M
  refine ⟨E, ?_, fun x => ?_⟩
  · intro x
    let z : R := ⟨(x.val, (F x).val), graphClosure_graph F x⟩
    have hl : L z = x.val := rfl
    change M (L.symm x.val) = (F x).val
    rw [← hl, L.symm_apply_apply] <;> rfl
  · let z := L.symm x
    have hz : z.val.1 = x := L.apply_symm_apply x
    change q z.val.2 = p x
    exact (graphClosure_projection_eq F hp hq hF z.property).trans (congrArg p hz)

end Bolza.R2EOctagonBelyiSide.CompactGraphExtension
