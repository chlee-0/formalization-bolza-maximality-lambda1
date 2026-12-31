/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThetaFamily.Developing.Germs
import Bolza.ThetaFamily.DoubleAtlasTransition
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Topology.Connected.Clopen

@[expose] public section
noncomputable section

namespace Bolza.ThetaFamily.Developing.GermSeparation

open scoped UpperHalfPlane MatrixGroups
open Filter Set Topology
open ThetaFamily.MobiusAtlas
open ThetaFamily.Developing.Germs
open ThetaFamily.DoubleAtlasTransition (positive_agree_two)
open ThinPartUniformizingAction (nativeSL2)

universe u v
variable {X : Type u} [TopologicalSpace X] (A : MobiusAtlas.{u, v} X)

/-- In a fixed chart, a positive coordinate germ determines its plane isometry. -/
theorem native_eq_of_mark_eq (i : A.ι) (a b : SL(2, ℝ)) (x : A.dom i)
    (h : mark A i a x = mark A i b x) : nativeSL2 a = nativeSL2 b := by
  obtain ⟨U, hU, hUo, hx⟩ := eventually_nhds_iff.mp
    ((mark_eq_iff A i i a b x.property x.property).mp h)
  let f : A.dom i → ℍ := fun p => A.chart i p
  let V : Set ℍ := f '' (Subtype.val ⁻¹' U)
  have hVo : IsOpen V :=
    (A.isOpenEmbedding_chart i).isOpenMap _ (hUo.preimage continuous_subtype_val)
  have hxV : f x ∈ V := ⟨x, hx, rfl⟩
  obtain ⟨w, hw⟩ := exists_ne (f x)
  have hV₂ : ∃ z ∈ V, z ≠ f x := by
    by_contra! hc
    have he : V = {f x} := Subset.antisymm (fun z hz => mem_singleton_iff.mpr (hc z hz))
      (singleton_subset_iff.mpr hxV)
    have ho : IsOpen ({f x} : Set ℍ) := he ▸ hVo
    have hfull : ({f x} : Set ℍ) = univ :=
      IsClopen.eq_univ ⟨isClosed_singleton, ho⟩ ⟨f x, rfl⟩
    exact hw (mem_singleton_iff.mp (hfull.symm ▸ mem_univ w))
  obtain ⟨z, ⟨y, hy, hyz⟩, hzx⟩ := hV₂
  apply positive_agree_two a b hzx
  · rw [← hyz]
    exact hU y hy
  · exact hU x hx

theorem isOpenEmbedding_mark (i : A.ι) (a : SL(2, ℝ)) :
    IsOpenEmbedding (mark A i a) :=
  IsOpenEmbedding.of_continuous_injective_isOpenMap (continuous_mark A i a)
    (fun _ _ h => Subtype.ext (congrArg (base A) h)) (isOpenMap_mark A i a)

/-- Germs over different surface points separate in the base. Distinct germs
over a common point separate in two sheets of a single chart. -/
instance germsT2Space [T2Space X] : T2Space (Germs A) where
  t2 := by
    intro e f hef
    by_cases hbase : base A e = base A f
    · obtain ⟨i, hi⟩ := A.cover (base A e)
      have hj : base A f ∈ A.dom i := hbase ▸ hi
      obtain ⟨a, ha⟩ := exists_mark A e i hi
      obtain ⟨b, hb⟩ := exists_mark A f i hj
      refine ⟨range (mark A i a), range (mark A i b),
        (isOpenEmbedding_mark A i a).isOpen_range, (isOpenEmbedding_mark A i b).isOpen_range,
        ⟨⟨_, hi⟩, ha.symm⟩, ⟨⟨_, hj⟩, hb.symm⟩, ?_⟩
      apply disjoint_left.mpr
      rintro _ ⟨p, rfl⟩ ⟨q, hq⟩
      have hpq : q = p := Subtype.ext (congrArg (base A) hq)
      subst q
      have hab := native_eq_of_mark_eq A i a b p hq.symm
      apply hef
      rw [ha, hb]
      have he : (⟨base A e, hi⟩ : A.dom i) = ⟨base A f, hj⟩ := Subtype.ext hbase
      rw [← he]
      exact (mark_eq_iff A i i a b hi hi).mpr
        (Eventually.of_forall fun x => congrArg (fun g : ℍ ≃ᵢ ℍ => g (A.chart i x)) hab)
    · obtain ⟨U, V, hU, hV, heU, hfV, hd⟩ := t2_separation hbase
      exact ⟨base A ⁻¹' U, base A ⁻¹' V, hU.preimage (continuous_base A),
        hV.preimage (continuous_base A), heU, hfV,
        disjoint_left.mpr fun _ hu hv => (disjoint_left.mp hd) hu hv⟩

end Bolza.ThetaFamily.Developing.GermSeparation
