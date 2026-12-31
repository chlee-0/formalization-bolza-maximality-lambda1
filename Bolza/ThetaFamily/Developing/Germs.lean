/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThetaFamily.MobiusAtlas
public import Mathlib.Order.Filter.Germ.Basic

@[expose] public section
noncomputable section

namespace Bolza.ThetaFamily.Developing.Germs

open scoped UpperHalfPlane MatrixGroups
open Filter Set Topology TopologicalSpace
open ThetaFamily.MobiusAtlas
open ThinPartUniformizingAction (nativeSL2)

universe u v
variable {X : Type u} [TopologicalSpace X] (A : MobiusAtlas.{u, v} X)

/-- Positive coordinate germs, with the point of the original surface recorded. -/
def Germs :=
  Σ x : X, { f : Germ (𝓝 x) ℍ //
    ∃ (i : A.ι) (_ : x ∈ A.dom i) (a : SL(2, ℝ)),
      f = ((fun y => nativeSL2 a (A.chart i y)) : Germ (𝓝 x) ℍ) }

/-- The base point of a positive coordinate germ. -/
def base (e : Germs A) : X := e.1

/-- A positive coordinate on a chart domain, viewed as a section of the germ space. -/
def mark (i : A.ι) (a : SL(2, ℝ)) (x : A.dom i) : Germs A :=
  ⟨x.val, ⟨(fun y => nativeSL2 a (A.chart i y)), i, x.property, a, rfl⟩⟩

/-- Evaluation at the base point respects equality of neighborhood germs. -/
def eval (e : Germs A) : ℍ :=
  e.2.val.liftOn (fun f => f e.1) (fun _ _ h => mem_of_mem_nhds h)

theorem eval_mark (i : A.ι) (a : SL(2, ℝ)) (x : A.dom i) :
    eval A (mark A i a x) = nativeSL2 a (A.chart i x) := rfl

theorem mark_eq_iff (i j : A.ι) (a b : SL(2, ℝ)) {x : X}
    (hi : x ∈ A.dom i) (hj : x ∈ A.dom j) :
    mark A i a ⟨x, hi⟩ = mark A j b ⟨x, hj⟩ ↔
      (fun y => nativeSL2 a (A.chart i y)) =ᶠ[𝓝 x]
        (fun y => nativeSL2 b (A.chart j y)) := by
  rw [← Germ.coe_eq]
  constructor
  · intro h
    have he := (Sigma.mk.inj_iff.mp h).2
    exact congrArg Subtype.val (eq_of_heq he)
  · intro h
    exact congrArg (Sigma.mk x) (Subtype.ext h)

/-- Every germ has a representative in any chart containing its base point. -/
theorem exists_mark (e : Germs A) (j : A.ι) (hj : base A e ∈ A.dom j) :
    ∃ a : SL(2, ℝ), e = mark A j a ⟨base A e, hj⟩ := by
  rcases e with ⟨x, f, i, hi, b, hb⟩
  change x ∈ A.dom j at hj
  obtain ⟨d, hd⟩ := A.compat j i x hj hi
  refine ⟨b * d, congrArg (Sigma.mk x) (Subtype.ext (hb.trans ?_))⟩
  apply Germ.coe_eq.mpr
  filter_upwards [hd] with y hy
  rw [nativeSL2.map_mul, IsometryEquiv.mul_apply, hy]

/-- The final topology for the sections of all positive coordinates. -/
instance germsTopology : TopologicalSpace (Germs A) :=
  ⨆ k : A.ι × SL(2, ℝ), TopologicalSpace.coinduced (mark A k.1 k.2) inferInstance

theorem continuous_mark (i : A.ι) (a : SL(2, ℝ)) : Continuous (mark A i a) :=
  continuous_iSup_rng (i := (i, a)) continuous_coinduced_rng

theorem continuous_base : Continuous (base A) := by
  apply continuous_iSup_dom.mpr
  intro k
  exact continuous_coinduced_dom.mpr continuous_subtype_val

theorem continuous_eval : Continuous (eval A) := by
  apply continuous_iSup_dom.mpr
  intro k
  exact continuous_coinduced_dom.mpr
    ((nativeSL2 k.2).continuous.comp (A.isOpenEmbedding_chart k.1).continuous)

theorem isOpenMap_mark (i : A.ι) (a : SL(2, ℝ)) : IsOpenMap (mark A i a) := by
  intro U hU
  apply isOpen_iSup_iff.mpr
  intro k
  apply isOpen_coinduced.mpr
  apply isOpen_iff_forall_mem_open.mpr
  rintro x ⟨y, hy, he⟩
  have hxy : y.val = x.val := congrArg (base A) he
  have hx : x.val ∈ A.dom i := hxy ▸ y.property
  have hyx : y = (⟨x.val, hx⟩ : A.dom i) := Subtype.ext hxy
  have he' : mark A i a ⟨x.val, hx⟩ = mark A k.1 k.2 x :=
    (congrArg (mark A i a) hyx).symm.trans he
  obtain ⟨V, hV, hVo, hxV⟩ :=
    eventually_nhds_iff.mp ((mark_eq_iff A i k.1 a k.2 hx x.property).mp he')
  let W := (Subtype.val '' U) ∩ V
  have hWo : IsOpen W := ((A.isOpen_dom i).isOpenMap_subtype_val _ hU).inter hVo
  refine ⟨Subtype.val ⁻¹' W, ?_, hWo.preimage continuous_subtype_val, ⟨⟨y, hy, hxy⟩, hxV⟩⟩
  rintro z ⟨⟨p, hp, hpz⟩, hz⟩
  have hiz : z.val ∈ A.dom i := hpz ▸ p.property
  have hmark : mark A i a ⟨z.val, hiz⟩ = mark A k.1 k.2 z := by
    apply (mark_eq_iff A i k.1 a k.2 hiz z.property).mpr
    have hnear : ∀ᶠ w in 𝓝 z.val, w ∈ V := hVo.mem_nhds hz
    filter_upwards [hnear] with w hw
    exact hV w hw
  exact ⟨p, hp, (congrArg (mark A i a) (Subtype.ext hpz)).trans hmark⟩

end Bolza.ThetaFamily.Developing.Germs
