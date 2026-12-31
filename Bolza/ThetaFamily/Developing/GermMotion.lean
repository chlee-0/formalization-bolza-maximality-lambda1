/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThetaFamily.Developing.Germs

@[expose] public section
noncomputable section

namespace Bolza.ThetaFamily.Developing.GermMotion

open scoped UpperHalfPlane MatrixGroups
open Filter Set Topology TopologicalSpace
open ThetaFamily.MobiusAtlas
open ThetaFamily.Developing.Germs
open ThinPartUniformizingAction (nativeSL2)

universe u v
variable {X : Type u} [TopologicalSpace X] (A : MobiusAtlas.{u, v} X)

private theorem map_chart_germ (a b : SL(2, ℝ)) (i : A.ι) (x : X) :
    Germ.map (nativeSL2 a : ℍ → ℍ)
        ((fun y => nativeSL2 b (A.chart i y)) : Germ (𝓝 x) ℍ) =
      ((fun y => nativeSL2 (a * b) (A.chart i y)) : Germ (𝓝 x) ℍ) := by
  rw [Germ.map_coe]
  apply Germ.coe_eq.mpr
  exact Eventually.of_forall fun y =>
    ((congrArg (fun g : ℍ ≃ᵢ ℍ => g (A.chart i y)) (nativeSL2.map_mul a b)).trans
      (IsometryEquiv.mul_apply (nativeSL2 a) (nativeSL2 b) (A.chart i y))).symm

/-- Postcompose a positive coordinate germ by a native positive motion. -/
def move (a : SL(2, ℝ)) (e : Germs A) : Germs A :=
  ⟨base A e, ⟨e.2.val.map (nativeSL2 a), by
    obtain ⟨i, hi, b, hb⟩ := e.2.property
    exact ⟨i, hi, a * b,
      (congrArg (Germ.map (nativeSL2 a : ℍ → ℍ)) hb).trans
        (map_chart_germ A a b i (base A e))⟩⟩⟩

theorem move_mark (a b : SL(2, ℝ)) (i : A.ι) (x : A.dom i) :
    move A a (mark A i b x) = mark A i (a * b) x :=
  congrArg (Sigma.mk x.val) (Subtype.ext (map_chart_germ A a b i x.val))

theorem continuous_move (a : SL(2, ℝ)) : Continuous (move A a) := by
  apply continuous_iSup_dom.mpr
  intro k
  apply continuous_coinduced_dom.mpr
  have he : move A a ∘ mark A k.1 k.2 = mark A k.1 (a * k.2) :=
    funext (move_mark A a k.2 k.1)
  rw [he]
  exact continuous_mark A _ _

theorem eval_move (a : SL(2, ℝ)) (e : Germs A) :
    eval A (move A a e) = nativeSL2 a (eval A e) := by
  obtain ⟨i, hi⟩ := A.cover (base A e)
  obtain ⟨b, hb⟩ := exists_mark A e i hi
  conv_lhs => rw [hb, move_mark, eval_mark, nativeSL2.map_mul, IsometryEquiv.mul_apply]
  conv_rhs => rw [hb, eval_mark]

theorem exists_move_of_base_eq (e f : Germs A) (h : base A e = base A f) :
    ∃ a : SL(2, ℝ), move A a e = f := by
  obtain ⟨i, hi⟩ := A.cover (base A e)
  have hj : base A f ∈ A.dom i := h ▸ hi
  obtain ⟨a, ha⟩ := exists_mark A e i hi
  obtain ⟨b, hb⟩ := exists_mark A f i hj
  refine ⟨b * a⁻¹, ?_⟩
  conv_lhs => rw [ha, move_mark, mul_assoc, inv_mul_cancel, mul_one]
  exact (congrArg (mark A i b) (Subtype.ext h)).trans hb.symm

end Bolza.ThetaFamily.Developing.GermMotion
