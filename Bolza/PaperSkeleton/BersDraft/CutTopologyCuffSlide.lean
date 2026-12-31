/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.CutTopologyCutCore
public import Bolza.PaperSkeleton.ClosedGeodesicsHomotopy
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.CutTopologyCuffSlide

open Set Topology Model Geodesics ClosedGeodesicsHomotopy
open CutTopologyCuffCylinder CutTopologyTruncation CutTopologyCutCore

variable {X : Surface} {c : Fin 3 → SimpleGeodesic X}

private theorem path_mem_tube (A : CuffCollars c) (i : Fin 3) (t : unitInterval) :
    (c i).path t ∈ A.tube i := by
  have h : (c i).path t ∈ range (fun θ : UnitAddCircle =>
      (A.chart i (CutTopologyCuffCylinder.center, θ)).val) :=
    (A.coreTrace i).symm ▸ mem_range_self t
  obtain ⟨θ, hθ⟩ := h
  exact hθ ▸ (A.chart i (CutTopologyCuffCylinder.center, θ)).property

private def tubePath (A : CuffCollars c) (i : Fin 3) (t : unitInterval) : A.tube i :=
  ⟨(c i).path t, path_mem_tube A i t⟩

private theorem tubePath_closed (A : CuffCollars c) (i : Fin 3) :
    tubePath A i 1 = tubePath A i 0 :=
  Subtype.ext ((c i).path.target.trans (c i).path.source.symm)

@[no_expose] def angle (A : CuffCollars c) (i : Fin 3) : C(unitInterval, UnitAddCircle) :=
  ⟨fun t => ((A.chart i).symm (tubePath A i t)).2,
    continuous_snd.comp ((A.chart i).symm.continuous.comp ((c i).path.continuous.subtype_mk _))⟩

theorem angle_closed (A : CuffCollars c) (i : Fin 3) : angle A i 1 = angle A i 0 :=
  congrArg (fun z => ((A.chart i).symm z).2) (tubePath_closed A i)

theorem chart_center_angle (A : CuffCollars c) (i : Fin 3) (t : unitInterval) :
    ambientChart A i (CutTopologyCuffCylinder.center, angle A i t) = (c i).path t := by
  have h : (c i).path t ∈ range (fun θ : UnitAddCircle =>
      (A.chart i (CutTopologyCuffCylinder.center, θ)).val) :=
    (A.coreTrace i).symm ▸ mem_range_self t
  obtain ⟨θ, hθ⟩ := h
  have hpath : tubePath A i t = A.chart i (CutTopologyCuffCylinder.center, θ) :=
    Subtype.ext hθ.symm
  have ha : angle A i t = θ := by
    change ((A.chart i).symm (tubePath A i t)).2 = θ
    rw [hpath, Homeomorph.symm_apply_apply]
  exact (congrArg (fun φ => ambientChart A i (CutTopologyCuffCylinder.center, φ)) ha).trans hθ

def boundaryPath (A : CuffCollars c) (q : Fin 3 × Bool) :
    Path (boundaryMap A q (angle A q.1 0)) (boundaryMap A q (angle A q.1 0)) where
  toFun t := boundaryMap A q (angle A q.1 t)
  continuous_toFun := (ambientChart_openEmbedding A q.1).continuous.comp
    (continuous_const.prodMk (angle A q.1).continuous)
  source' := rfl
  target' := congrArg (boundaryMap A q) (angle_closed A q.1)

theorem boundaryPath_simple (A : CuffCollars c) (q : Fin 3 × Bool) :
    InjOn (boundaryPath A q) {t | (t : ℝ) < 1} := by
  intro s hs t ht h
  have hchart : ambientChart A q.1 (signedRadius q.2, angle A q.1 s) =
      ambientChart A q.1 (signedRadius q.2, angle A q.1 t) := h
  have hp := (ambientChart_openEmbedding A q.1).injective hchart
  rw [Prod.mk.injEq] at hp
  have he := hp.2
  exact (c q.1).simple hs ht ((chart_center_angle A q.1 s).symm.trans
    ((congrArg (fun θ => ambientChart A q.1 (CutTopologyCuffCylinder.center, θ)) he).trans
      (chart_center_angle A q.1 t)))

private def slideRadius (b : Bool) (s : unitInterval) : Radial :=
  ⟨if b then s.val else -s.val, by
    have hs := s.property
    change 0 ≤ s.val ∧ s.val ≤ 1 at hs
    cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
      exact ⟨by linarith [hs.1, hs.2], by linarith [hs.1, hs.2]⟩⟩

private theorem slideRadius_continuous (b : Bool) : Continuous (slideRadius b) := by
  apply Continuous.subtype_mk
  cases b
  · exact continuous_subtypeVal.neg
  · exact continuous_subtypeVal

private theorem slideRadius_zero (b : Bool) :
    slideRadius b 0 = CutTopologyCuffCylinder.center := by
  apply Subtype.ext
  cases b <;> norm_num [slideRadius, CutTopologyCuffCylinder.center]

private theorem slideRadius_one (b : Bool) : slideRadius b 1 = signedRadius b := by
  apply Subtype.ext
  cases b <;> rfl

/-- The original cuff parametrization slides to either boundary copy. -/
theorem cuff_freeHomotopic_boundaryPath (A : CuffCollars c) (q : Fin 3 × Bool) :
    FreeHomotopic X (c q.1).path (boundaryPath A q) := by
  refine ⟨{
    toFun := fun w => ambientChart A q.1 (slideRadius q.2 w.1, angle A q.1 w.2)
    continuous_toFun := (ambientChart_openEmbedding A q.1).continuous.comp
      (((slideRadius_continuous q.2).comp continuous_fst).prodMk
        ((angle A q.1).continuous.comp continuous_snd))
    map_zero_left := fun t => ?_
    map_one_left := fun t => ?_
    prop' := fun s => ?_ }⟩
  · change ambientChart A q.1 (slideRadius q.2 0, angle A q.1 t) = (c q.1).path t
    rw [slideRadius_zero]
    exact chart_center_angle A q.1 t
  · change ambientChart A q.1 (slideRadius q.2 1, angle A q.1 t) = boundaryPath A q t
    rw [slideRadius_one] <;> rfl
  · change ambientChart A q.1 (slideRadius q.2 s, angle A q.1 1) =
      ambientChart A q.1 (slideRadius q.2 s, angle A q.1 0)
    rw [angle_closed]

end Bolza.PaperSkeleton.BersDraft.CutTopologyCuffSlide
