/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.MetricPants.SixArcCircle
public import TauCeti.Topology.JordanCurve.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.MetricPants.SixEdgeJordan

open Set Topology TauCeti
open HyperbolicPants.BoundaryCycle MetricPants.SixArcCircle

/-- Six embedded edges in cyclic order, with distinct vertices and
intersections only at edge endpoints, form a Jordan curve. -/
theorem isJordanCurve_of_six_edges (v : Fin 6 → ℂ) (f : Fin 6 → unitInterval → ℂ)
    (h₀ : ∀ i, f i 0 = v i) (h₁ : ∀ i, f i 1 = v (i + 1))
    (hv : Function.Injective v) (he : ∀ i, Function.Injective (f i))
    (hc : ∀ i, Continuous (f i))
    (hd : ∀ {i j t u}, i ≠ j → f i t = f j u → t = 0 ∨ t = 1) :
    IsJordanCurve (⋃ i, range (f i)) := by
  let J := ⋃ i, range (f i)
  let fv (i : Fin 6) (t : unitInterval) : J := ⟨f i t, mem_iUnion.mpr ⟨i, mem_range_self t⟩⟩
  let vv (i : Fin 6) : J := ⟨v i, mem_iUnion.mpr ⟨i, 0, h₀ i⟩⟩
  let cycle : HyperbolicPants.BoundaryCycle.Cycle J :=
    { vertex := vv
      edge := fv
      start := fun i => Subtype.ext (h₀ i)
      finish := fun i => Subtype.ext (h₁ i)
      vertex_injective := fun _ _ h => hv (congrArg (fun x : J => x.val) h)
      edge_injective := fun i _ _ h => he i (congrArg (fun x : J => x.val) h)
      edge_continuous := fun i => (hc i).subtype_mk _
      cover := by
        intro x
        obtain ⟨i, t, h⟩ := mem_iUnion.mp x.property
        exact ⟨i, t, Subtype.ext h⟩
      cross := fun hij h => hd hij (congrArg (fun x : J => x.val) h) }
  obtain ⟨e, _⟩ := HyperbolicPants.BoundaryCycle.exists_match sixArcCycle cycle
  let g : Circle ≃ₜ J := (AddCircle.homeomorphCircle (by norm_num : (6 : ℝ) ≠ 0)).symm.trans e
  let p : Circle → ℂ := fun x => (g x).val
  have hp : Continuous p := continuous_subtypeVal.comp g.continuous
  have hi : Function.Injective p := Subtype.val_injective.comp g.injective
  have hr : range p = J := by
    ext x
    constructor
    · rintro ⟨w, rfl⟩
      exact (g w).property
    · intro hx
      obtain ⟨w, hw⟩ := g.surjective ⟨x, hx⟩
      exact ⟨w, congrArg (fun y : J => y.val) hw⟩
  change IsJordanCurve J
  rw [← hr]
  exact (Homeomorph.refl Circle).isJordanCurve_range hp hi

end Bolza.PaperSkeleton.MetricPants.SixEdgeJordan
