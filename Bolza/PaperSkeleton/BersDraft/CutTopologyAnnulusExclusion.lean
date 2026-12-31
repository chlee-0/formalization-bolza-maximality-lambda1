/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.CutTopologyCuffSlide
public import Bolza.PaperSkeleton.BersDraft.CutTopologyAnnulusHomotopy
public import Bolza.PaperSkeleton.BersDraft.CutTopologySelfGluing
import Bolza.PaperSkeleton.BersDraft.CutTopologyClasses
import Mathlib.SetTheory.Cardinal.Finite

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.CutTopologyAnnulusExclusion

open Set Topology Model Geodesics ClosedGeodesicsHomotopy
open CutTopologyCuffCylinder CutTopologyTruncation CutTopologyCutCore CutTopologyCuffSlide
open CutTopologyAnnulusHomotopy CutTopologySelfGluing CutTopologyClasses

variable {X : Surface} {c : Fin 3 → SimpleGeodesic X} {A : CuffCollars c}

/-- A compact cylinder chart matching its two ends with the signed boundaries. -/
def AnnulusModel (C : CutCore A) (k : Fin C.count) : Prop :=
  ∃ (q q' : {q : Fin 3 × Bool // C.incident q = k}),
    q ≠ q' ∧ ∃ e : (unitInterval × UnitAddCircle) ≃ₜ C.piece k,
    range (fun θ : UnitAddCircle => (e (0, θ)).val) = boundary A q.val ∧
    range (fun θ : UnitAddCircle => (e (1, θ)).val) = boundary A q'.val

private theorem boundaryPath_mem_piece (C : CutCore A) (k : Fin C.count)
    (q : Fin 3 × Bool) (hq : C.incident q = k) (t : unitInterval) :
    boundaryPath A q t ∈ C.piece k := by
  have hsub := C.boundary_subset_piece q
  rw [hq] at hsub
  exact hsub (mem_range_self (angle A q.1 t))

private def boundaryInto (C : CutCore A) (k : Fin C.count)
    (q : Fin 3 × Bool) (hq : C.incident q = k) : C(unitInterval, C.piece k) :=
  ⟨fun t => ⟨boundaryPath A q t, boundaryPath_mem_piece C k q hq t⟩,
    (boundaryPath A q).continuous.subtype_mk _⟩

private theorem end_coordinates (C : CutCore A) (k : Fin C.count)
    (e : (unitInterval × UnitAddCircle) ≃ₜ C.piece k) (r : unitInterval)
    (q : {q : Fin 3 × Bool // C.incident q = k})
    (hr : range (fun θ : UnitAddCircle => (e (r, θ)).val) = boundary A q.val) :
    ∃ a : C(unitInterval, UnitAddCircle), a 1 = a 0 ∧ InjOn a {t | (t : ℝ) < 1} ∧
      ∀ t, (e (r, a t)).val = boundaryPath A q.val t := by
  let f := boundaryInto C k q.val q.property
  let a : C(unitInterval, UnitAddCircle) := ⟨fun t => (e.symm (f t)).2,
    continuous_snd.comp (e.symm.continuous.comp f.continuous)⟩
  have hclose : f 1 = f 0 := Subtype.ext
    ((boundaryPath A q.val).target.trans (boundaryPath A q.val).source.symm)
  have he (t : unitInterval) : (e (r, a t)).val = boundaryPath A q.val t := by
    have ht : boundaryPath A q.val t ∈ range (fun θ : UnitAddCircle => (e (r, θ)).val) :=
      hr.symm ▸ mem_range_self (angle A q.val.1 t)
    obtain ⟨θ, hθ⟩ := ht
    have hft : f t = e (r, θ) := Subtype.ext hθ.symm
    have ha : a t = θ := by
      change (e.symm (f t)).2 = θ
      rw [hft, Homeomorph.symm_apply_apply]
    rw [ha]
    exact hθ
  have hac := congrArg (fun u : C.piece k => (e.symm u).2) hclose
  refine ⟨a, hac, ?_, he⟩
  intro s hs t ht h
  exact boundaryPath_simple A q.val hs ht
    ((he s).symm.trans ((congrArg (fun θ => (e (r, θ)).val) h).trans (he t)))

private theorem reverse_freeHomotopic {x y : X.carrier} (p : Path x x) (q : Path y y)
    (h : FreeHomotopic X p q) : FreeHomotopic X p.symm q.symm := by
  obtain ⟨H⟩ := h
  refine ⟨{
    toFun := fun w => H (w.1, unitInterval.symm w.2)
    continuous_toFun := H.continuous.comp
      (continuous_fst.prodMk (unitInterval.continuous_symm.comp continuous_snd))
    map_zero_left := fun t => H.apply_zero (unitInterval.symm t)
    map_one_left := fun t => H.apply_one (unitInterval.symm t)
    prop' := fun s => ?_ }⟩
  change H (s, unitInterval.symm 1) = H (s, unitInterval.symm 0)
  rw [unitInterval.symm_one, unitInterval.symm_zero]
  exact (H.prop' s).symm

private theorem model_cuffs_unoriented (C : CutCore A) (k : Fin C.count)
    (q q' : {q : Fin 3 × Bool // C.incident q = k})
    (e : (unitInterval × UnitAddCircle) ≃ₜ C.piece k)
    (h₀ : range (fun θ : UnitAddCircle => (e (0, θ)).val) = boundary A q.val)
    (h₁ : range (fun θ : UnitAddCircle => (e (1, θ)).val) = boundary A q'.val) :
    FreeHomotopic X (c q.val.1).path (c q'.val.1).path ∨
      FreeHomotopic X (c q.val.1).path (c q'.val.1).path.symm := by
  obtain ⟨a, hac, ha, hap⟩ := end_coordinates C k e 0 q h₀
  obtain ⟨b, hbc, hb, hbp⟩ := end_coordinates C k e 1 q' h₁
  let F : C(unitInterval × UnitAddCircle, X.carrier) :=
    ⟨fun u => (e u).val, continuous_subtypeVal.comp e.continuous⟩
  have hs := cuff_freeHomotopic_boundaryPath A q.val
  have ht := cuff_freeHomotopic_boundaryPath A q'.val
  rcases annulus_unoriented (boundaryPath A q.val) (boundaryPath A q'.val) F a b
    hac hbc ha hb hap hbp with h | h
  · exact Or.inl (hs.trans (h.trans ht.symm))
  · exact Or.inr (hs.trans (h.trans (reverse_freeHomotopic _ _ ht).symm))

private theorem only_cuff_of_same_label (C : CutCore A) (k : Fin C.count)
    (hb : C.boundaryCount k = 2) (q q' : {q : Fin 3 × Bool // C.incident q = k})
    (hne : q ≠ q') (hi : q.val.1 = q'.val.1) :
    ∀ s : Fin 3 × Bool, C.incident s = k ↔ s.1 = q.val.1 := by
  have hne' : q.val ≠ q'.val := fun h => hne (Subtype.ext h)
  have hsecond : q.val.2 ≠ q'.val.2 := fun h => hne' (Prod.ext hi h)
  have hcard : Nat.card {s : Fin 3 × Bool // C.incident s = k} = 2 := hb
  obtain ⟨u, hu, hunique⟩ := (Nat.card_eq_two_iff' q).mp hcard
  have hq'u : q' = u := hunique q' hne.symm
  intro s
  constructor
  · intro hs
    let t : {s : Fin 3 × Bool // C.incident s = k} := ⟨s, hs⟩
    let cuff : {s : Fin 3 × Bool // C.incident s = k} → Fin 3 := fun z => z.val.1
    by_cases ht : t = q
    · have hlabel := congrArg cuff ht
      exact hlabel
    · have hq't : t = q' := (hunique t ht).trans hq'u.symm
      have hlabel := congrArg cuff hq't
      exact hlabel.trans hi.symm
  · intro hs
    by_cases ht : s.2 = q.val.2
    · have he : s = q.val := Prod.ext hs ht
      exact he.symm ▸ q.property
    · have hb' : s.2 = q'.val.2 := by
        suffices ∀ a b d : Bool, a ≠ b → d ≠ b → a = d from this s.2 q.val.2 q'.val.2 ht hsecond.symm
        intro a b d
        cases a <;> cases b <;> cases d <;> simp
      have he : s = q'.val := Prod.ext (hs.trans hi) hb'
      exact he.symm ▸ q'.property

/-- Both assignments of the two annular ends are impossible. -/
theorem core_not_annulus (C : CutCore A) (k : Fin C.count) (hb : C.boundaryCount k = 2)
    (hd : Pairwise (fun i j => Disjoint (range (c i).path) (range (c j).path))) :
    ¬ AnnulusModel C k := by
  rintro ⟨q, q', hne, e, h₀, h₁⟩
  by_cases hi : q.val.1 = q'.val.1
  · exact no_isolated_self_gluing C k q.val.1 (only_cuff_of_same_label C k hb q q' hne hi)
  · exact not_unorientedFreeHomotopic_of_disjoint _ _ (hd hi)
      (model_cuffs_unoriented C k q q' e h₀ h₁)

end Bolza.PaperSkeleton.BersDraft.CutTopologyAnnulusExclusion
