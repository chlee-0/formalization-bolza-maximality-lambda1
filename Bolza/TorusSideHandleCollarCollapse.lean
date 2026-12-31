/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.TorusSideHandleRadialCollapse
public import Bolza.TorusTwoHoledCutIndexedBands
import Mathlib.Topology.ContinuousOn
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.TorusSideHandleCollarCollapse

open Set Topology PaperSkeleton.Model PaperSkeleton.Geodesics
open PaperSkeleton.BersDraft.CutTopologyCuffCylinder (Radial)
open TorusTwoHoledCutIndexedCore TorusTwoHoledCutIndexedBands TorusSideHandleRadialCollapse

variable {X : Surface} {n : ℕ} {c : Fin n → SimpleGeodesic X}

private def collapseChart (A : Collars c) (i : Fin n) : C(A.tube i, X.carrier) := by
  let H (p : Radial × UnitAddCircle) : Radial × UnitAddCircle := (collapseRadius p.1, p.2)
  have hH : Continuous H := (collapseRadius.continuous.comp continuous_fst).prodMk continuous_snd
  exact ⟨fun z => ambientChart A i (H ((A.chart i).symm z)),
    (ambientChart_openEmbedding A i).continuous.comp (hH.comp (A.chart i).symm.continuous)⟩

/-- The closed inverse formulas on all collars paste to a continuous
surface map. On the exterior patch the map is the identity. -/
theorem exists_collarCollapse (A : Collars c) :
    ∃ F : C(X.carrier, X.carrier),
      (∀ (i : Fin n) (u : Radial × UnitAddCircle),
        F (ambientChart A i u) = ambientChart A i (collapseRadius u.1, u.2)) ∧
      ∀ z ∈ clearAt A (3 / 2), F z = z := by
  classical
  let f (x : X.carrier) : X.carrier :=
    if h : ∃ i : Fin n, x ∈ A.tube i then collapseChart A h.choose ⟨x, h.choose_spec⟩ else x
  have hTube (i : Fin n) (x : X.carrier) (hx : x ∈ A.tube i) :
      f x = collapseChart A i ⟨x, hx⟩ := by
    have h : ∃ j : Fin n, x ∈ A.tube j := ⟨i, hx⟩
    have he : h.choose = i := by
      by_contra hn
      exact (Set.disjoint_left.mp (A.disjointTube hn)) h.choose_spec hx
    dsimp only [f]
    rw [dif_pos h]
    subst i
    rfl
  have hFar (x : X.carrier) (hx : x ∈ clearAt A (3 / 2)) : f x = x := by
    by_cases h : ∃ i : Fin n, x ∈ A.tube i
    · obtain ⟨i, hi⟩ := h
      let p := (A.chart i).symm ⟨x, hi⟩
      have hp : ambientChart A i p = x :=
        congrArg (fun z : A.tube i => z.val) ((A.chart i).apply_symm_apply ⟨x, hi⟩)
      have hr := (chart_mem_clearAt_iff A (3 / 2) i p).mp (hp.symm ▸ hx)
      rw [hTube i x hi]
      change ambientChart A i (collapseRadius p.1, p.2) = x
      rw [collapseRadius_fixed p.1 hr.le]
      exact hp
    · exact dif_neg h
  let U : Option (Fin n) → Set X.carrier
    | none => clearAt A (3 / 2)
    | some i => A.tube i
  have hU : (⋃ i, U i) = univ := by
    apply eq_univ_of_forall
    intro x
    by_cases h : ∃ i : Fin n, x ∈ A.tube i
    · obtain ⟨i, hi⟩ := h
      exact mem_iUnion.mpr ⟨some i, hi⟩
    · refine mem_iUnion.mpr ⟨none, ?_⟩
      change x ∉ ⋃ i, bandAt A (3 / 2) i
      intro hx
      obtain ⟨i, u, _, he⟩ := mem_iUnion.mp hx
      exact h ⟨i, he ▸ (A.chart i u).property⟩
  have ho (i : Option (Fin n)) : IsOpen (U i) := by
    cases i with
    | none => exact clearAt_open A (by norm_num)
    | some j => exact A.openTube j
  have hc (i : Option (Fin n)) : ContinuousOn f (U i) := by
    cases i with
    | none => exact continuousOn_id.congr (fun _ hx => hFar _ hx)
    | some j =>
      change ContinuousOn f (A.tube j)
      apply continuousOn_iff_continuous_restrict.mpr
      exact (collapseChart A j).continuous.congr (fun t => (hTube j t.val t.property).symm)
  refine ⟨⟨f, continuous_of_continuousOn_iUnion_of_isOpen hc ho hU⟩, ?_, hFar⟩
  intro i u
  change f (A.chart i u).val = _
  refine (hTube i (A.chart i u).val (A.chart i u).property).trans ?_
  change ambientChart A i (collapseRadius ((A.chart i).symm (A.chart i u)).1,
    ((A.chart i).symm (A.chart i u)).2) = ambientChart A i (collapseRadius u.1, u.2)
  rw [Homeomorph.symm_apply_apply]

end Bolza.TorusSideHandleCollarCollapse
