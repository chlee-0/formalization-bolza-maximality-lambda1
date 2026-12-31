/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.CutTopologyCollarRegions
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.CutTopologyHalfPatches

open Set Topology Model Geodesics CutTopologyCuffCylinder CutTopologyTruncation
open CutTopologyCollarRegions

variable {X : Surface} {c : Fin 3 → SimpleGeodesic X}

def signedValue (b : Bool) (r : ℝ) : ℝ := if b then r else -r

private def signHomeomorph (b : Bool) : ℝ ≃ₜ ℝ where
  toFun := signedValue b
  invFun := signedValue b
  left_inv r := by cases b <;> simp [signedValue]
  right_inv r := by cases b <;> simp [signedValue]
  continuous_toFun := by
    cases b
    · exact continuous_neg
    · exact continuous_id
  continuous_invFun := by
    cases b
    · exact continuous_neg
    · exact continuous_id

def halfRadius {a : ℝ} (ha : 0 ≤ a) (b : Bool) (r : Ioo a 2) : Radial :=
  ⟨signedValue b r.val, by
    have hr : 0 < r.val := ha.trans_lt r.property.1
    have htop := r.property.2
    cases b
    · change -2 < -r.val ∧ -r.val < 2
      exact ⟨by linarith only [htop], by linarith only [hr]⟩
    · change -2 < r.val ∧ r.val < 2
      exact ⟨by linarith only [hr], htop⟩⟩

private theorem halfRadius_openEmbedding {a : ℝ} (ha : 0 ≤ a) (b : Bool) :
    IsOpenEmbedding (halfRadius ha b) := by
  apply IsOpenEmbedding.of_comp _ (isOpen_Ioo.isOpenEmbedding_subtypeVal :
    IsOpenEmbedding (Subtype.val : Radial → ℝ))
  exact (signHomeomorph b).isOpenEmbedding.comp isOpen_Ioo.isOpenEmbedding_subtypeVal

def halfMap (A : CuffCollars c) {a : ℝ} (ha : 0 ≤ a) (q : Fin 3 × Bool)
    (p : Ioo a 2 × UnitAddCircle) : X.carrier :=
  ambientChart A q.1 (halfRadius ha q.2 p.1, p.2)

theorem halfMap_openEmbedding (A : CuffCollars c) {a : ℝ} (ha : 0 ≤ a) (q : Fin 3 × Bool) :
    IsOpenEmbedding (halfMap A ha q) :=
  (ambientChart_openEmbedding A q.1).comp ((halfRadius_openEmbedding ha q.2).prodMap IsOpenEmbedding.id)

private theorem halfRadius_abs {a : ℝ} (ha : 0 ≤ a) (b : Bool) (r : Ioo a 2) :
    |(halfRadius ha b r).val| = r.val := by
  have hr := abs_of_pos (ha.trans_lt r.property.1)
  cases b
  · change |-r.val| = r.val
    rwa [abs_neg]
  · exact hr

theorem halfMap_mem_clearAt (A : CuffCollars c) {a d : ℝ} (ha : 0 ≤ a) (q : Fin 3 × Bool)
    (p : Ioo a 2 × UnitAddCircle) : halfMap A ha q p ∈ clearAt A d ↔ d < p.1.val := by
  rw [halfMap, chart_mem_clearAt_iff, halfRadius_abs]

theorem halfMap_exists (A : CuffCollars c) {a : ℝ} (ha : 0 ≤ a) (i : Fin 3)
    (u : Radial × UnitAddCircle) (hu : a < |u.1.val|) :
    ∃ (b : Bool) (p : Ioo a 2 × UnitAddCircle), halfMap A ha (i, b) p = ambientChart A i u := by
  by_cases hsign : 0 ≤ u.1.val
  · rw [abs_of_nonneg hsign] at hu
    exact ⟨true, (⟨u.1.val, hu, u.1.property.2⟩, u.2), rfl⟩
  · rw [abs_of_neg (lt_of_not_ge hsign)] at hu
    let r : Ioo a 2 := ⟨-u.1.val, hu, by linarith [u.1.property.1]⟩
    refine ⟨false, (r, u.2), congrArg (ambientChart A i) (Prod.ext (Subtype.ext ?_) rfl)⟩
    exact neg_neg _

theorem halfMap_label_eq (A : CuffCollars c) {a : ℝ} (ha : 0 ≤ a) {q q' : Fin 3 × Bool}
    {p p' : Ioo a 2 × UnitAddCircle} (he : halfMap A ha q p = halfMap A ha q' p') : q = q' := by
  obtain ⟨i, b⟩ := q
  obtain ⟨j, d⟩ := q'
  by_cases hij : i = j
  · subst j
    have hc : ambientChart A i (halfRadius ha b p.1, p.2) =
        ambientChart A i (halfRadius ha d p'.1, p'.2) := he
    have hn := (ambientChart_openEmbedding A i).injective hc
    have hr : signedValue b p.1.val = signedValue d p'.1.val :=
      congrArg (fun u : Radial × UnitAddCircle => u.1.val) hn
    have hp : 0 < p.1.val := ha.trans_lt p.1.property.1
    have hp' : 0 < p'.1.val := ha.trans_lt p'.1.property.1
    suffices b = d from Prod.ext rfl this
    cases b <;> cases d
    · rfl
    · change -p.1.val = p'.1.val at hr
      linarith only [hr, hp, hp']
    · change p.1.val = -p'.1.val at hr
      linarith only [hr, hp, hp']
    · rfl
  · have hi : halfMap A ha (i, b) p ∈ A.tube i := (A.chart i _).property
    have hj : halfMap A ha (j, d) p' ∈ A.tube j := (A.chart j _).property
    exact False.elim (Set.disjoint_left.mp (A.disjointTube hij) hi (he.symm ▸ hj))

end Bolza.PaperSkeleton.BersDraft.CutTopologyHalfPatches
