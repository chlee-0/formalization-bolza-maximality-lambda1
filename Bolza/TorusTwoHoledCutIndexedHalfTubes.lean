/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.TorusTwoHoledCutIndexedBands
public import Bolza.PaperSkeleton.BersDraft.CutTopologyHalfPatches
import all Bolza.PaperSkeleton.BersDraft.CutTopologyHalfPatches
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.TorusTwoHoledCutIndexedHalfTubes

open Set Topology PaperSkeleton.Model PaperSkeleton.Geodesics
open PaperSkeleton.BersDraft.CutTopologyCuffCylinder (Radial)
open PaperSkeleton.BersDraft.CutTopologyTruncation (signedRadius)
open PaperSkeleton.BersDraft.CutTopologyHalfPatches
  (signedValue halfRadius halfRadius_openEmbedding halfRadius_abs)
open TorusTwoHoledCutIndexedCore TorusTwoHoledCutIndexedBands

variable {X : Surface} {n : ℕ} {c : Fin n → SimpleGeodesic X}

def halfMap (A : Collars c) {a : ℝ} (ha : 0 ≤ a) (q : Fin n × Bool)
    (p : Ioo a 2 × UnitAddCircle) : X.carrier :=
  ambientChart A q.1 (halfRadius ha q.2 p.1, p.2)

theorem halfMap_openEmbedding (A : Collars c) {a : ℝ} (ha : 0 ≤ a) (q : Fin n × Bool) :
    IsOpenEmbedding (halfMap A ha q) :=
  (ambientChart_openEmbedding A q.1).comp ((halfRadius_openEmbedding ha q.2).prodMap IsOpenEmbedding.id)

theorem halfMap_mem_clearAt (A : Collars c) {a d : ℝ} (ha : 0 ≤ a) (q : Fin n × Bool)
    (p : Ioo a 2 × UnitAddCircle) : halfMap A ha q p ∈ clearAt A d ↔ d < p.1.val := by
  rw [halfMap, chart_mem_clearAt_iff, halfRadius_abs]

theorem halfMap_exists (A : Collars c) {a : ℝ} (ha : 0 ≤ a) (i : Fin n)
    (u : Radial × UnitAddCircle) (hu : a < |u.1.val|) :
    ∃ (b : Bool) (p : Ioo a 2 × UnitAddCircle), halfMap A ha (i, b) p = ambientChart A i u := by
  by_cases hsign : 0 ≤ u.1.val
  · rw [abs_of_nonneg hsign] at hu
    exact ⟨true, (⟨u.1.val, hu, u.1.property.2⟩, u.2), rfl⟩
  · rw [abs_of_neg (lt_of_not_ge hsign)] at hu
    let r : Ioo a 2 := ⟨-u.1.val, hu, by linarith [u.1.property.1]⟩
    refine ⟨false, (r, u.2), congrArg (ambientChart A i) (Prod.ext (Subtype.ext ?_) rfl)⟩
    exact neg_neg _

theorem halfMap_label_eq (A : Collars c) {a : ℝ} (ha : 0 ≤ a) {q q' : Fin n × Bool}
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

/-- Both levels of a bank are approached from within their signed open half-tube. -/
theorem signed_boundary_mem_closure (A : Collars c) {a : ℝ} (ha : 0 ≤ a) (ha₂ : a < 2)
    (q : Fin n × Bool) (θ : UnitAddCircle) (r : Radial)
    (hr : r.val = signedValue q.2 a) :
    ambientChart A q.1 (r, θ) ∈ closure (range (halfMap A ha q)) := by
  let g : Radial → Radial := fun s => ⟨signedValue q.2 s.val, by
    have hs := s.property
    cases q.2
    · change -2 < -s.val ∧ -s.val < 2
      constructor <;> linarith only [hs.1, hs.2]
    · exact hs⟩
  have hg' : Continuous (fun s : Radial => signedValue q.2 s.val) := by
    cases q.2
    · exact continuous_subtypeVal.neg
    · exact continuous_subtypeVal
  have hg : Continuous g := hg'.subtype_mk _
  let u : Radial × UnitAddCircle := (⟨a, ⟨by linarith only [ha], ha₂⟩⟩, θ)
  let V : Set (Radial × UnitAddCircle) := {s | a < s.1.val}
  let j : Radial × UnitAddCircle → ℝ × UnitAddCircle := fun s => (s.1.val, s.2)
  have hj : IsOpenEmbedding j := isOpen_Ioo.isOpenEmbedding_subtypeVal.prodMap IsOpenEmbedding.id
  have hV : V = j ⁻¹' (Ioo a 2 ×ˢ (univ : Set UnitAddCircle)) := by
    ext s
    exact ⟨fun hs => ⟨⟨hs, s.1.property.2⟩, mem_univ _⟩, fun hs => hs.1.1⟩
  have hu : u ∈ closure V := by
    rw [hV, ← hj.isOpenMap.preimage_closure_eq_closure_preimage hj.continuous,
      closure_prod_eq, closure_Ioo ha₂.ne, closure_univ]
    exact ⟨⟨le_rfl, ha₂.le⟩, mem_univ _⟩
  let F : Radial × UnitAddCircle → X.carrier := fun p => ambientChart A q.1 (g p.1, p.2)
  have hF : Continuous F :=
    (ambientChart_openEmbedding A q.1).continuous.comp ((hg.comp continuous_fst).prodMk continuous_snd)
  have hsub : F '' V ⊆ range (halfMap A ha q) := by
    rintro _ ⟨s, hs, rfl⟩
    exact ⟨(⟨s.1.val, hs, s.1.property.2⟩, s.2), rfl⟩
  have hpt : F u = ambientChart A q.1 (r, θ) :=
    congrArg (ambientChart A q.1) (Prod.ext (Subtype.ext hr.symm) rfl)
  rw [← hpt]
  exact closure_mono hsub (image_closure_subset_closure_image hF ⟨u, hu, rfl⟩)

theorem center_mem_half_closure (A : Collars c) (q : Fin n × Bool) (θ : UnitAddCircle) :
    ambientChart A q.1 (PaperSkeleton.BersDraft.CutTopologyCuffCylinder.center, θ) ∈
      closure (range (halfMap A (le_rfl : (0 : ℝ) ≤ 0) q)) :=
  signed_boundary_mem_closure A le_rfl (by norm_num) q θ
    PaperSkeleton.BersDraft.CutTopologyCuffCylinder.center
    (by cases q.2 <;> norm_num [PaperSkeleton.BersDraft.CutTopologyCuffCylinder.center, signedValue])

theorem bank_mem_inner_half_closure (A : Collars c) (q : Fin n × Bool) (θ : UnitAddCircle) :
    ambientChart A q.1 (signedRadius q.2, θ) ∈ closure (range (halfMap A zero_le_one q)) :=
  signed_boundary_mem_closure A zero_le_one (by norm_num) q θ (signedRadius q.2)
    (by cases q.2 <;> norm_num [signedRadius, signedValue])

end Bolza.TorusTwoHoledCutIndexedHalfTubes
