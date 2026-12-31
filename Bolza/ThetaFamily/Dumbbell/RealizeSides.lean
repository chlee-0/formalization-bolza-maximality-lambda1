/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThetaFamily.Dumbbell.RealizeIncidence
public import Bolza.ThetaFamily.Dumbbell.RealizeCutInputs
public import Bolza.ThetaFamily.Dumbbell.RealizeCutPants
public import Bolza.ThetaFamily.Dumbbell.RealizeHexagon

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.ThetaFamily.Dumbbell.RealizeSides

open scoped UpperHalfPlane
open PaperSkeleton.Model PaperSkeleton.Theta
open PaperSkeleton.BersDraft.Incidence
open PaperSkeleton.MetricPants.ActualCollars
open PaperSkeleton.MetricPants.ActualCutInputs
open PaperSkeleton.MetricPants.SeamComplementCover
open HyperbolicPants.Gluing
open ThetaFamily.Dumbbell.Cuffs ThetaFamily.Dumbbell.RealizeIncidence
open ThetaFamily.Dumbbell.RealizeCutInputs ThetaFamily.Dumbbell.RealizeCutPants
open ThetaFamily.Dumbbell.RealizeHexagon
open ThetaFamily.Symmetry.HexagonRelabel

variable {X : GenusTwo} {l : Lengths} {D : PantsDecomposition X l}

private theorem loop_label {A : Collars D} {B : Bool ≃ Bool}
    (hB : ∀ (b e : Bool), tag A (loopIndex b, e) = B b)
    {b e : Bool} {i : Fin 3} (hi : i ≠ 0) (ht : tag A (i, e) = B b) :
    i = loopIndex b := by
  cases b <;> fin_cases i
  · exact (hi rfl).elim
  · rfl
  · exact (Bool.false_ne_true (B.injective (ht.symm.trans (hB true e)))).elim
  · exact (hi rfl).elim
  · exact (Bool.false_ne_true (B.injective ((hB false e).symm.trans ht))).elim
  · rfl

private theorem cyclic_label_ne {a i : Fin 3} (hi : i ≠ 0) :
    cuffLabel a false i ≠ a := by
  fin_cases a <;> fin_cases i <;> first | exact (hi rfl).elim | decide +kernel

private theorem ordered_cut_labels {A : Collars D} {B : Bool ≃ Bool}
    (hm : ∀ i, Mixed A i ↔ i = 0)
    (hB : ∀ (b e : Bool), tag A (loopIndex b, e) = B b)
    (b : Bool) (I : CutInputs D (B b)) (hA : I.A = A) :
    ∃ a : Fin 3, ∀ j, (I.q (cuffLabel a false j)).val.1 = pantsLengthIndex b j := by
  obtain ⟨e, he, heUnique⟩ := separator_sign A hm (B b)
  have hside (q : Adjacent I.A (B b)) : tag A q.val = B b := by
    rw [← hA]
    exact (tag_iff I.A q.val (B b)).mpr q.property
  let c : Adjacent I.A (B b) :=
    ⟨(0, e), (tag_iff I.A (0, e) (B b)).mp (by rwa [hA])⟩
  let a := I.q.symm c
  have ha : I.q a = c := I.q.apply_symm_apply c
  refine ⟨a, fun j => ?_⟩
  by_cases hj : j = 0
  · subst j
    have hzero : cuffLabel a false 0 = a := by simp [cuffLabel]
    rw [hzero, ha]
    rfl
  · let q := I.q (cuffLabel a false j)
    have hq : q.val.1 ≠ 0 := by
      intro hq0
      have hqe : q.val.2 = e := heUnique q.val.2 (by
        rw [← hq0]
        exact hside q)
      have hqc : q = c := Subtype.ext (Prod.ext hq0 hqe)
      exact cyclic_label_ne hj (I.q.injective (hqc.trans ha.symm))
    rw [pantsLengthIndex, if_neg hj]
    exact loop_label hB hq (hside q)

/-- Identify each actual signed cut with the closed model pants. Preserve
the cuff relabeling so the two banks of each loop can be sewn again. -/
theorem ordered_model_cuts (A : Collars D) (hm : ∀ i, Mixed A i ↔ i = 0) :
    ∃ B : Bool ≃ Bool, ∀ b : Bool,
      ∃ (I : CutInputs D (B b)) (a : Fin 3) (P : CutPants I),
        I.A = A ∧
        (∀ j, (I.q (cuffLabel a false j)).val.1 = pantsLengthIndex b j) ∧
        ∀ flip : Bool, ∃ (E : Piece P.G₀.hexagon ≃ᵢ Piece (hexagon l b))
          (F : Pants (hexagon l b) ≃ₜ BaseCut D (B b) I.z) (m : ℍ ≃ᵢ ℍ),
          (∀ p, (E p).val = m p.val) ∧
          (∀ j, m (P.G₀.hexagon.vertex (vertexIndex a false j)) = (hexagon l b).vertex j) ∧
          (∀ j z, m z ∈ (hexagon l b).side j ↔ z ∈ P.G₀.hexagon.side (sideIndex a false j)) ∧
          (∀ c p, F (ThetaFamily.DoubleAtlasBall.pieceInclusion (hexagon l b)
            (ThetaFamily.Symmetry.PantsCongruence.sheet flip c) (E p)) =
            P.equiv (ThetaFamily.DoubleAtlasBall.pieceInclusion P.G₀.hexagon c p)) := by
  obtain ⟨B, hB⟩ := ordered_sides A hm
  refine ⟨B, fun b => ?_⟩
  obtain ⟨I, hA⟩ := exists_cutInputs_with_collars D A (B b)
  obtain ⟨a, ha⟩ := ordered_cut_labels hm hB b I hA
  obtain ⟨P⟩ := exists_cutPants I
  refine ⟨I, a, P, hA, ha, fun flip => ?_⟩
  have hl (i : Fin 3) := (P.length₀ (cuffLabel a false i)).trans
    (congrArg (fun j => l.val j / 2) (ha i))
  obtain ⟨m, E, F, hE, hF, hvertices, hfaces⟩ := model_pants l b P.G₀.hexagon a false flip hl
  refine ⟨E, F.toHomeomorph.symm.trans P.equiv, m, hE, hvertices, hfaces, fun c p => ?_⟩
  rw [← hF c p]
  simp only [Homeomorph.trans_apply]
  exact congrArg P.equiv (F.symm_apply_apply _)

end Bolza.ThetaFamily.Dumbbell.RealizeSides
