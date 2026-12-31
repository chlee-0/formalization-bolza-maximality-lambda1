/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.SpectralTrace.SigmaCapClasses
import Bolza.SpectralTrace.SigmaEllipticUnfoldCentralizer
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.GroupTheory.GroupAction.Basic
import Mathlib.Tactic.FinCases
import TauCeti.Analysis.Complex.UpperHalfPlane.Stabilizer

/-! Each indexed power labels a distinct elliptic conjugacy class. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.SpectralTrace.SigmaEllipticUnfoldTags

open scoped UpperHalfPlane BigOperators MatrixGroups
open BolzaTriangleGeometryMirrors (polygon)
open BolzaTriangleGeometryNormalizer (orientedGroup)
open BolzaTriangleGeometryStabilizers (native native_move)
open SigmaCapClasses (ellipticTags)
open SigmaCapClassesElliptic
open SigmaEllipticUnfoldCentralizer (projective_stabilizer_card)
open ThinPartAmbientCharts (action)

local instance orientedAction : MulAction orientedGroup ℍ := action orientedGroup

private theorem pow_fixes (i : Fin 3) (n : ℕ) :
    coneRotation i ^ n • conePoint i = conePoint i := by
  induction n with
  | zero => rw [pow_zero, one_smul]
  | succ n ih => rw [pow_succ, mul_smul, coneRotation_fixes, ih]

private theorem eq_conePoint_of_fixed (i : Fin 3) (n : ℕ) (hn : 1 ≤ n)
    (hn' : n < coneOrder i) {w : ℍ} (hw : coneRotation i ^ n • w = w) : w = conePoint i := by
  obtain ⟨r, hr⟩ := native.surjective (coneRotation i ^ n)
  have hmove (z : ℍ) : coneRotation i ^ n • z = r • z := by
    rw [← hr]
    change (native r : ℍ ≃ᵢ ℍ) z = r • z
    exact native_move r z
  have hp : (r : PSL(2, ℝ)) • conePoint i = conePoint i := by
    change r • conePoint i = conePoint i
    exact (hmove (conePoint i)).symm.trans (pow_fixes i n)
  have hq : (r : PSL(2, ℝ)) • w = w := by
    change r • w = w
    exact (hmove w).symm.trans hw
  by_contra h
  have h1 : (r : PSL(2, ℝ)) = 1 :=
    Matrix.ProjectiveSpecialLinearGroup.eq_one_of_smul_eq_self_of_smul_eq_self hp hq h
  have hne := ellipticReps_ne_one
    (mem_ellipticReps.mpr ⟨i, n, hn, hn', rfl⟩)
  exact hne (hr.symm.trans ((congrArg native (Subtype.ext h1 : r = 1)).trans (map_one native)))

private theorem coneOrder_injective (i j : Fin 3) : coneOrder i = coneOrder j → i = j := by
  fin_cases i <;> fin_cases j <;> decide +kernel

private theorem eq_vertex_index {i j : Fin 3} {a : orientedGroup}
    (h : a • conePoint i = conePoint j) : i = j := by
  obtain ⟨g, rfl⟩ := native.surjective a
  have ha : (native g : ℍ ≃ᵢ ℍ) (conePoint i) = conePoint j := h
  have hg : conePoint j = g • conePoint i := ha.symm.trans (native_move g _)
  have hc := Nat.card_congr (MulAction.stabilizerEquivStabilizer hg).toEquiv
  rw [projective_stabilizer_card i, projective_stabilizer_card j] at hc
  exact coneOrder_injective i j hc

private theorem rotationClass_injective {i j : Fin 3} {n m : ℕ}
    (hn : 1 ≤ n) (hn' : n < coneOrder i) (hm : 1 ≤ m) (hm' : m < coneOrder j)
    (h : ConjClasses.mk (coneRotation i ^ n) = ConjClasses.mk (coneRotation j ^ m)) :
    i = j ∧ n = m := by
  obtain ⟨a, ha⟩ := isConj_iff.mp (ConjClasses.mk_eq_mk_iff_isConj.mp h)
  have hfix : coneRotation j ^ m • (a • conePoint i) = a • conePoint i := by
    rw [← ha, mul_smul, mul_smul, inv_smul_smul, pow_fixes]
  have hap := eq_conePoint_of_fixed j m hm hm' hfix
  have hij := eq_vertex_index hap
  subst j
  have hcomm := (elliptic_centralizer i n hn hn' a).mpr hap
  have he : coneRotation i ^ n = coneRotation i ^ m := by
    calc
      _ = (coneRotation i ^ n * a) * a⁻¹ := by rw [mul_inv_cancel_right]
      _ = _ := by rw [← hcomm.eq, ha]
  have hn'' : n ∈ Set.Iio (orderOf (coneRotation i)) := by
    rwa [Set.mem_Iio, order_coneRotation]
  have hm'' : m ∈ Set.Iio (orderOf (coneRotation i)) := by
    rwa [Set.mem_Iio, order_coneRotation]
  exact ⟨rfl, pow_injOn_Iio_orderOf hn'' hm'' he⟩

private def indices : Finset (Σ _ : Fin 3, ℕ) :=
  Finset.univ.sigma (fun i => Finset.Ico 1 (coneOrder i))

private theorem mem_indices (p : Σ _ : Fin 3, ℕ) :
    p ∈ indices ↔ 1 ≤ p.2 ∧ p.2 < coneOrder p.1 := by
  simp only [indices, Finset.mem_sigma, Finset.mem_univ, true_and, Finset.mem_Ico]

private def tag (p : Σ _ : Fin 3, ℕ) : ConjClasses orientedGroup :=
  ConjClasses.mk (coneRotation p.1 ^ p.2)

private theorem tag_injOn : Set.InjOn tag (↑indices : Set (Σ _ : Fin 3, ℕ)) := by
  rintro ⟨i, n⟩ hp ⟨j, m⟩ hq h
  have hn := (mem_indices ⟨i, n⟩).mp hp
  have hm := (mem_indices ⟨j, m⟩).mp hq
  obtain ⟨rfl, rfl⟩ := rotationClass_injective hn.1 hn.2 hm.1 hm.2 h
  rfl

private theorem mem_tags (c : ConjClasses orientedGroup) :
    c ∈ ellipticTags ↔ ∃ r ∈ ellipticReps, ConjClasses.mk r = c := by
  unfold ellipticTags
  exact @Finset.mem_image _ _ SigmaCapClasses.conjClassDecidable ConjClasses.mk ellipticReps c

private theorem tag_mem {p : Σ _ : Fin 3, ℕ} (hp : p ∈ indices) : tag p ∈ ellipticTags := by
  obtain ⟨hn, hn'⟩ := (mem_indices p).mp hp
  exact (mem_tags (tag p)).mpr ⟨coneRotation p.1 ^ p.2,
    mem_ellipticReps.mpr ⟨p.1, p.2, hn, hn', rfl⟩, rfl⟩

private theorem exists_index_of_mem_tags {c : ConjClasses orientedGroup} (hc : c ∈ ellipticTags) :
    ∃ (p : Σ _ : Fin 3, ℕ) (_ : p ∈ indices), tag p = c := by
  obtain ⟨r, hr, he⟩ := (mem_tags c).mp hc
  obtain ⟨i, n, hn, hn', rfl⟩ := mem_ellipticReps.mp hr
  exact ⟨⟨i, n⟩, (mem_indices ⟨i, n⟩).mpr ⟨hn, hn'⟩, he⟩

/-- Sum the elliptic tags once each, ordered by cone vertex and nonidentity power. -/
theorem ellipticTags_sum (φ : ConjClasses orientedGroup → ℂ) :
    ∑ c ∈ ellipticTags, φ c =
      ∑ i : Fin 3, ∑ n ∈ Finset.Ico 1 (coneOrder i), φ (ConjClasses.mk (coneRotation i ^ n)) := by
  calc
    _ = ∑ p ∈ indices, φ (tag p) := by
      symm
      exact Finset.sum_bij (fun p _ => tag p) (fun _ hp => tag_mem hp)
        (fun _ hp _ hq he => tag_injOn hp hq he)
        (fun _ hc => exists_index_of_mem_tags hc) (fun _ _ => rfl)
    _ = _ := Finset.sum_sigma _ _ _

end Bolza.SpectralTrace.SigmaEllipticUnfoldTags
