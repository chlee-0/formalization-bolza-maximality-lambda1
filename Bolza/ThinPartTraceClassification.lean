/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThinPartConjugatedAction
public import Mathlib.Analysis.Complex.UpperHalfPlane.FixedPoints

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Bolza.ThinPartTraceClassification
open scoped UpperHalfPlane MatrixGroups
open ThinPartUniformizingAction ThinPartHyperbolicNormalForm ThinPartAmbientCharts

/-- The actual native action of an elliptic SL2 matrix has a fixed point. -/
theorem elliptic_fixed (g : SL(2,ℝ)) (ht : |trace g| < 2) :
    ∃ z : ℍ, nativeSL2 g z = z := by
  let G := Matrix.SpecialLinearGroup.mapGL ℝ g
  have he : G.IsElliptic := by
    change (g : Matrix (Fin 2) (Fin 2) ℝ).discr < 0
    rw [Matrix.discr_fin_two,g.det_coe,← trace_eq]
    obtain ⟨hl,hu⟩ := abs_lt.mp ht
    nlinarith
  have hp : 0 < G.val.det := by
    change 0 < (g : Matrix (Fin 2) (Fin 2) ℝ).det
    rw [g.det_coe]
    norm_num
  refine ⟨UpperHalfPlane.fixedPt G he,?_⟩
  change G • UpperHalfPlane.fixedPt G he = UpperHalfPlane.fixedPt G he
  exact (UpperHalfPlane.gl_smul_eq_self_iff_eq_fixedPt hp he).mpr rfl

/-- Freeness of the actual native image excludes elliptic nonidentity actions. -/
theorem trace_ge_of_localDisjoint (Λ : Subgroup SL(2,ℝ))
    (h : LocalDisjoint (nativeGroup Λ)) (g : SL(2,ℝ)) (hg : g ∈ Λ)
    (hne : nativeSL2 g ≠ 1) : 2 ≤ |trace g| := by
  by_contra hn
  obtain ⟨z,hz⟩ := elliptic_fixed g (lt_of_not_ge hn)
  have he := localDisjoint_free (nativeGroup Λ) h ⟨nativeSL2 g,⟨g,hg,rfl⟩⟩ z hz
  exact hne (congrArg Subtype.val he)

/-- The standard discrete torsion-free source action supplies this trace restriction. -/
theorem nontrivial_trace_ge (Λ : Subgroup SL(2,ℝ))
    [DiscreteTopology Λ] [IsMulTorsionFree Λ]
    (g : SL(2,ℝ)) (hg : g ∈ Λ) (hne : g ≠ 1) : 2 ≤ |trace g| := by
  apply trace_ge_of_localDisjoint Λ (nativeGroup_localDisjoint Λ) g hg
  intro he
  have hk : (⟨g,hg⟩ : Λ) = 1 := nativeGroup_injective Λ (by simpa using he)
  exact hne (congrArg Subtype.val hk)

/-- A literal elliptic matrix tests actual fixed-point existence. -/
theorem genuine_elliptic : ∃ z : ℍ, nativeSL2 rotation z = z :=
  elliptic_fixed rotation (by norm_num [trace,rotation])

/-- Literal parabolic boundary data: trace alone cannot turn the weak bound strict. -/
def parabolicMatrix : SL(2,ℝ) := ⟨!![1,1;0,1],by norm_num⟩

theorem parabolic_trace : trace parabolicMatrix = 2 := by
  norm_num [trace,parabolicMatrix]

theorem parabolic_no_fixed (z : ℍ) : nativeSL2 parabolicMatrix z ≠ z := by
  intro he
  have hc := congrArg (fun u : ℍ => (u : ℂ).re) he
  change (((parabolicMatrix • z : ℍ) : ℂ).re) = (z : ℂ).re at hc
  simp [UpperHalfPlane.coe_specialLinearGroup_apply,parabolicMatrix] at hc

end Bolza.ThinPartTraceClassification
