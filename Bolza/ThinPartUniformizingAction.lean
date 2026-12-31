/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThinPartAmbientCentering
public import Mathlib.Analysis.Complex.UpperHalfPlane.ProperAction
public import Mathlib.GroupTheory.OrderOfElement

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Bolza.ThinPartUniformizingAction
open Topology MeasureTheory Set
open scoped UpperHalfPlane ContDiff Manifold MatrixGroups
open ThinPartEmbeddedCollar ThinPartAmbientCharts
local notation "C" => 𝓘(ℝ, ℂ)

/-- Proper discontinuity gives finite stabilizers; torsion freeness removes them. -/
theorem fixed_eq_one {G : Type*} [Group G] [MulAction G ℍ]
    [ProperlyDiscontinuousSMul G ℍ] [IsMulTorsionFree G]
    (g : G) (z : ℍ) (hz : g • z = z) : g = 1 := by
  let S := MulAction.stabilizer G z
  letI : Finite S := (ProperlyDiscontinuousSMul.finite_stabilizer (Γ := G) z).to_subtype
  have hf := isOfFinOrder_of_finite (⟨g,hz⟩ : S)
  exact (S.subtype.isOfFinOrder hf).eq_one'

/-- A standard free proper action supplies the project's literal neighborhood input. -/
theorem localDisjoint_of_proper (Γ : Subgroup (ℍ ≃ᵢ ℍ))
    (hp : letI : MulAction Γ ℍ := action Γ; ProperlyDiscontinuousSMul Γ ℍ)
    [IsMulTorsionFree Γ] : LocalDisjoint Γ := by
  letI : MulAction Γ ℍ := action Γ
  letI : ProperlyDiscontinuousSMul Γ ℍ := hp
  letI : ContinuousConstSMul Γ ℍ := ⟨fun g => (g : ℍ ≃ᵢ ℍ).continuous⟩
  intro z
  obtain ⟨U,hU,hg⟩ := ProperlyDiscontinuousSMul.exists_nhds_image_smul_eq_self Γ z
  exact ⟨U,hU,fun g hgz => fixed_eq_one g z (hg g hgz)⟩

/-- The actual library SL2 action, bundled using its proved native isometry law. -/
def nativeSL2 : SL(2,ℝ) →* (ℍ ≃ᵢ ℍ) where
  toFun := fun g => IsometryEquiv.constSMul (G := SL(2,ℝ)) (X := ℍ) g
  map_one' := by
    apply IsometryEquiv.ext
    intro z
    change (1 : SL(2,ℝ)) • z = z
    exact one_smul _ _
  map_mul' g k := by
    apply IsometryEquiv.ext
    intro z
    change (g*k) • z = g • (k • z)
    exact mul_smul g k z

theorem nativeSL2_apply (g : SL(2,ℝ)) (z : ℍ) : nativeSL2 g z = g • z := rfl

/-- Analyticity in the actual real upper-half-plane manifold, by the literal Moebius formula. -/
theorem nativeSL2_analytic (g : SL(2,ℝ)) : ContMDiff C C ω (nativeSL2 g) := by
  have hc : ContMDiff C C ω (fun z : ℍ => ((g • z : ℍ) : ℂ)) := by
    have hn : ContDiff ℝ ω (fun u : ℂ => (g 0 0 : ℂ)*u+(g 0 1 : ℂ)) :=
      (contDiff_const.mul contDiff_id).add contDiff_const
    have hd : ContDiff ℝ ω (fun u : ℂ => (g 1 0 : ℂ)*u+(g 1 1 : ℂ)) :=
      (contDiff_const.mul contDiff_id).add contDiff_const
    intro z
    have hne : (g 1 0 : ℂ)*(z : ℂ)+(g 1 1 : ℂ) ≠ 0 :=
      UpperHalfPlane.denom_ne_zero (Matrix.SpecialLinearGroup.mapGL ℝ g) z
    have hr : ContDiffAt ℝ ω (fun u : ℂ =>
        ((g 0 0 : ℂ)*u+(g 0 1 : ℂ))/((g 1 0 : ℂ)*u+(g 1 1 : ℂ))) (z : ℂ) :=
      by simpa only [div_eq_mul_inv] using hn.contDiffAt.mul (hd.contDiffAt.fun_inv hne)
    simpa only [Function.comp_def,UpperHalfPlane.coe_specialLinearGroup_apply,Algebra.algebraMap_self_apply] using
      hr.contMDiffAt.comp z (ThinPartFermiCovering.coe_analytic z)
  intro z
  refine contMDiffAt_iff_target.mpr ⟨(nativeSL2 g).continuous.continuousAt,?_⟩
  exact hc z

/-- The effective native image of a specified matrix subgroup; no faithfulness is assumed. -/
def nativeGroup (Λ : Subgroup SL(2,ℝ)) : Subgroup (ℍ ≃ᵢ ℍ) := Λ.map nativeSL2

theorem nativeGroup_analytic (Λ : Subgroup SL(2,ℝ)) : AnalyticAction (nativeGroup Λ) := by
  rintro ⟨g,hg⟩
  obtain ⟨k,hk,rfl⟩ := hg
  exact nativeSL2_analytic k

/-- Discreteness and torsion freeness of the specified SL2 subgroup derive local disjointness
of its effective native image. Finite stabilizers are handled before passing to the image. -/
theorem nativeGroup_localDisjoint (Λ : Subgroup SL(2,ℝ))
    [DiscreteTopology Λ] [IsMulTorsionFree Λ] : LocalDisjoint (nativeGroup Λ) := by
  intro z
  obtain ⟨U,hU,hg⟩ := ProperlyDiscontinuousSMul.exists_nhds_image_smul_eq_self Λ z
  refine ⟨U,hU,?_⟩
  rintro ⟨g,hmem⟩ hi
  obtain ⟨k,hk,rfl⟩ := hmem
  have hf : (⟨k,hk⟩ : Λ) • z = z := hg ⟨k,hk⟩ hi
  have he := fixed_eq_one (⟨k,hk⟩ : Λ) z hf
  apply Subtype.ext
  have hk1 : k = 1 := congrArg Subtype.val he
  change nativeSL2 k = 1
  exact (congrArg nativeSL2 hk1).trans nativeSL2.map_one

/-- On a discrete torsion-free matrix subgroup, even the central action kernel is trivial. -/
theorem nativeGroup_injective (Λ : Subgroup SL(2,ℝ))
    [DiscreteTopology Λ] [IsMulTorsionFree Λ] :
    Function.Injective (fun g : Λ => nativeSL2 (g : SL(2,ℝ))) := by
  intro g k he
  change nativeSL2 (g : SL(2,ℝ)) = nativeSL2 (k : SL(2,ℝ)) at he
  have hf : (g⁻¹*k) • UpperHalfPlane.I = UpperHalfPlane.I := by
    change ((g : SL(2,ℝ))⁻¹*(k : SL(2,ℝ))) • UpperHalfPlane.I = _
    rw [mul_smul,← nativeSL2_apply (k : SL(2,ℝ)),← he,nativeSL2_apply,inv_smul_smul]
  exact inv_mul_eq_one.mp (fixed_eq_one (g⁻¹*k) UpperHalfPlane.I hf)

/-- The literal diagonal matrix representing the signed period ell on the vertical axis. -/
def periodMatrix (ell : ℝ) : SL(2,ℝ) :=
  Matrix.SpecialLinearGroup.diag2 (Real.exp (ell/2)) (Real.exp_ne_zero _)

theorem periodMatrix_native (ell : ℝ) [NeZero ell] :
    nativeSL2 (periodMatrix ell) = shiftEquiv ell 1 := by
  apply IsometryEquiv.ext
  intro z
  apply UpperHalfPlane.coe_injective
  have he : Real.exp ell = Real.exp (ell/2)*Real.exp (ell/2) := by
    rw [← Real.exp_add]
    congr 1
    ring
  change ((periodMatrix ell • z : ℍ) : ℂ) =
    ((ThinPartFermiQuotient.shift ell 1 z : ℍ) : ℂ)
  rw [UpperHalfPlane.coe_specialLinearGroup_apply]
  change ((Real.exp (ell/2) : ℂ)*(z : ℂ)+0)/
      (0*(z : ℂ)+((Real.exp (ell/2))⁻¹ : ℝ)) = _
  simp only [zero_mul,add_zero,zero_add,Complex.ofReal_inv,div_inv_eq_mul]
  change (Real.exp (ell/2) : ℂ)*(z : ℂ)*(Real.exp (ell/2) : ℂ) =
    (Real.exp (ell*1) : ℝ) • (z : ℂ)
  rw [mul_one,he,Complex.real_smul,Complex.ofReal_mul]
  ring

/-- The factor one-half in the matrix exponent gives exactly the positive native core displacement. -/
theorem periodMatrix_displacement (ell : ℝ) (hell : 0 < ell) :
    dist UpperHalfPlane.I (nativeSL2 (periodMatrix ell) UpperHalfPlane.I) = ell := by
  letI : NeZero ell := ⟨ne_of_gt hell⟩
  rw [periodMatrix_native]
  change dist UpperHalfPlane.I (ThinPartFermi.dilation (ell*1) UpperHalfPlane.I) = ell
  simpa only [ThinPartFermi.genuine_origin,mul_one] using
    ThinPartFermi.axis_period_distance ell 0 hell

/-- Every integer period belongs to a native subgroup containing the actual generator. -/
theorem periodGroup_le_of_generator (ell : ℝ) [NeZero ell] (Γ : Subgroup (ℍ ≃ᵢ ℍ))
    (hm : shiftEquiv ell 1 ∈ Γ) : periodGroup ell ≤ Γ := by
  rintro g ⟨n,rfl⟩
  have he : integerDilation ell n = (shiftEquiv ell 1)^(Multiplicative.toAdd n) := by
    have hn : n = (Multiplicative.ofAdd (1 : ℤ))^(Multiplicative.toAdd n) := by
      apply Multiplicative.toAdd.injective
      simp
    conv_lhs => rw [hn,map_zpow]
    simp only [integerDilation,MonoidHom.coe_mk,OneHom.coe_mk,toAdd_ofAdd,Int.cast_one]
  rw [he]
  exact Γ.zpow_mem hm _

/-- Containing the actual period matrix supplies every integer native period, not just one point. -/
theorem periodGroup_le_nativeGroup (ell : ℝ) [NeZero ell] (Λ : Subgroup SL(2,ℝ))
    (hm : periodMatrix ell ∈ Λ) : periodGroup ell ≤ nativeGroup Λ := by
  apply periodGroup_le_of_generator ell (nativeGroup Λ)
  rw [← periodMatrix_native]
  exact ⟨periodMatrix ell,hm,rfl⟩

/-- The full matrix action really has a kernel; passing to the native image is essential. -/
theorem nativeSL2_neg_one : nativeSL2 (-1 : SL(2,ℝ)) = 1 := by
  apply IsometryEquiv.ext
  intro z
  apply UpperHalfPlane.coe_injective
  change (((-1 : SL(2,ℝ)) • z : ℍ) : ℂ) = (z : ℂ)
  simp [UpperHalfPlane.coe_specialLinearGroup_apply]

/-- Both matrix lifts of a projective transformation have the same actual native action. -/
theorem nativeSL2_neg (g : SL(2,ℝ)) : nativeSL2 (-g) = nativeSL2 g := by
  calc
    nativeSL2 (-g) = nativeSL2 ((-1 : SL(2,ℝ))*g) := by rw [neg_mul,one_mul]
    _ = nativeSL2 (-1 : SL(2,ℝ))*nativeSL2 g := nativeSL2.map_mul _ _
    _ = nativeSL2 g := by rw [nativeSL2_neg_one,one_mul]

/-- Either sign of the primitive matrix lift suffices; no choice of positive trace is imposed. -/
theorem periodGroup_le_signed_nativeGroup (ell : ℝ) [NeZero ell]
    (Λ : Subgroup SL(2,ℝ)) (hm : periodMatrix ell ∈ Λ ∨ -periodMatrix ell ∈ Λ) :
    periodGroup ell ≤ nativeGroup Λ := by
  apply periodGroup_le_of_generator ell (nativeGroup Λ)
  rw [← periodMatrix_native]
  rcases hm with hp | hn
  · exact ⟨periodMatrix ell,hp,rfl⟩
  · exact ⟨-periodMatrix ell,hn,nativeSL2_neg _⟩

/-- A compact set meeting every actual orbit is the concrete compactness input. -/
theorem compact_quotient (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (K : Set ℍ) (hK : IsCompact K)
    (hcover : ∀ z : ℍ, ∃ g : Γ, ∃ u ∈ K, (g : ℍ ≃ᵢ ℍ) u = z) :
    CompactSpace (Ambient Γ) := by
  have he : ambientProjection Γ '' K = univ := by
    apply Set.eq_univ_of_forall
    intro q
    obtain ⟨g,u,hu,hgu⟩ := hcover q.out
    refine ⟨u,hu,?_⟩
    calc
      ambientProjection Γ u = ambientProjection Γ ((g : ℍ ≃ᵢ ℍ) u) :=
        (projection_invariant Γ g u).symm
      _ = ambientProjection Γ q.out := congrArg (ambientProjection Γ) hgu
      _ = q := Quotient.out_eq q
  exact ⟨he ▸ hK.image (ambientProjection_continuous Γ)⟩

/-- Compactness makes the constructed locally finite Gram volume finite. -/
theorem finite_volume (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ)
    (ha : AnalyticAction Γ) [CompactSpace (Ambient Γ)] :
    IsFiniteMeasure (ThinPartAmbientVolume.metricVolume Γ h) := by
  letI := ThinPartAmbientVolume.metricVolume_locallyFinite Γ h ha
  infer_instance

/-- Concrete compact orbit data discharge the finite-volume premise used by actual H1 centering. -/
theorem finite_volume_of_compact_orbits (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ)
    (ha : AnalyticAction Γ) (K : Set ℍ) (hK : IsCompact K)
    (hcover : ∀ z : ℍ, ∃ g : Γ, ∃ u ∈ K, (g : ℍ ≃ᵢ ℍ) u = z) :
    IsFiniteMeasure (ThinPartAmbientVolume.metricVolume Γ h) := by
  letI := compact_quotient Γ K hK hcover
  exact finite_volume Γ h ha

/-- The standard action adapter is nonconstant: actual library matrices move i to every point. -/
theorem nativeSL2_transitive (z : ℍ) : ∃ g : SL(2,ℝ), nativeSL2 g UpperHalfPlane.I = z :=
  ⟨z.toSL2R,UpperHalfPlane.toSL2R_smul_I z⟩

theorem nativeSL2_not_injective : ¬ Function.Injective nativeSL2 := by
  intro hi
  have he : (-1 : SL(2,ℝ)) = 1 := hi (nativeSL2_neg_one.trans nativeSL2.map_one.symm)
  have hc := congrArg (fun g : SL(2,ℝ) => g 0 0) he
  norm_num at hc

end Bolza.ThinPartUniformizingAction
