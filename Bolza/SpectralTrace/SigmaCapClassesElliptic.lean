/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.SpectralTrace.OrientedTriangleDomainAction
public import Bolza.SpectralTrace.OrientedTriangleDomainPolygon
public import Mathlib.Algebra.Group.Conj
import Mathlib.Tactic.FinCases
import TauCeti.Analysis.Complex.UpperHalfPlane.Stabilizer
import TauCeti.Analysis.Complex.Fuchsian.Elliptic.Finite

/-! Cone rotations in the specified (8,3,2) ordering of the doubled chamber. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.SpectralTrace.SigmaCapClassesElliptic

open TauCeti TauCeti.UpperHalfPlane
open scoped UpperHalfPlane MatrixGroups
open BolzaTriangleGeometry
open BolzaTriangleGeometryChamber (chamber faceCenter)
open BolzaTriangleGeometryMirrors (polygon)
open BolzaTriangleGeometryNormalizer (orientedGroup)
open BolzaTriangleGeometryPresentation
open BolzaTriangleGeometrySignature
open BolzaTriangleGeometryStabilizers (native native_move)
open ThinPartAmbientCharts (action)

abbrev conePoint (i : Fin 3) : ℍ := chamber.vertex i

def coneOrder : Fin 3 → ℕ := ![8, 3, 2]

def abstractRotation : Fin 3 → TriangleGroup 8 3 2 :=
  ![TriangleGroup.x 8 3 2, TriangleGroup.y 8 3 2, TriangleGroup.z 8 3 2]

def coneRotation (i : Fin 3) : orientedGroup := nativePresentation (abstractRotation i)

private def projectiveRotation (i : Fin 3) : polygon.triangleGroup :=
  projectivePresentation (abstractRotation i)

private theorem projectiveRotation_val (i : Fin 3) :
    (projectiveRotation i : PSL(2, ℝ)) = polygon.vertexReflectionComp i := by
  fin_cases i
  · exact projectivePresentation_x
  · exact projectivePresentation_y
  · exact projectivePresentation_z

theorem conePoint_mem (i : Fin 3) : conePoint i ∈ orientedFundamentalPolygon := by
  rw [orientedFundamentalPolygon_eq_union]
  exact Or.inl (by rw [chamber.carrier_toConvexPolygon]; exact chamber.vertex_mem_carrier i)

private theorem projectiveRotation_fixes (i : Fin 3) :
    projectiveRotation i • conePoint i = conePoint i := by
  have hp (j : Fin 3) : IsGeodesicFromTo (polygon.sideGeodesic j)
      (.inl (conePoint j)) (.inl (conePoint (j + 1))) := by
    simpa only [CompactConvexPolygon.vertex_toConvexPolygon] using
      polygon.isGeodesicFromTo_sideGeodesic j
  have h₁ := (geodesicReflection_apply_eq_self_iff (polygon.sideGeodesic i) (conePoint i)).mpr
    (hp i).left_mem_range
  have h₂ := (geodesicReflection_apply_eq_self_iff (polygon.sideGeodesic (i - 1)) (conePoint i)).mpr
    (by simpa only [sub_add_cancel] using (hp (i - 1)).right_mem_range)
  change (projectiveRotation i : PSL(2, ℝ)) • conePoint i = conePoint i
  rw [projectiveRotation_val, ConvexPolygon.vertexReflectionComp_def,
    geodesicReflectionComp_smul, h₂, h₁]

private theorem native_projectiveRotation (i : Fin 3) :
    native (projectiveRotation i) = coneRotation i := by
  simp [native, projectiveRotation, coneRotation]

theorem coneRotation_fixes (i : Fin 3) :
    letI := action orientedGroup
    coneRotation i • conePoint i = conePoint i := by
  letI := action orientedGroup
  rw [← native_projectiveRotation i]
  exact (native_move _ _).trans (projectiveRotation_fixes i)

private theorem order_projectiveRotation (i : Fin 3) :
    orderOf (projectiveRotation i) = coneOrder i := by
  have h := orderOf_injective polygon.triangleGroup.subtype Subtype.coe_injective
    (projectiveRotation i)
  change orderOf (projectiveRotation i : PSL(2, ℝ)) = orderOf (projectiveRotation i) at h
  rw [← h, projectiveRotation_val,
    ConvexPolygon.orderOf_vertexReflectionComp angle_eight angle_three angle_two]
  fin_cases i
  · exact order_eight
  · exact order_three
  · exact order_two

theorem order_coneRotation (i : Fin 3) : orderOf (coneRotation i) = coneOrder i := by
  have h := orderOf_injective native.toMonoidHom native.injective (projectiveRotation i)
  change orderOf (native (projectiveRotation i)) = orderOf (projectiveRotation i) at h
  rw [← native_projectiveRotation, h]
  exact order_projectiveRotation i

private theorem coneOrder_pos (i : Fin 3) : 0 < coneOrder i := by
  fin_cases i <;> decide +kernel

private theorem projective_stabilizer (i : Fin 3) :
    MulAction.stabilizer polygon.triangleGroup (conePoint i) =
      Subgroup.zpowers (projectiveRotation i) := by
  have hcard : Nat.card (MulAction.stabilizer polygon.triangleGroup (conePoint i)) = coneOrder i := by
    fin_cases i
    · exact vertex_stabilizer_orders.1
    · exact vertex_stabilizer_orders.2.1
    · exact vertex_stabilizer_orders.2.2
  haveI : Finite (MulAction.stabilizer polygon.triangleGroup (conePoint i)) :=
    Nat.finite_of_card_ne_zero (by rw [hcard]; exact (coneOrder_pos i).ne')
  symm
  apply Subgroup.eq_of_le_of_card_ge
    (Subgroup.zpowers_le.mpr (MulAction.mem_stabilizer_iff.mpr (projectiveRotation_fixes i)))
  rw [hcard, Nat.card_zpowers, order_projectiveRotation]

/-- The nonidentity rotation powers, with one representative per cone vertex. -/
def ellipticReps : Finset orientedGroup := by
  classical
  exact Finset.univ.biUnion (fun i : Fin 3 =>
    (Finset.Ico 1 (coneOrder i)).image (coneRotation i ^ ·))

theorem mem_ellipticReps {g : orientedGroup} :
    g ∈ ellipticReps ↔ ∃ (i : Fin 3) (n : ℕ), 1 ≤ n ∧ n < coneOrder i ∧ g = coneRotation i ^ n := by
  classical
  unfold ellipticReps
  constructor
  · intro hg
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hg
    obtain ⟨n, hn, he⟩ := Finset.mem_image.mp hi
    exact ⟨i, n, (Finset.mem_Ico.mp hn).1, (Finset.mem_Ico.mp hn).2, he.symm⟩
  · rintro ⟨i, n, hn, hn', rfl⟩
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i,
      Finset.mem_image.mpr ⟨n, Finset.mem_Ico.mpr ⟨hn, hn'⟩, rfl⟩⟩

theorem ellipticReps_ne_one {g : orientedGroup} (hg : g ∈ ellipticReps) : g ≠ 1 := by
  obtain ⟨i, n, hn, hlt, rfl⟩ := mem_ellipticReps.mp hg
  intro he
  have hd := orderOf_dvd_of_pow_eq_one he
  rw [order_coneRotation] at hd
  exact (not_le_of_gt hlt) (Nat.le_of_dvd (by omega) hd)

private theorem projective_exists_cone_orbit (g : polygon.triangleGroup) {w : ℍ}
    (h₁ : g ≠ 1) (hw : g • w = w) : ∃ (i : Fin 3) (a : polygon.triangleGroup),
      a • conePoint i = w := by
  have hf : w ∉ TauCeti.freeLocus polygon.triangleGroup ℍ := by
    intro hfree
    have hb := (TauCeti.mem_freeLocus polygon.triangleGroup ℍ).mp hfree
    have hg : g ∈ MulAction.stabilizer polygon.triangleGroup w := MulAction.mem_stabilizer_iff.mpr hw
    exact h₁ (Subgroup.mem_bot.mp (hb ▸ hg))
  let c : polygon.triangleGroup.ellipticOrbits :=
    ⟨Quotient.mk'' w, (Subgroup.quotientMk_mem_ellipticOrbits_iff _ _).mpr hf⟩
  obtain ⟨i, hi⟩ := ellipticOrbits.surjective c
  have he : Quotient.mk'' (conePoint i) = (Quotient.mk'' w :
      MulAction.orbitRel.Quotient polygon.triangleGroup ℍ) :=
    (ellipticOrbits_apply i).symm.trans (congrArg Subtype.val hi)
  have hmem : w ∈ MulAction.orbit polygon.triangleGroup (conePoint i) :=
    Quotient.exact he.symm
  obtain ⟨a, ha⟩ := MulAction.mem_orbit_iff.mp hmem
  exact ⟨i, a, ha⟩

/-- Every nonidentity element fixing a point is conjugate to a listed rotation power. -/
theorem exists_ellipticRep (γ : orientedGroup) :
    letI := action orientedGroup
    γ ≠ 1 → (∃ w : ℍ, γ • w = w) → ∃ r ∈ ellipticReps, IsConj r γ := by
  letI := action orientedGroup
  classical
  intro hne hfix
  obtain ⟨w, hw⟩ := hfix
  obtain ⟨g, rfl⟩ := native.surjective γ
  have hg₁ : g ≠ 1 := fun h => hne (by rw [h, map_one])
  have hg : g • w = w := (native_move g w).symm.trans hw
  obtain ⟨i, a, ha⟩ := projective_exists_cone_orbit g hg₁ hg
  have hk : a⁻¹ * g * a ∈ MulAction.stabilizer polygon.triangleGroup (conePoint i) := by
    apply MulAction.mem_stabilizer_iff.mpr
    rw [mul_smul, mul_smul, ha, hg, ← ha, inv_smul_smul]
  rw [projective_stabilizer] at hk
  have ho : IsOfFinOrder (projectiveRotation i) := by
    rw [← orderOf_pos_iff, order_projectiveRotation]
    exact coneOrder_pos i
  obtain ⟨n, he⟩ := (Submonoid.mem_powers_iff _ _).mp (ho.mem_powers_iff_mem_zpowers.mpr hk)
  have hp := pow_mod_orderOf (projectiveRotation i) n
  let m := n % orderOf (projectiveRotation i)
  have hm : m < coneOrder i := by
    rw [← order_projectiveRotation]
    exact Nat.mod_lt n (orderOf_pos_iff.mpr ho)
  have hpow : projectiveRotation i ^ m = a⁻¹ * g * a := hp.trans he
  have hm₁ : 1 ≤ m := by
    by_contra! hh
    have hm₀ : m = 0 := by omega
    rw [hm₀, pow_zero] at hpow
    apply hg₁
    calc
      g = a * (a⁻¹ * g * a) * a⁻¹ := by group
      _ = 1 := by rw [← hpow, mul_one, mul_inv_cancel]
  refine ⟨coneRotation i ^ m, mem_ellipticReps.mpr ⟨i, m, hm₁, hm, rfl⟩, ?_⟩
  rw [← native_projectiveRotation, ← map_pow]
  apply native.toMonoidHom.map_isConj
  apply isConj_iff.mpr
  refine ⟨a, ?_⟩
  rw [hpow]
  group

/-- The full centralizer of a nonidentity cone rotation power is its vertex stabilizer. -/
theorem elliptic_centralizer (i : Fin 3) (n : ℕ) (hn : 1 ≤ n)
    (hn' : n < coneOrder i) (a : orientedGroup) :
    letI := action orientedGroup
    Commute a (coneRotation i ^ n) ↔ a • conePoint i = conePoint i := by
  letI := action orientedGroup
  obtain ⟨g, rfl⟩ := native.surjective a
  rw [← native_projectiveRotation, ← map_pow]
  let r := projectiveRotation i ^ n
  have hmove : ∀ k : polygon.triangleGroup, ∀ z : ℍ, native k • z = k • z := native_move
  rw [hmove]
  have hpow (m : ℕ) : projectiveRotation i ^ m • conePoint i = conePoint i := by
    induction m with
    | zero => rw [pow_zero, one_smul]
    | succ m ih => rw [pow_succ, mul_smul, projectiveRotation_fixes i, ih]
  have hfix : r • conePoint i = conePoint i := hpow n
  constructor
  · intro hcomm
    have h : r * g = g * r := native.injective (by simpa only [map_mul] using hcomm.eq.symm)
    have hw : r • (g • conePoint i) = g • conePoint i := by
      rw [← mul_smul, h, mul_smul, hfix]
    by_contra hne
    have hre : (r : PSL(2, ℝ)) = 1 :=
      Matrix.ProjectiveSpecialLinearGroup.eq_one_of_smul_eq_self_of_smul_eq_self
        hfix hw hne
    have h1 : coneRotation i ^ n = 1 := by
      rw [← native_projectiveRotation, ← map_pow]
      exact (congrArg native (Subtype.ext hre : r = 1)).trans (map_one native)
    exact ellipticReps_ne_one (mem_ellipticReps.mpr ⟨i, n, hn, hn', rfl⟩) h1
  · intro hf
    have hg : g ∈ Subgroup.zpowers (projectiveRotation i) := by
      rw [← projective_stabilizer]
      exact MulAction.mem_stabilizer_iff.mpr hf
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hg
    exact (((Commute.refl (projectiveRotation i)).zpow_left k).pow_right n).map native.toMonoidHom

end Bolza.SpectralTrace.SigmaCapClassesElliptic
