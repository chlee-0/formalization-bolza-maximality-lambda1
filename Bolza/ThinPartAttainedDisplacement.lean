/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThinPartCompactDisplacement

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Bolza.ThinPartAttainedDisplacement
open Topology Set Metric
open scoped UpperHalfPlane MatrixGroups
open ThinPartEmbeddedCollar ThinPartAmbientCharts ThinPartUniformizingAction
open ThinPartHyperbolicNormalForm ThinPartCompactDisplacement

/-- Compact native quotient data lift to actual matrix-group orbit data. -/
theorem source_orbits (Λ : Subgroup SL(2,ℝ)) [CompactSpace (Ambient (nativeGroup Λ))] :
    ∃ K : Set ℍ, IsCompact K ∧
      ∀ z : ℍ, ∃ k : Λ, ∃ u ∈ K, nativeSL2 (k : SL(2,ℝ)) u = z := by
  obtain ⟨K,hK,hc⟩ := compact_orbits_exist (nativeGroup Λ)
  refine ⟨K,hK,?_⟩
  intro z
  obtain ⟨⟨k,hk⟩,u,hu,hku⟩ := hc z
  obtain ⟨a,ha,rfl⟩ := hk
  exact ⟨⟨a,ha⟩,u,hu,hku⟩

/-- Proper discontinuity makes bounded motions on an actual compact set finite. -/
theorem finite_motions (Λ : Subgroup SL(2,ℝ)) [DiscreteTopology Λ]
    (K : Set ℍ) (hK : IsCompact K) (L : ℝ) :
    {g : Λ | ∃ u ∈ K, dist u (nativeSL2 (g : SL(2,ℝ)) u) ≤ L}.Finite := by
  obtain ⟨R,hR,hKR⟩ := hK.isBounded.subset_closedBall_lt 0 UpperHalfPlane.I
  let C := closedBall UpperHalfPlane.I (R + max L 0)
  have hKC : K ⊆ C := fun u hu => (hKR hu).trans (by
    change R ≤ R + max L 0
    exact le_add_of_nonneg_right (le_max_right _ _))
  apply (finite_disjoint_inter_image (Γ := Λ)
    (isCompact_closedBall UpperHalfPlane.I (R + max L 0))
    (isCompact_closedBall UpperHalfPlane.I (R + max L 0))).subset
  rintro g ⟨u,hu,hgu⟩
  refine ⟨nativeSL2 (g : SL(2,ℝ)) u,⟨u,hKC hu,rfl⟩,?_⟩
  change dist (nativeSL2 (g : SL(2,ℝ)) u) UpperHalfPlane.I ≤ R + max L 0
  have ht := dist_triangle (nativeSL2 (g : SL(2,ℝ)) u) u UpperHalfPlane.I
  rw [dist_comm (nativeSL2 (g : SL(2,ℝ)) u) u] at ht
  have huR : dist u UpperHalfPlane.I ≤ R := hKR hu
  have hL := le_max_left L 0
  linarith

/-- A compact quotient of the noncompact native plane cannot have trivial source group. -/
theorem source_nontrivial (Λ : Subgroup SL(2,ℝ))
    [CompactSpace (Ambient (nativeGroup Λ))] : ∃ g : Λ, g ≠ 1 := by
  obtain ⟨K,hK,hc⟩ := source_orbits Λ
  obtain ⟨R,hR,hKR⟩ := hK.isBounded.subset_closedBall_lt 0 UpperHalfPlane.I
  by_contra hn
  have hall : ∀ g : Λ, g = 1 := by simpa only [not_exists,not_not] using hn
  let z := nativeSL2 (periodMatrix (R+1)) UpperHalfPlane.I
  obtain ⟨k,u,hu,hku⟩ := hc z
  have huz : u = z := by simpa only [hall k,OneMemClass.coe_one,map_one,IsometryEquiv.coe_one,id_eq] using hku
  have hb : dist z UpperHalfPlane.I ≤ R := hKR (huz ▸ hu)
  have hd : dist z UpperHalfPlane.I = R+1 := by
    rw [dist_comm]
    exact periodMatrix_displacement (R+1) (by linarith)
  linarith

/-- Native conjugation moves an arbitrary motion onto the compact orbit cover. -/
theorem motion_on_cover (Λ : Subgroup SL(2,ℝ)) (K : Set ℍ)
    (hc : ∀ z : ℍ, ∃ k : Λ, ∃ u ∈ K, nativeSL2 (k : SL(2,ℝ)) u = z)
    (g : Λ) (hg : g ≠ 1) (z : ℍ) :
    ∃ v : Λ, v ≠ 1 ∧ ∃ u ∈ K,
      dist u (nativeSL2 (v : SL(2,ℝ)) u) = dist z (nativeSL2 (g : SL(2,ℝ)) z) := by
  obtain ⟨k,u,hu,hku⟩ := hc z
  let v : Λ := k⁻¹*g*k
  have hv : v ≠ 1 := by
    intro hv
    apply hg
    calc
      g = k*v*k⁻¹ := by dsimp [v]; group
      _ = 1 := by rw [hv]; simp
  refine ⟨v,hv,u,hu,?_⟩
  have he : nativeSL2 (k : SL(2,ℝ)) (nativeSL2 (v : SL(2,ℝ)) u) =
      nativeSL2 (g : SL(2,ℝ)) (nativeSL2 (k : SL(2,ℝ)) u) := by
    change (k : SL(2,ℝ)) • (((k : SL(2,ℝ))⁻¹*(g : SL(2,ℝ))*(k : SL(2,ℝ))) • u) = _
    simp only [mul_smul,smul_inv_smul,nativeSL2_apply]
  calc
    dist u (nativeSL2 (v : SL(2,ℝ)) u) =
        dist (nativeSL2 (k : SL(2,ℝ)) u)
          (nativeSL2 (k : SL(2,ℝ)) (nativeSL2 (v : SL(2,ℝ)) u)) :=
      ((nativeSL2 (k : SL(2,ℝ))).dist_eq _ _).symm
    _ = dist z (nativeSL2 (g : SL(2,ℝ)) z) := by rw [he,hku]

/-- The source action has an attained positive minimum over all nonidentity motions.
This is an upstairs action theorem, not yet a physical simple closed systolic geodesic. -/
theorem attained_minimum (Λ : Subgroup SL(2,ℝ))
    [DiscreteTopology Λ] [IsMulTorsionFree Λ]
    [CompactSpace (Ambient (nativeGroup Λ))] :
    ∃ d > 0, ∃ g : Λ, g ≠ 1 ∧ ∃ z : ℍ,
      dist z (nativeSL2 (g : SL(2,ℝ)) z) = d ∧
      ∀ k : Λ, k ≠ 1 → ∀ u : ℍ, d ≤ dist u (nativeSL2 (k : SL(2,ℝ)) u) := by
  classical
  obtain ⟨K,hK,hc⟩ := source_orbits Λ
  obtain ⟨g₀,hg₀⟩ := source_nontrivial Λ
  obtain ⟨k,u₀,hu₀,_⟩ := hc UpperHalfPlane.I
  let L := dist u₀ (nativeSL2 (g₀ : SL(2,ℝ)) u₀)
  let S := {g : Λ | g ≠ 1 ∧ ∃ u ∈ K, dist u (nativeSL2 (g : SL(2,ℝ)) u) ≤ L}
  have hS : S.Finite := (finite_motions Λ K hK L).subset (fun _ hg => hg.2)
  let T := ⋃ g ∈ hS.toFinset, (fun u : ℍ => dist u (nativeSL2 (g : SL(2,ℝ)) u)) '' K
  have hT : IsCompact T := hS.toFinset.isCompact_biUnion (fun g _ =>
    hK.image (continuous_id.dist ((nativeSL2 (g : SL(2,ℝ))).continuous)))
  have hgS : g₀ ∈ hS.toFinset := hS.mem_toFinset.mpr ⟨hg₀,u₀,hu₀,le_rfl⟩
  have hLT : L ∈ T := mem_iUnion₂.mpr ⟨g₀,hgS,u₀,hu₀,rfl⟩
  obtain ⟨d,hdT,hdmin⟩ := hT.exists_isLeast ⟨L,hLT⟩
  obtain ⟨g,hg,u,hu,hud⟩ := mem_iUnion₂.mp hdT
  have hgS' := hS.mem_toFinset.mp hg
  have hgne : g ≠ 1 := hgS'.1
  have hfix : nativeSL2 (g : SL(2,ℝ)) u ≠ u := by
    intro he
    exact hgne (fixed_eq_one g u he)
  have hdpos : 0 < d := by rw [← hud]; exact dist_pos.mpr (Ne.symm hfix)
  refine ⟨d,hdpos,g,hgne,u,hud,?_⟩
  intro v hv z
  by_cases hz : dist z (nativeSL2 (v : SL(2,ℝ)) z) ≤ L
  · obtain ⟨a,ha,b,hb,he⟩ := motion_on_cover Λ K hc v hv z
    have haS : a ∈ hS.toFinset := hS.mem_toFinset.mpr ⟨ha,b,hb,he.trans_le hz⟩
    apply hdmin
    exact mem_iUnion₂.mpr ⟨a,haS,b,hb,he⟩
  · exact (hdmin hLT).trans (le_of_not_ge hz)

/-- The attained native action minimum is exactly an actual normalized positive axis period. -/
theorem attained_period (Λ : Subgroup SL(2,ℝ))
    [DiscreteTopology Λ] [IsMulTorsionFree Λ]
    [CompactSpace (Ambient (nativeGroup Λ))] :
    ∃ ell > 0, ∃ g : Λ, g ≠ 1 ∧ ∃ p : SL(2,ℝ),
      ((nativeSL2 p)⁻¹*nativeSL2 (g : SL(2,ℝ))*nativeSL2 p = nativeSL2 (periodMatrix ell)) ∧
      dist (nativeSL2 p UpperHalfPlane.I)
        (nativeSL2 (g : SL(2,ℝ)) (nativeSL2 p UpperHalfPlane.I)) = ell ∧
      ∀ k : Λ, k ≠ 1 → ∀ z : ℍ, ell ≤ dist z (nativeSL2 (k : SL(2,ℝ)) z) := by
  obtain ⟨d,hd,g,hg,z,hzd,hmin⟩ := attained_minimum Λ
  have ht := compact_quotient_trace_gt Λ (g : SL(2,ℝ)) g.property (by
    intro he; exact hg (Subtype.ext he))
  obtain ⟨ell,hell,p,hp,haxis⟩ := axis_displacement (g : SL(2,ℝ)) ht
  have he : ell = d := le_antisymm (by simpa only [hzd] using normalized_lower_bound (g : SL(2,ℝ)) p ell hell hp z)
    (by simpa only [haxis] using hmin g hg (nativeSL2 p UpperHalfPlane.I))
  exact ⟨ell,hell,g,hg,p,hp,haxis,fun k hk u => he.symm ▸ hmin k hk u⟩

/-- Literal diagonal period matrices multiply the native period by the actual power. -/
theorem periodMatrix_pow (ell : ℝ) (n : ℕ) :
    periodMatrix ell ^ n = periodMatrix ((n : ℝ)*ell) := by
  apply Subtype.ext
  change ((periodMatrix ell : SL(2,ℝ)).val)^n = (periodMatrix ((n : ℝ)*ell)).val
  simp only [periodMatrix,Matrix.SpecialLinearGroup.diag2_coe,Matrix.diagonal_pow]
  congr 1
  funext i
  have he : (n : ℝ)*(ell/2) = (n : ℝ)*ell/2 := by ring
  fin_cases i <;> simp only [Pi.pow_apply,inv_pow,← Real.exp_natCast_mul,he]

/-- A source element attaining the global positive native minimum has no proper positive root. -/
theorem minimum_not_proper_power (Λ : Subgroup SL(2,ℝ))
    [DiscreteTopology Λ] [IsMulTorsionFree Λ]
    [CompactSpace (Ambient (nativeGroup Λ))]
    (ell : ℝ) (g : Λ) (hg : g ≠ 1) (z : ℍ)
    (hz : dist z (nativeSL2 (g : SL(2,ℝ)) z) = ell)
    (hmin : ∀ k : Λ, k ≠ 1 → ∀ u : ℍ, ell ≤ dist u (nativeSL2 (k : SL(2,ℝ)) u)) :
    ∀ h : Λ, ∀ n : ℕ, 2 ≤ n → h^n ≠ g := by
  intro h n hn heq
  have hne : h ≠ 1 := by
    intro hh
    exact hg (by rw [← heq,hh,one_pow])
  have ht := compact_quotient_trace_gt Λ (h : SL(2,ℝ)) h.property (by
    intro he; exact hne (Subtype.ext he))
  obtain ⟨a,ha,p,hp,haxis⟩ := axis_displacement (h : SL(2,ℝ)) ht
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hna : 0 < (n : ℝ)*a := mul_pos (by linarith) ha
  have hc : (nativeSL2 p)⁻¹*nativeSL2 (g : SL(2,ℝ))*nativeSL2 p =
      nativeSL2 (periodMatrix ((n : ℝ)*a)) := by
    rw [← heq]
    change (nativeSL2 p)⁻¹*nativeSL2 ((h : SL(2,ℝ))^n)*nativeSL2 p = _
    rw [map_pow]
    have hconj : ∀ m : ℕ,
        (nativeSL2 p)⁻¹*(nativeSL2 (h : SL(2,ℝ)))^m*nativeSL2 p =
          ((nativeSL2 p)⁻¹*nativeSL2 (h : SL(2,ℝ))*nativeSL2 p)^m := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [pow_succ,pow_succ,← ih]
        group
    rw [hconj,hp,← map_pow,periodMatrix_pow]
  have hbound := normalized_lower_bound (g : SL(2,ℝ)) p ((n : ℝ)*a) hna hc z
  rw [hz] at hbound
  have hsmall : ell ≤ a := by simpa only [haxis] using hmin h hne (nativeSL2 p UpperHalfPlane.I)
  nlinarith

/-- The attained native period has no proper positive source root and supplies the actual collar
period subgroup. Physical simplicity, closed-curve identification and strip separation are not in this file. -/
theorem attained_primitive_period (Λ : Subgroup SL(2,ℝ))
    [DiscreteTopology Λ] [IsMulTorsionFree Λ]
    [CompactSpace (Ambient (nativeGroup Λ))] :
    ∃ ell, ∃ hell : 0 < ell, letI : NeZero ell := ⟨ne_of_gt hell⟩;
      ∃ g : Λ, g ≠ 1 ∧ ∃ p : SL(2,ℝ),
        (∀ h : Λ, ∀ n : ℕ, 2 ≤ n → h^n ≠ g) ∧
        (nativeSL2 p)⁻¹*nativeSL2 (g : SL(2,ℝ))*nativeSL2 p = nativeSL2 (periodMatrix ell) ∧
        periodGroup ell ≤ nativeGroup (normalizedGroup Λ p) ∧
        (∀ k : Λ, k ≠ 1 → ∀ z : ℍ, ell ≤ dist z (nativeSL2 (k : SL(2,ℝ)) z)) ∧
        dist (nativeSL2 p UpperHalfPlane.I)
          (nativeSL2 (g : SL(2,ℝ)) (nativeSL2 p UpperHalfPlane.I)) = ell ∧
        MeasureTheory.IsFiniteMeasure (ThinPartAmbientVolume.metricVolume
          (nativeGroup (normalizedGroup Λ p)) (ThinPartConjugatedAction.normalized_localDisjoint Λ p)) := by
  obtain ⟨ell,hell,g,hg,p,hp,hd,hmin⟩ := attained_period Λ
  refine ⟨ell,hell,?_⟩
  letI : NeZero ell := ⟨ne_of_gt hell⟩
  have hm : nativeSL2 (periodMatrix ell) ∈ nativeGroup (normalizedGroup Λ p) := by
    refine ⟨conjugate (g : SL(2,ℝ)) p,conjugate_mem Λ p _ g.property,?_⟩
    simpa only [conjugate,map_mul,map_inv] using hp
  have hi : shiftEquiv ell 1 ∈ nativeGroup (normalizedGroup Λ p) := by
    rw [← periodMatrix_native]
    exact hm
  obtain ⟨K,hK,hc⟩ := compact_orbits_exist (nativeGroup Λ)
  exact ⟨g,hg,p,minimum_not_proper_power Λ ell g hg _ hd hmin,hp,
    periodGroup_le_of_generator ell _ hi,hmin,hd,
    ThinPartConjugatedAction.normalized_finite_volume Λ p K hK hc⟩

/-- The literal period-one square has actual native axis displacement two. -/
theorem genuine_period_square :
    dist UpperHalfPlane.I (nativeSL2 (periodMatrix 1 ^ 2) UpperHalfPlane.I) = 2 := by
  rw [periodMatrix_pow]
  norm_num only [Nat.cast_ofNat,mul_one]
  exact periodMatrix_displacement 2 (by norm_num)

/-- A genuine compact singleton and the trivial discrete source test bounded-motion finiteness. -/
theorem genuine_finite_core :
    {g : (⊥ : Subgroup SL(2,ℝ)) | ∃ u ∈ ({UpperHalfPlane.I} : Set ℍ),
      dist u (nativeSL2 (g : SL(2,ℝ)) u) ≤ 1}.Finite ∧
    (1 : (⊥ : Subgroup SL(2,ℝ))) ∈
      {g : (⊥ : Subgroup SL(2,ℝ)) | ∃ u ∈ ({UpperHalfPlane.I} : Set ℍ),
        dist u (nativeSL2 (g : SL(2,ℝ)) u) ≤ 1} := by
  refine ⟨finite_motions _ _ isCompact_singleton 1,?_⟩
  refine ⟨UpperHalfPlane.I,mem_singleton _,?_⟩
  simpa only [OneMemClass.coe_one,map_one,IsometryEquiv.coe_one,id_eq,dist_self] using
    (zero_le_one : (0 : ℝ) ≤ 1)

end Bolza.ThinPartAttainedDisplacement
