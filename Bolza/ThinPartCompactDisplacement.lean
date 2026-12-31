/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThinPartTraceClassification

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Bolza.ThinPartCompactDisplacement
open Topology Set Metric
open scoped UpperHalfPlane MatrixGroups
open ThinPartEmbeddedCollar ThinPartAmbientCharts ThinPartUniformizingAction
open ThinPartHyperbolicNormalForm ThinPartTraceClassification

/-- Local translate disjointness gives a quantitative native displacement bound on a ball. -/
theorem local_bound (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ) (x : ℍ) :
    ∃ r > 0, ∀ y ∈ ball x r, ∀ g : Γ, g ≠ 1 → r ≤ dist y ((g : ℍ ≃ᵢ ℍ) y) := by
  obtain ⟨U,hU,hd⟩ := h x
  obtain ⟨e,he,hsub⟩ := Metric.mem_nhds_iff.mp hU
  refine ⟨e/2,half_pos he,?_⟩
  intro y hy g hg
  by_contra hn
  have hdist : dist y ((g : ℍ ≃ᵢ ℍ) y) < e/2 := lt_of_not_ge hn
  have hyx : dist y x < e/2 := hy
  have hyU : y ∈ U := hsub (by change dist y x < e; linarith)
  have hgyU : (g : ℍ ≃ᵢ ℍ) y ∈ U := by
    apply hsub
    change dist ((g : ℍ ≃ᵢ ℍ) y) x < e
    have ht := dist_triangle ((g : ℍ ≃ᵢ ℍ) y) y x
    rw [dist_comm ((g : ℍ ≃ᵢ ℍ) y) y] at ht
    linarith
  exact hg (hd g ⟨(g : ℍ ≃ᵢ ℍ) y,⟨y,hyU,rfl⟩,hgyU⟩)

/-- A finite ball cover yields one positive displacement bound on any actual compact set. -/
theorem compact_bound (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ)
    (K : Set ℍ) (hK : IsCompact K) :
    ∃ d > 0, ∀ y ∈ K, ∀ g : Γ, g ≠ 1 → d ≤ dist y ((g : ℍ ≃ᵢ ℍ) y) := by
  classical
  choose r hr hb using local_bound Γ h
  obtain ⟨s,hs⟩ := hK.elim_finite_subcover (fun x : ℍ => ball x (r x))
    (fun _ => isOpen_ball) (fun y _ => mem_iUnion.mpr ⟨y,mem_ball_self (hr y)⟩)
  have hfin : ∀ t : Finset ℍ, ∃ d > 0, ∀ x ∈ t, d ≤ r x := by
    intro t
    induction t using Finset.induction_on with
    | empty => exact ⟨1,zero_lt_one,by simp⟩
    | @insert x t hx ih =>
      obtain ⟨d,hd,hdt⟩ := ih
      refine ⟨min d (r x),lt_min hd (hr x),?_⟩
      intro y hy
      rcases Finset.mem_insert.mp hy with hxy | hyt
      · subst y; exact min_le_right _ _
      · exact (min_le_left _ _).trans (hdt y hyt)
  obtain ⟨d,hd,hds⟩ := hfin s
  refine ⟨d,hd,?_⟩
  intro y hy g hg
  obtain ⟨x,hxs,hyx⟩ := mem_iUnion₂.mp (hs hy)
  exact (hds x hxs).trans (hb x y hyx g hg)

/-- Actual compact orbit-cover data extend the positive lower bound to every upstairs point. -/
theorem uniform_bound (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ)
    (K : Set ℍ) (hK : IsCompact K)
    (hc : ∀ z : ℍ, ∃ k : Γ, ∃ u ∈ K, (k : ℍ ≃ᵢ ℍ) u = z) :
    ∃ d > 0, ∀ z : ℍ, ∀ g : Γ, g ≠ 1 → d ≤ dist z ((g : ℍ ≃ᵢ ℍ) z) := by
  obtain ⟨d,hd,hb⟩ := compact_bound Γ h K hK
  refine ⟨d,hd,?_⟩
  intro z g hg
  obtain ⟨k,u,hu,hku⟩ := hc z
  let v : Γ := k⁻¹*g*k
  have hv : v ≠ 1 := by
    intro hv
    apply hg
    calc
      g = k*v*k⁻¹ := by dsimp [v]; group
      _ = 1 := by rw [hv]; simp
  have he : (k : ℍ ≃ᵢ ℍ) ((v : ℍ ≃ᵢ ℍ) u) =
      (g : ℍ ≃ᵢ ℍ) ((k : ℍ ≃ᵢ ℍ) u) := by
    change (k : ℍ ≃ᵢ ℍ) ((k : ℍ ≃ᵢ ℍ).symm
      ((g : ℍ ≃ᵢ ℍ) ((k : ℍ ≃ᵢ ℍ) u))) = _
    exact (k : ℍ ≃ᵢ ℍ).apply_symm_apply _
  calc
    d ≤ dist u ((v : ℍ ≃ᵢ ℍ) u) := hb u hu v hv
    _ = dist ((k : ℍ ≃ᵢ ℍ) u) ((k : ℍ ≃ᵢ ℍ) ((v : ℍ ≃ᵢ ℍ) u)) :=
      ((k : ℍ ≃ᵢ ℍ).dist_eq _ _).symm
    _ = dist z ((g : ℍ ≃ᵢ ℍ) z) := by rw [he,hku]

/-- Compactness of the actual orbit quotient constructs compact upstairs orbit-cover data. -/
theorem compact_orbits_exist (Γ : Subgroup (ℍ ≃ᵢ ℍ)) [CompactSpace (Ambient Γ)] :
    ∃ K : Set ℍ, IsCompact K ∧
      ∀ z : ℍ, ∃ k : Γ, ∃ u ∈ K, (k : ℍ ≃ᵢ ℍ) u = z := by
  classical
  have hq : IsCompact (univ : Set (Ambient Γ)) := isCompact_univ
  obtain ⟨s,hs⟩ := hq.elim_finite_subcover
    (fun x : ℍ => ambientProjection Γ '' ball x 1)
    (fun x => ambientProjection_open Γ _ isOpen_ball) (by
      intro q _
      refine mem_iUnion.mpr ⟨q.out,q.out,mem_ball_self zero_lt_one,?_⟩
      exact Quotient.out_eq q)
  refine ⟨⋃ x ∈ s, closedBall x 1,s.isCompact_biUnion (fun x _ => isCompact_closedBall x 1),?_⟩
  intro z
  obtain ⟨x,hxs,u,hu,hqu⟩ := mem_iUnion₂.mp (hs (mem_univ (ambientProjection Γ z)))
  obtain ⟨k,hk⟩ := (ambientProjection_eq_iff Γ u z).mp hqu
  exact ⟨k,u,mem_iUnion₂.mpr ⟨x,hxs,(mem_closedBall.mpr (le_of_lt hu))⟩,hk⟩

/-- A compact actual quotient supplies the compact cover used by the native uniform bound. -/
theorem uniform_bound_of_compact (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ)
    [CompactSpace (Ambient Γ)] :
    ∃ d > 0, ∀ z : ℍ, ∀ g : Γ, g ≠ 1 → d ≤ dist z ((g : ℍ ≃ᵢ ℍ) z) := by
  obtain ⟨K,hK,hc⟩ := compact_orbits_exist Γ
  exact uniform_bound Γ h K hK hc

/-- A genuine cyclic compact core tests the compact-set bound; it is not a compact quotient. -/
theorem cyclic_core_bound : ∃ d > 0, ∀ g : periodGroup 1, g ≠ 1 →
    d ≤ dist UpperHalfPlane.I ((g : ℍ ≃ᵢ ℍ) UpperHalfPlane.I) := by
  obtain ⟨d,hd,hb⟩ := compact_bound (periodGroup 1) (cyclic_localDisjoint 1)
    {UpperHalfPlane.I} isCompact_singleton
  exact ⟨d,hd,fun g hg => hb _ (mem_singleton _) g hg⟩

/-- The literal determinant-one horizontal translation matrix. -/
def unipotent (t : ℝ) : SL(2,ℝ) := ⟨!![1,t;0,1],by norm_num⟩

theorem unipotent_apply (t : ℝ) (z : ℍ) :
    ((nativeSL2 (unipotent t) z : ℍ) : ℂ) = (z : ℂ)+(t : ℂ) := by
  change (((unipotent t) • z : ℍ) : ℂ) = _
  simp [UpperHalfPlane.coe_specialLinearGroup_apply,unipotent]

/-- An explicit determinant-one eigenbasis puts every trace-two matrix in unipotent form. -/
theorem trace_two_normal_form (g : SL(2,ℝ)) (ht : trace g = 2) :
    ∃ p : SL(2,ℝ), ∃ t : ℝ, conjugate g p = unipotent t := by
  have ht' : g 0 0+g 1 1 = 2 := ht
  have hd := determinant g
  by_cases hc : g 1 0 = 0
  · have hdiag : g 1 1 = 2-g 0 0 := by linarith
    have hdet : g 0 0*(2-g 0 0) = 1 := by simpa [hc,hdiag] using hd
    have ha : g 0 0 = 1 := by nlinarith [hdet]
    have hdd : g 1 1 = 1 := by linarith
    refine ⟨1,g 0 1,?_⟩
    simp only [conjugate,inv_one,one_mul,mul_one]
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;> simp [unipotent,ha,hdd,hc]
  · let m : Matrix (Fin 2) (Fin 2) ℝ := !![g 0 0-1,-1/g 1 0;g 1 0,0]
    have hm : m.det = 1 := by
      simp [m,Matrix.det_fin_two,hc]
    let p : SL(2,ℝ) := ⟨m,hm⟩
    have hp : g*p = p*unipotent (-1/g 1 0) := by
      apply Subtype.ext
      change (g : Matrix (Fin 2) (Fin 2) ℝ)*m = m*(unipotent (-1/g 1 0) : Matrix (Fin 2) (Fin 2) ℝ)
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [m,unipotent,Matrix.mul_apply,Fin.sum_univ_two]
      · linear_combination g 0 0*ht' - hd
      · ring
      · linear_combination g 1 0*ht'
    refine ⟨p,-1/g 1 0,?_⟩
    change p⁻¹*g*p = _
    rw [mul_assoc,hp,← mul_assoc,inv_mul_cancel,one_mul]

/-- Either sign at the trace boundary gives the same native unipotent conjugacy. -/
theorem boundary_normal_form (g : SL(2,ℝ)) (ht : |trace g| = 2) :
    ∃ p : SL(2,ℝ), ∃ t : ℝ,
      (nativeSL2 p)⁻¹*nativeSL2 g*nativeSL2 p = nativeSL2 (unipotent t) := by
  rcases abs_eq (by norm_num : (0:ℝ) ≤ 2) |>.mp ht with hp | hn
  · obtain ⟨p,t,hp⟩ := trace_two_normal_form g hp
    exact ⟨p,t,by simpa only [conjugate,map_mul,map_inv] using congrArg nativeSL2 hp⟩
  · have hneg : trace (-g) = 2 := by change -g 0 0 + -g 1 1 = 2; dsimp [trace] at hn; linarith
    obtain ⟨p,t,hp⟩ := trace_two_normal_form (-g) hneg
    exact ⟨p,t,by simpa only [conjugate,map_mul,map_inv,nativeSL2_neg] using congrArg nativeSL2 hp⟩

/-- The actual native metric is bounded by its positive conformal displacement ratio. -/
theorem distance_upper (z w : ℍ) :
    dist z w ≤ dist (z : ℂ) (w : ℂ)/Real.sqrt (z.im*w.im) := by
  let x := dist (z : ℂ) (w : ℂ)/(2*Real.sqrt (z.im*w.im))
  have hx : 0 ≤ x := by dsimp [x]; positivity
  have ha : Real.arsinh x ≤ x := Real.sinh_le_sinh.mp (by
    rw [Real.sinh_arsinh]
    exact Real.self_le_sinh_iff.mpr hx)
  rw [UpperHalfPlane.dist_eq]
  change 2*Real.arsinh x ≤ _
  calc
    _ ≤ 2*x := mul_le_mul_of_nonneg_left ha (by norm_num)
    _ = _ := by dsimp [x]; ring

/-- Every actual unipotent translation has arbitrarily small native displacement upstairs. -/
theorem unipotent_small (t e : ℝ) (he : 0 < e) :
    ∃ z : ℍ, dist z (nativeSL2 (unipotent t) z) < e := by
  let y : ℝ := (|t|+1)/e
  have hy : 0 < y := by dsimp [y]; positivity
  let z : ℍ := ⟨(y : ℂ)*Complex.I,by simpa using hy⟩
  have hz : z.im = y := by simp [z]
  have hw : (nativeSL2 (unipotent t) z).im = y := by
    change (((nativeSL2 (unipotent t) z : ℍ) : ℂ).im) = y
    rw [unipotent_apply]
    simp [z]
  have hc : dist (z : ℂ) ((nativeSL2 (unipotent t) z : ℍ) : ℂ) = |t| := by
    rw [dist_eq_norm,unipotent_apply]
    simp
  refine ⟨z,(distance_upper z _).trans_lt ?_⟩
  rw [hc,hz,hw,← pow_two,Real.sqrt_sq hy.le]
  apply (div_lt_iff₀ hy).mpr
  have hey : e*y = |t|+1 := by dsimp [y]; field_simp
  linarith

/-- The signed trace boundary has arbitrarily small actual native displacement. -/
theorem boundary_small (g : SL(2,ℝ)) (ht : |trace g| = 2) (e : ℝ) (he : 0 < e) :
    ∃ z : ℍ, dist z (nativeSL2 g z) < e := by
  obtain ⟨p,t,hp⟩ := boundary_normal_form g ht
  obtain ⟨u,hu⟩ := unipotent_small t e he
  have hi : nativeSL2 g*nativeSL2 p = nativeSL2 p*nativeSL2 (unipotent t) := by
    calc
      _ = nativeSL2 p*((nativeSL2 p)⁻¹*nativeSL2 g*nativeSL2 p) := by group
      _ = _ := by rw [hp]
  have hf := congrArg (fun f : ℍ ≃ᵢ ℍ => f u) hi
  change nativeSL2 g (nativeSL2 p u) = nativeSL2 p (nativeSL2 (unipotent t) u) at hf
  refine ⟨nativeSL2 p u,?_⟩
  rw [hf,(nativeSL2 p).dist_eq]
  exact hu

/-- Compact source orbit data exclude the parabolic boundary and give strict trace hyperbolicity. -/
theorem compact_trace_gt (Λ : Subgroup SL(2,ℝ))
    [DiscreteTopology Λ] [IsMulTorsionFree Λ]
    (K : Set ℍ) (hK : IsCompact K)
    (hc : ∀ z : ℍ, ∃ k : nativeGroup Λ, ∃ u ∈ K, (k : ℍ ≃ᵢ ℍ) u = z)
    (g : SL(2,ℝ)) (hg : g ∈ Λ) (hne : g ≠ 1) : 2 < |trace g| := by
  have hge := nontrivial_trace_ge Λ g hg hne
  refine lt_of_le_of_ne hge ?_
  intro ht
  obtain ⟨d,hd,hb⟩ := uniform_bound (nativeGroup Λ) (nativeGroup_localDisjoint Λ) K hK hc
  obtain ⟨z,hz⟩ := boundary_small g ht.symm d hd
  have hn : (⟨nativeSL2 g,⟨g,hg,rfl⟩⟩ : nativeGroup Λ) ≠ 1 := by
    intro he
    have hn : nativeSL2 g = 1 := congrArg Subtype.val he
    have hg1 : (⟨g,hg⟩ : Λ) = 1 := nativeGroup_injective Λ (by simpa using hn)
    exact hne (congrArg Subtype.val hg1)
  exact (not_lt_of_ge (hb z _ hn)) hz

/-- No separate polygon or compact upstairs cover is required once the actual quotient is compact. -/
theorem compact_quotient_trace_gt (Λ : Subgroup SL(2,ℝ))
    [DiscreteTopology Λ] [IsMulTorsionFree Λ] [CompactSpace (Ambient (nativeGroup Λ))]
    (g : SL(2,ℝ)) (hg : g ∈ Λ) (hne : g ≠ 1) : 2 < |trace g| := by
  obtain ⟨K,hK,hc⟩ := compact_orbits_exist (nativeGroup Λ)
  exact compact_trace_gt Λ K hK hc g hg hne

/-- Literal trace-two model has arbitrarily small native motion, not merely no fixed points. -/
theorem genuine_parabolic_small (e : ℝ) (he : 0 < e) :
    ∃ z : ℍ, dist z (nativeSL2 parabolicMatrix z) < e :=
  unipotent_small 1 e he

/-- Source compactness now supplies the trace premise for actual signed period normalization.
The intended physical source and simple primitive collar are still separate inputs. -/
theorem compact_normalization (Λ : Subgroup SL(2,ℝ))
    [DiscreteTopology Λ] [IsMulTorsionFree Λ]
    (K : Set ℍ) (hK : IsCompact K)
    (hc : ∀ z : ℍ, ∃ k : nativeGroup Λ, ∃ u ∈ K, (k : ℍ ≃ᵢ ℍ) u = z)
    (g : SL(2,ℝ)) (hg : g ∈ Λ) (hne : g ≠ 1) :
    ∃ ell, ∃ hell : 0 < ell, letI : NeZero ell := ⟨ne_of_gt hell⟩;
      ∃ p : SL(2,ℝ),
        (nativeSL2 p)⁻¹*nativeSL2 g*nativeSL2 p = nativeSL2 (periodMatrix ell) ∧
        periodGroup ell ≤ nativeGroup (normalizedGroup Λ p) ∧
        LocalDisjoint (nativeGroup (normalizedGroup Λ p)) ∧
        AnalyticAction (nativeGroup (normalizedGroup Λ p)) ∧
        MeasureTheory.IsFiniteMeasure (ThinPartAmbientVolume.metricVolume
          (nativeGroup (normalizedGroup Λ p)) (ThinPartConjugatedAction.normalized_localDisjoint Λ p)) := by
  have ht := compact_trace_gt Λ K hK hc g hg hne
  obtain ⟨ell,hell,p,hp⟩ := signed_normal_form g ht
  refine ⟨ell,hell,?_⟩
  letI : NeZero ell := ⟨ne_of_gt hell⟩
  have hm : periodMatrix ell ∈ normalizedGroup Λ p ∨ -periodMatrix ell ∈ normalizedGroup Λ p := by
    rcases hp with hp | hp
    · exact Or.inl (hp ▸ conjugate_mem Λ p g hg)
    · exact Or.inr (hp ▸ conjugate_mem Λ p g hg)
  refine ⟨p,?_,periodGroup_le_signed_nativeGroup ell _ hm,
    ThinPartConjugatedAction.normalized_localDisjoint Λ p,nativeGroup_analytic _,
    ThinPartConjugatedAction.normalized_finite_volume Λ p K hK hc⟩
  rcases hp with hp | hp
  · simpa only [conjugate,map_mul,map_inv] using congrArg nativeSL2 hp
  · simpa only [conjugate,map_mul,map_inv,nativeSL2_neg] using congrArg nativeSL2 hp

end Bolza.ThinPartCompactDisplacement
