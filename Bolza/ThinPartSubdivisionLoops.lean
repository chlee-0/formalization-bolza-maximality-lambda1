/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThinPartPiecewiseLoops

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Bolza.ThinPartSubdivisionLoops
open Topology Set MeasureTheory Filter Bundle
open scoped UpperHalfPlane MatrixGroups ContDiff Manifold ENNReal
open ThinPartFermi ThinPartEmbeddedCollar ThinPartAmbientCharts ThinPartClosedLoops ThinPartLoopDomains ThinPartPiecewiseLoops
local notation "P" => 𝓘(ℝ,Plane)
local notation "IR" => 𝓘(ℝ,ℝ)

/-- The actual affine parameter stays in the ordered subinterval, including both endpoints. -/
theorem affine_mem {a b : ℝ} (hab : a ≤ b) {t : ℝ} (ht : t ∈ Icc 0 1) :
    a+(b-a)*t ∈ Icc a b := by
  constructor
  · have := mul_nonneg (sub_nonneg.mpr hab) ht.1
    linarith
  · have := mul_le_mul_of_nonneg_left ht.2 (sub_nonneg.mpr hab)
    linarith

/-- Literal affine subpaths in the unit interval. -/
def parameterPath (a b : unitInterval) (hab : a ≤ b) : Path a b where
  toFun t := ⟨(a:ℝ)+((b:ℝ)-a)*t,by
    have hm := affine_mem hab t.property
    exact ⟨a.property.1.trans hm.1,hm.2.trans b.property.2⟩⟩
  continuous_toFun := by fun_prop
  source' := by apply Subtype.ext; dsimp; ring
  target' := by apply Subtype.ext; dsimp; ring

/-- The genuine subpath of an arbitrary continuous Path. -/
def subPath {X : Type*} [TopologicalSpace X] {x y : X} (p : Path x y)
    (a b : unitInterval) (hab : a ≤ b) : Path (p a) (p b) := (parameterPath a b hab).map p.continuous

/-- Splitting at any intermediate parameter preserves based homotopy, with no dyadic restriction. -/
theorem subPath_split {X : Type*} [TopologicalSpace X] {x y : X} (p : Path x y)
    (a b c : unitInterval) (hab : a ≤ b) (hbc : b ≤ c) :
    (subPath p a c (hab.trans hbc)).Homotopic ((subPath p a b hab).trans (subPath p b c hbc)) := by
  letI : ContractibleSpace unitInterval := (convex_Icc (0:ℝ) 1).contractibleSpace ⟨0,by simp⟩
  have hh := (SimplyConnectedSpace.paths_homotopic (parameterPath a c (hab.trans hbc))
    ((parameterPath a b hab).trans (parameterPath b c hbc))).map (⟨p,p.continuous⟩ : C(unitInterval,X))
  simpa only [subPath,Path.map_trans] using hh

variable (Γ : Subgroup (ℍ ≃ᵢ ℍ))

/-- Exact equality of the real representatives on the full parameter interval. -/
theorem subPath_proj_eq {x y : Ambient Γ} (p : Path x y) (a b : unitInterval) (hab : a ≤ b) :
    EqOn ((subPath p a b hab) ∘ projIcc 0 1 zero_le_one)
      ((p ∘ projIcc 0 1 zero_le_one) ∘ (fun t : ℝ => (a:ℝ)+((b:ℝ)-a)*t)) (Icc 0 1) := by
  intro t ht
  change p (parameterPath a b hab (projIcc 0 1 zero_le_one t)) =
    p (projIcc 0 1 zero_le_one ((a:ℝ)+((b:ℝ)-a)*t))
  rw [projIcc_of_mem zero_le_one ht]
  exact congrArg (fun u : unitInterval => p u) (projIcc_of_mem zero_le_one
    (show (a:ℝ)+((b:ℝ)-a)*t ∈ Icc (0:ℝ) 1 from
      ⟨a.property.1.trans (affine_mem hab ht).1,(affine_mem hab ht).2.trans b.property.2⟩)).symm

/-- C1 only on the chosen real subinterval suffices for its genuine C1 subpath. -/
theorem subPath_C1 (h : LocalDisjoint Γ) {x y : Ambient Γ} (p : Path x y)
    (a b : unitInterval) (hab : a ≤ b)
    (hg : letI := chartedSpace Γ h; ContMDiffOn IR P 1 (p ∘ projIcc 0 1 zero_le_one) (Icc (a:ℝ) b)) :
    letI := chartedSpace Γ h
    ContMDiff (𝓡∂ 1) P 1 (subPath p a b hab) := by
  letI := chartedSpace Γ h
  rw [← contMDiffOn_comp_projIcc_iff]
  have hf : ContMDiffOn IR IR 1 (fun t : ℝ => (a:ℝ)+((b:ℝ)-a)*t) (Icc 0 1) := by
    apply ContMDiff.contMDiffOn
    rw [contMDiff_iff_contDiff]
    fun_prop
  exact (hg.comp hf (fun t ht => affine_mem hab ht)).congr (subPath_proj_eq Γ p a b hab)

/-- The full genuine subpath length is exactly the installed length on the original subinterval. -/
theorem subPath_length (h : LocalDisjoint Γ) (ha : AnalyticAction Γ) {x y : Ambient Γ} (p : Path x y)
    (a b : unitInterval) (hab : a ≤ b)
    (hg : letI := chartedSpace Γ h; ContMDiffOn IR P 1 (p ∘ projIcc 0 1 zero_le_one) (Icc (a:ℝ) b)) :
    letI := chartedSpace Γ h
    letI := analytic_manifold Γ h ha
    letI : RiemannianBundle (fun q : Ambient Γ => TangentSpace P q) := ThinPartAmbientMetric.bundle Γ h ha
    (∫⁻ t : unitInterval, ‖mfderiv (𝓡∂ 1) P (subPath p a b hab) t 1‖ₑ) =
      Manifold.pathELength P (p ∘ projIcc 0 1 zero_le_one) a b := by
  letI := chartedSpace Γ h
  letI := analytic_manifold Γ h ha
  letI : RiemannianBundle (fun q : Ambient Γ => TangentSpace P q) := ThinPartAmbientMetric.bundle Γ h ha
  rw [Manifold.lintegral_norm_mfderiv_Icc_eq_pathELength_projIcc]
  calc
    _ = Manifold.pathELength P ((p ∘ projIcc 0 1 zero_le_one) ∘ (fun t : ℝ => (a:ℝ)+((b:ℝ)-a)*t)) 0 1 :=
      Manifold.pathELength_congr (subPath_proj_eq Γ p a b hab)
    _ = _ := by
      have hm := Manifold.pathELength_comp_of_monotoneOn (I := P) (γ := p ∘ projIcc 0 1 zero_le_one)
        (f := fun t : ℝ => (a:ℝ)+((b:ℝ)-a)*t) zero_le_one
        (by intro u hu v hv huv; dsimp; exact add_le_add_right (mul_le_mul_of_nonneg_left huv (sub_nonneg.mpr hab)) _)
        (by fun_prop)
      have h0 : (a:ℝ)+((b:ℝ)-a)*0 = a := by ring
      have h1 : (a:ℝ)+((b:ℝ)-a)*1 = b := by ring
      rw [h0,h1] at hm
      exact hm (hg.mdifferentiableOn one_ne_zero)

/-- Every finite ordered subdivision yields genuine finite Path.trans data, homotopic to the
original subpath, with the original installed length as its exact summed piece length. -/
theorem partition_pieces (h : LocalDisjoint Γ) (ha : AnalyticAction Γ) {x y : Ambient Γ} (p : Path x y)
    (n : ℕ) (t : Fin (n+2) → unitInterval) (ht : Monotone t)
    (hs : letI := chartedSpace Γ h; ∀ i : Fin (n+1),
      ContMDiffOn IR P 1 (p ∘ projIcc 0 1 zero_le_one) (Icc (t i.castSucc : ℝ) (t i.succ))) :
    letI := chartedSpace Γ h
    letI := analytic_manifold Γ h ha
    letI : RiemannianBundle (fun q : Ambient Γ => TangentSpace P q) := ThinPartAmbientMetric.bundle Γ h ha
    ∃ q : Path (p (t 0)) (p (t (Fin.last (n+1)))),
      Pieces Γ h ha q (Manifold.pathELength P (p ∘ projIcc 0 1 zero_le_one) (t 0) (t (Fin.last (n+1)))) ∧
      (subPath p (t 0) (t (Fin.last (n+1))) (ht (Fin.zero_le _))).Homotopic q := by
  letI := chartedSpace Γ h
  letI := analytic_manifold Γ h ha
  letI : RiemannianBundle (fun q : Ambient Γ => TangentSpace P q) := ThinPartAmbientMetric.bundle Γ h ha
  induction n with
  | zero =>
    let q := subPath p (t 0) (t 1) (ht (by decide))
    have hq := subPath_C1 Γ h p (t 0) (t 1) (ht (by decide)) (hs 0)
    refine ⟨q,?_,Path.Homotopic.refl q⟩
    change Pieces Γ h ha q (Manifold.pathELength P (p ∘ projIcc 0 1 zero_le_one) (t 0) (t 1))
    rw [← subPath_length Γ h ha p (t 0) (t 1) (ht (by decide)) (hs 0)]
    exact Pieces.single q hq
  | succ n ih =>
    let u : Fin (n+2) → unitInterval := fun i => t i.castSucc
    have hu : Monotone u := fun i j hij => ht hij
    have hsu : ∀ i : Fin (n+1), ContMDiffOn IR P 1 (p ∘ projIcc 0 1 zero_le_one)
        (Icc (u i.castSucc : ℝ) (u i.succ)) := fun i => hs i.castSucc
    rcases ih u hu hsu with ⟨q,hq,hh⟩
    let a := t 0
    let b := t (Fin.last (n+1)).castSucc
    let c := t (Fin.last (n+2))
    have hab : a ≤ b := ht (Fin.zero_le _)
    have hbc : b ≤ c := ht (Fin.le_last _)
    let r := subPath p b c hbc
    have hr := subPath_C1 Γ h p b c hbc (hs (Fin.last (n+1)))
    refine ⟨q.trans r,?_,?_⟩
    · rw [← Manifold.pathELength_add hab hbc,← subPath_length Γ h ha p b c hbc (hs (Fin.last (n+1)))]
      exact Pieces.trans hq (Pieces.single r hr)
    · exact (subPath_split p a b c hab hbc).trans (hh.hcomp (Path.Homotopic.refl r))

/-- The established finite-concatenation theorem supplies the exact global C1 replacement. -/
theorem partition_flat (h : LocalDisjoint Γ) (ha : AnalyticAction Γ) {x y : Ambient Γ} (p : Path x y)
    (n : ℕ) (t : Fin (n+2) → unitInterval) (ht : Monotone t)
    (hs : letI := chartedSpace Γ h; ∀ i : Fin (n+1),
      ContMDiffOn IR P 1 (p ∘ projIcc 0 1 zero_le_one) (Icc (t i.castSucc : ℝ) (t i.succ))) :
    letI := chartedSpace Γ h
    letI := analytic_manifold Γ h ha
    letI : RiemannianBundle (fun q : Ambient Γ => TangentSpace P q) := ThinPartAmbientMetric.bundle Γ h ha
    ∃ f : FlatCurve Γ h (p (t 0)) (p (t (Fin.last (n+1)))),
      (subPath p (t 0) (t (Fin.last (n+1))) (ht (Fin.zero_le _))).Homotopic (flatPath f) ∧
      flatLength ha f = Manifold.pathELength P (p ∘ projIcc 0 1 zero_le_one) (t 0) (t (Fin.last (n+1))) := by
  rcases partition_pieces Γ h ha p n t ht hs with ⟨q,hq,hh⟩
  rcases pieces_flat Γ h ha hq with ⟨f,hf,hL⟩
  exact ⟨f,hh.trans hf,hL⟩

/-- The actual installed length integral telescopes over any finite ordered subdivision. -/
theorem partition_length_sum (h : LocalDisjoint Γ) (ha : AnalyticAction Γ) (gamma : ℝ → Ambient Γ)
    (n : ℕ) (t : Fin (n+2) → unitInterval) (ht : Monotone t) :
    letI := chartedSpace Γ h
    letI := analytic_manifold Γ h ha
    letI : RiemannianBundle (fun q : Ambient Γ => TangentSpace P q) := ThinPartAmbientMetric.bundle Γ h ha
    Manifold.pathELength P gamma (t 0) (t (Fin.last (n+1))) =
      ∑ i : Fin (n+1), Manifold.pathELength P gamma (t i.castSucc) (t i.succ) := by
  letI := chartedSpace Γ h
  letI := analytic_manifold Γ h ha
  letI : RiemannianBundle (fun q : Ambient Γ => TangentSpace P q) := ThinPartAmbientMetric.bundle Γ h ha
  induction n with
  | zero => simp
  | succ n ih =>
    let u : Fin (n+2) → unitInterval := fun i => t i.castSucc
    have hu : Monotone u := fun i j hij => ht hij
    rw [Fin.sum_univ_castSucc]
    change Manifold.pathELength P gamma (t 0) (t (Fin.last (n+2))) =
      (∑ i : Fin (n+1), Manifold.pathELength P gamma (u i.castSucc) (u i.succ)) +
        Manifold.pathELength P gamma (u (Fin.last (n+1))) (t (Fin.last (n+2)))
    rw [← ih u hu]
    exact (Manifold.pathELength_add (ht (Fin.zero_le _)) (ht (Fin.le_last _))).symm

/-- The original Path length is the literal sum of all C1 subpath lengths, for arbitrary cuts. -/
theorem partition_subPath_sum (h : LocalDisjoint Γ) (ha : AnalyticAction Γ) {x y : Ambient Γ} (p : Path x y)
    (n : ℕ) (t : Fin (n+2) → unitInterval) (ht : Monotone t) (h0 : t 0 = 0) (h1 : t (Fin.last (n+1)) = 1)
    (hs : letI := chartedSpace Γ h; ∀ i : Fin (n+1),
      ContMDiffOn IR P 1 (p ∘ projIcc 0 1 zero_le_one) (Icc (t i.castSucc : ℝ) (t i.succ))) :
    letI := chartedSpace Γ h
    letI := analytic_manifold Γ h ha
    letI : RiemannianBundle (fun q : Ambient Γ => TangentSpace P q) := ThinPartAmbientMetric.bundle Γ h ha
    (∫⁻ u : unitInterval, ‖mfderiv (𝓡∂ 1) P p u 1‖ₑ) =
      ∑ i : Fin (n+1), ∫⁻ u : unitInterval,
        ‖mfderiv (𝓡∂ 1) P (subPath p (t i.castSucc) (t i.succ) (ht (show i.castSucc ≤ i.succ by change i.val ≤ i.val+1; omega))) u 1‖ₑ := by
  letI := chartedSpace Γ h
  letI := analytic_manifold Γ h ha
  letI : RiemannianBundle (fun q : Ambient Γ => TangentSpace P q) := ThinPartAmbientMetric.bundle Γ h ha
  calc
    _ = Manifold.pathELength P (p ∘ projIcc 0 1 zero_le_one) 0 1 := Manifold.lintegral_norm_mfderiv_Icc_eq_pathELength_projIcc
    _ = Manifold.pathELength P (p ∘ projIcc 0 1 zero_le_one) (t 0) (t (Fin.last (n+1))) := by rw [h0,h1]; rfl
    _ = _ := partition_length_sum Γ h ha _ n t ht
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i hi
      exact (subPath_length Γ h ha p (t i.castSucc) (t i.succ) (ht (show i.castSucc ≤ i.succ by change i.val ≤ i.val+1; omega)) (hs i)).symm

/-- Actual continuous Path loops C1 on each interval of an arbitrary finite ordered subdivision.
The length is the original installed integral; the exact sum law is proved above. -/
def subdivisionLoopLengths (h : LocalDisjoint Γ) (ha : AnalyticAction Γ) : Set ℝ≥0∞ := by
  letI := chartedSpace Γ h
  letI := analytic_manifold Γ h ha
  letI : RiemannianBundle (fun q : Ambient Γ => TangentSpace P q) := ThinPartAmbientMetric.bundle Γ h ha
  exact {L | ∃ x : Ambient Γ, ∃ p : Path x x, ∃ n : ℕ, ∃ t : Fin (n+2) → unitInterval,
    Monotone t ∧ t 0 = 0 ∧ t (Fin.last (n+1)) = 1 ∧
    (∀ i : Fin (n+1), ContMDiffOn IR P 1 (p ∘ projIcc 0 1 zero_le_one) (Icc (t i.castSucc : ℝ) (t i.succ))) ∧
    ¬p.Homotopic (Path.refl x) ∧ (∫⁻ u : unitInterval, ‖mfderiv (𝓡∂ 1) P p u 1‖ₑ) = L}

/-- Whole length sets agree, without regularity at the original subdivision joins. -/
theorem subdivision_lengths_eq (h : LocalDisjoint Γ) (ha : AnalyticAction Γ) :
    subdivisionLoopLengths Γ h ha = pathLoopLengths Γ h ha := by
  letI := chartedSpace Γ h
  letI := analytic_manifold Γ h ha
  letI : RiemannianBundle (fun q : Ambient Γ => TangentSpace P q) := ThinPartAmbientMetric.bundle Γ h ha
  apply Set.Subset.antisymm
  · rintro L ⟨x,p,n,t,ht,h0,h1,hs,hn,hlen⟩
    rcases partition_flat Γ h ha p n t ht hs with ⟨f,hf,hL⟩
    have hx0 : x = p (t 0) := by rw [h0,p.source]
    have hx1 : x = p (t (Fin.last (n+1))) := by rw [h1,p.target]
    let q := (flatPath f).cast hx0 hx1
    have hh := hf.pathCast hx0 hx1
    have he : (subPath p (t 0) (t (Fin.last (n+1))) (ht (Fin.zero_le _))).cast hx0 hx1 = p := by
      ext u
      change p (parameterPath (t 0) (t (Fin.last (n+1))) _ u) = p u
      apply congrArg (fun v : unitInterval => p v)
      apply Subtype.ext
      change (t 0:ℝ)+((t (Fin.last (n+1)):ℝ)-(t 0:ℝ))*u = (u:ℝ)
      rw [h0,h1]
      norm_num
    rw [he] at hh
    refine ⟨x,q,flatPath_C1 f,fun hq => hn (hh.trans hq),?_⟩
    calc
      _ = flatLength ha f := flatPath_length ha f
      _ = Manifold.pathELength P (p ∘ projIcc 0 1 zero_le_one) (t 0) (t (Fin.last (n+1))) := hL
      _ = Manifold.pathELength P (p ∘ projIcc 0 1 zero_le_one) 0 1 := by rw [h0,h1]; rfl
      _ = _ := Manifold.lintegral_norm_mfderiv_Icc_eq_pathELength_projIcc.symm
      _ = L := hlen
  · rintro L ⟨x,p,hp,hn,hlen⟩
    refine ⟨x,p,0,![0,1],?_,rfl,rfl,?_,hn,hlen⟩
    · intro i j hij
      fin_cases i <;> fin_cases j
      all_goals try norm_num at hij
      all_goals norm_num
    · intro i
      fin_cases i
      exact contMDiffOn_comp_projIcc_iff.mpr hp

def subdivisionSystole (h : LocalDisjoint Γ) (ha : AnalyticAction Γ) : ℝ≥0∞ := sInf (subdivisionLoopLengths Γ h ha)

theorem subdivisionSystole_eq_path (h : LocalDisjoint Γ) (ha : AnalyticAction Γ) :
    subdivisionSystole Γ h ha = pathSystole Γ h ha := by
  unfold subdivisionSystole pathSystole
  rw [subdivision_lengths_eq Γ h ha]

/-- Arbitrary finite subdivisions have exactly the established finite-concatenation length domain. -/
theorem subdivision_lengths_eq_piecewise (h : LocalDisjoint Γ) (ha : AnalyticAction Γ) :
    subdivisionLoopLengths Γ h ha = piecewiseLoopLengths Γ h ha :=
  (subdivision_lengths_eq Γ h ha).trans (piecewise_lengths_eq Γ h ha).symm

theorem genuine_cyclic_subdivision :
    subdivisionSystole (periodGroup 1) (cyclic_localDisjoint 1) (cyclic_analytic 1) = 1 := by
  rw [subdivisionSystole_eq_path,genuine_cyclic_path]

/-- A literal non-dyadic three-point subdivision. -/
def thirdCuts : Fin 3 → unitInterval := ![0,⟨1/3,by constructor <;> norm_num⟩,1]

theorem thirdCuts_monotone : Monotone thirdCuts := by
  intro i j hij
  fin_cases i <;> fin_cases j
  all_goals try norm_num at hij
  all_goals norm_num [thirdCuts]
  change (1/3:ℝ) ≤ 1
  norm_num

/-- A genuine noncontractible cyclic loop realizes the non-dyadic two-piece exact sum. -/
theorem genuine_cyclic_thirds :
    let Γ := periodGroup 1
    let h := cyclic_localDisjoint 1
    let ha := cyclic_analytic 1
    letI := chartedSpace Γ h
    letI := analytic_manifold Γ h ha
    letI : RiemannianBundle (fun q : Ambient Γ => TangentSpace P q) := ThinPartAmbientMetric.bundle Γ h ha
    ∃ x : Ambient Γ, ∃ p : Path x x, ContMDiff (𝓡∂ 1) P 1 p ∧ ¬p.Homotopic (Path.refl x) ∧
      (∑ i : Fin 2, ∫⁻ u : unitInterval,
        ‖mfderiv (𝓡∂ 1) P (subPath p (thirdCuts i.castSucc) (thirdCuts i.succ)
          (thirdCuts_monotone (show i.castSucc ≤ i.succ by change i.val ≤ i.val+1; omega))) u 1‖ₑ) = 1 := by
  let Γ := periodGroup 1
  let h := cyclic_localDisjoint 1
  let ha := cyclic_analytic 1
  letI := chartedSpace Γ h
  letI := analytic_manifold Γ h ha
  letI : RiemannianBundle (fun q : Ambient Γ => TangentSpace P q) := ThinPartAmbientMetric.bundle Γ h ha
  rcases period_mem_pathLengths Γ 1 le_rfl h ha (by norm_num) with ⟨x,p,hp,hn,hlen⟩
  have hg : ContMDiffOn IR P 1 (p ∘ projIcc 0 1 zero_le_one) (Icc 0 1) := contMDiffOn_comp_projIcc_iff.mpr hp
  have hs : ∀ i : Fin 2, ContMDiffOn IR P 1 (p ∘ projIcc 0 1 zero_le_one)
      (Icc (thirdCuts i.castSucc : ℝ) (thirdCuts i.succ)) := by
    intro i
    apply hg.mono
    intro u hu
    exact ⟨(thirdCuts i.castSucc).property.1.trans hu.1,hu.2.trans (thirdCuts i.succ).property.2⟩
  refine ⟨x,p,hp,hn,?_⟩
  rw [← partition_subPath_sum Γ h ha p 1 thirdCuts thirdCuts_monotone rfl rfl hs]
  simpa using hlen

/-- The normalized period is attained in the full finite-subdivision domain. -/
theorem period_mem_subdivisionLengths (ell : ℝ) [NeZero ell] (hΓ : periodGroup ell ≤ Γ)
    (h : LocalDisjoint Γ) (ha : AnalyticAction Γ) (hell : 0 < ell) :
    ENNReal.ofReal ell ∈ subdivisionLoopLengths Γ h ha := by
  rw [subdivision_lengths_eq]
  exact period_mem_pathLengths Γ ell hΓ h ha hell

/-- The actual compact-source thin endpoint accepts the arbitrary finite-subdivision C1 Path domain. -/
theorem source_subdivision_thin_endpoint (Λ : Subgroup SL(2,ℝ))
    [DiscreteTopology Λ] [IsMulTorsionFree Λ]
    [CompactSpace (Ambient (ThinPartUniformizingAction.nativeGroup Λ))]
    (A : ThinPartAmbientL2.Cover (ThinPartUniformizingAction.nativeGroup Λ)
      (ThinPartUniformizingAction.nativeGroup_localDisjoint Λ))
    (hsys : subdivisionSystole (ThinPartUniformizingAction.nativeGroup Λ)
      (ThinPartUniformizingAction.nativeGroup_localDisjoint Λ) (ThinPartUniformizingAction.nativeGroup_analytic Λ) ≤ ENNReal.ofReal (31/20))
    (harea : (ThinPartAmbientVolume.metricVolume (ThinPartUniformizingAction.nativeGroup Λ)
      (ThinPartUniformizingAction.nativeGroup_localDisjoint Λ)).real univ = 4*Real.pi)
    (lambda : ℝ) (hlambda : 0 ≤ lambda) :
    letI := chartedSpace (ThinPartUniformizingAction.nativeGroup Λ) (ThinPartUniformizingAction.nativeGroup_localDisjoint Λ)
    letI := analytic_manifold (ThinPartUniformizingAction.nativeGroup Λ) (ThinPartUniformizingAction.nativeGroup_localDisjoint Λ)
      (ThinPartUniformizingAction.nativeGroup_analytic Λ)
    letI : RiemannianBundle (fun q : Ambient (ThinPartUniformizingAction.nativeGroup Λ) => TangentSpace P q) :=
      ThinPartAmbientMetric.bundle _ (ThinPartUniformizingAction.nativeGroup_localDisjoint Λ) (ThinPartUniformizingAction.nativeGroup_analytic Λ)
    (∀ u : ThinPartAmbientScalarH1.ScalarH1 A (ThinPartUniformizingAction.nativeGroup_analytic Λ),
      (∫ q, ThinPartAmbientScalarH1.value A (ThinPartUniformizingAction.nativeGroup_analytic Λ) u q
        ∂ThinPartAmbientVolume.metricVolume _ (ThinPartUniformizingAction.nativeGroup_localDisjoint Λ)) = 0 →
      lambda*‖ThinPartAmbientScalarH1.value A (ThinPartUniformizingAction.nativeGroup_analytic Λ) u‖^2 ≤
        ∫ q, @norm (TangentSpace P q) _ (ThinPartAmbientScalarH1.gradient A (ThinPartUniformizingAction.nativeGroup_analytic Λ) u q)^2
          ∂ThinPartAmbientVolume.metricVolume _ (ThinPartUniformizingAction.nativeGroup_localDisjoint Λ)) →
      lambda < 3823719/1000000 := by
  rw [subdivisionSystole_eq_path] at hsys
  exact source_path_thin_endpoint Λ A hsys harea lambda hlambda

end Bolza.ThinPartSubdivisionLoops
