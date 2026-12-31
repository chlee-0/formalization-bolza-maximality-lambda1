/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThinPartSheetAtlasTransport

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace Bolza.ThinPartPromotedSheets
open Set Topology Filter MeasureTheory Bundle
open scoped ContDiff Manifold UpperHalfPlane ENNReal Bundle
open ThinPartFermi ThinPartEmbeddedCollar ThinPartAmbientCharts
open ThinPartChamberSheets
local notation "P" => 𝓘(ℝ,Plane)
local notation "CR" => 𝓘(ℝ,ℂ)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "D" => ThinPartChamberTopology.domain
local notation "T" => ThinPartRealModel.coordinates '' D

/-- The literal hyperelliptic involution, including its branch points. -/
def flip (p : Affine) : Affine := ⟨(p.val.1,-p.val.2),by simpa using p.property⟩

theorem flip_involutive : Function.Involutive flip := by
  intro p
  apply Subtype.ext
  simp [flip]

def flipHomeomorph : Affine ≃ₜ Affine where
  toFun := flip
  invFun := flip
  left_inv := flip_involutive
  right_inv := flip_involutive
  continuous_toFun := ((continuous_fst.comp continuous_subtypeVal).prodMk
    (continuous_snd.comp continuous_subtypeVal).neg).subtype_mk _
  continuous_invFun := ((continuous_fst.comp continuous_subtypeVal).prodMk
    (continuous_snd.comp continuous_subtypeVal).neg).subtype_mk _

theorem flip_parameter (i : Bool) (z : ℂ) (hz : z∈D) :
    flip (parameter i z)=parameter (!i) z := by
  apply Subtype.ext
  rw [parameter_val (!i) z hz]
  change ((parameter i z).val.1,-(parameter i z).val.2)=_
  rw [parameter_val i z hz]
  cases i <;> simp [value]

theorem flip_fixed_iff (p : Affine) : flip p=p ↔ p.val.2=0 := by
  constructor
  · intro he
    have H := congrArg (fun q : Affine => q.val.2) he
    change -p.val.2=p.val.2 at H
    linear_combination -H/2
  · intro he
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · change -p.val.2=p.val.2
      rw [he]
      simp

/-- The actual swap is free above this chamber, without claiming global freeness. -/
theorem flip_chamber_ne (p : Affine) (hp : p.val.1∈D) : flip p≠p := by
  intro he
  have hy := (flip_fixed_iff p).mp he
  have H := p.property
  rw [hy,zero_pow (by norm_num)] at H
  exact polynomial_nonzero _ hp H.symm

section Promotion
variable {M : Type*} [TopologicalSpace M] (j : Affine → M) (hj : IsOpenEmbedding j)

/-- Promote the literal whole-chamber real charts through the given actual embedding. -/
def charts (i : Fin 2) : OpenPartialHomeomorph M Plane :=
  (realSheets i).lift_openEmbedding hj

theorem charts_target (i : Fin 2) : (charts j hj i).target=T := real_sheet_target i

theorem charts_source (i : Fin 2) : (charts j hj i).source=j '' (realSheets i).source := rfl

theorem charts_coordinate (i : Fin 2) (p : Affine) :
    charts j hj i (j p)=ThinPartRealModel.coordinates p.val.1 :=
  OpenPartialHomeomorph.lift_openEmbedding_apply _ _

theorem charts_inverse (i : Fin 2) (p : Plane) :
    (charts j hj i).symm p=j (parameter (i==1) (ThinPartRealModel.coordinates.symm p)) := rfl

theorem charts_disjoint : Pairwise (fun i k : Fin 2 => Disjoint
    (charts j hj i).source (charts j hj k).source) := by
  intro i k hik
  apply Set.disjoint_left.mpr
  rintro _ ⟨a,ha,rfl⟩ ⟨b,hb,hab⟩
  have he : b=a := hj.injective hab
  subst b
  exact Set.disjoint_left.mp (real_sheets_disjoint hik) ha hb

theorem charts_projection (pi : M → Plane)
    (hp : ∀ p : Affine,pi (j p)=ThinPartRealModel.coordinates p.val.1) :
    ∀ i y,y∈(charts j hj i).source → pi y=charts j hj i y := by
  rintro i _ ⟨p,_,rfl⟩
  rw [hp,charts_coordinate]

/-- Only actual exclusion of points outside the affine embedding is needed for coverage. -/
theorem charts_coverage (pi : M → Plane)
    (hp : ∀ p : Affine,pi (j p)=ThinPartRealModel.coordinates p.val.1)
    (hr : pi ⁻¹' T⊆range j) :
    ∀ y,pi y∈T → ∃ i,y∈(charts j hj i).source := by
  intro y hy
  obtain ⟨p,rfl⟩ := hr hy
  obtain ⟨i,hi⟩ := real_sheet_coverage p (by rwa [hp] at hy)
  exact ⟨i,p,hi,rfl⟩

/-- The literal affine swap derives the whole inverse-chart point equation. -/
theorem charts_swap (A : M → M) (ha : ∀ p : Affine,A (j p)=j (flip p))
    (p : Plane) (hp : p∈T) :
    A ((charts j hj 0).symm p)=(charts j hj 1).symm p := by
  have hz : ThinPartRealModel.coordinates.symm p∈D := by
    obtain ⟨z,hz,rfl⟩ := hp
    simpa using hz
  rw [charts_inverse,ha,flip_parameter _ _ hz,charts_inverse]
  rfl

/-- Identity promotion retains two genuine distinct affine points and an actual swap. -/
theorem identity_model : ∃ a b : Affine,
    a∈(charts id (IsOpenEmbedding.id) 0).source ∧
    b∈(charts id (IsOpenEmbedding.id) 1).source ∧
    a≠b ∧ flipHomeomorph a=b := by
  let z : ℂ := ⟨1/4,1/8⟩
  have hz : z∈D := ThinPartChamberTopology.interior_model
  refine ⟨parameter false z,parameter true z,?_,?_,?_,?_⟩
  · exact ⟨parameter false z,by rw [real_sheet_source]; change parameter false z∈source false; exact parameter_source false z hz,rfl⟩
  · exact ⟨parameter true z,by rw [real_sheet_source]; change parameter true z∈source true; exact parameter_source true z hz,rfl⟩
  · intro he
    apply flip_chamber_ne (parameter false z) (by rw [parameter_val false z hz]; exact hz)
    exact (flip_parameter false z hz).trans he.symm
  · exact flip_parameter false z hz

end Promotion

section Budgets
open ThinPartUniformizingCoefficient
variable {M : Type*} [PseudoEMetricSpace M] [ChartedSpace Plane M] [IsManifold P ω M]
    [MeasurableSpace M] [BorelSpace M]
    [RiemannianBundle (fun y : M => TangentSpace P y)] [CompactSpace M]
    (pr : ℍ → M) (sm : IsLocalDiffeomorph CR P ω pr)
    (hg : ∀ (z : ℍ) (u v : TangentSpace CR z),
      inner ℝ (mfderiv CR P pr z u) (mfderiv CR P pr z v)=
        upperMetric z (ThinPartFermiCovering.realTangent z u) (ThinPartFermiCovering.realTangent z v))
    (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ) (e : Ambient Γ ≃ₜ M)
    (ep : ∀ z,e (ambientProjection Γ z)=pr z)
local notation "μ" => ThinPartSourceVolume.metricVolume Γ h e

/-- The actual affine sheets derive all two-sheet geometry and the exact factor2.
Only the reference chart's original atlas membership and one actual branch are supplied. -/
theorem branch_sheet_budgets :
    letI := ThinPartSourceMetricRegularity.source_analytic_bundle pr sm hg
      (ThinPartCurvatureIntegral.source_surjective Γ pr e ep)
    letI : IsContMDiffRiemannianBundle P 1 Plane (fun y : M => TangentSpace P y) :=
      IsContMDiffRiemannianBundle.of_le (show (1 : ℕ∞ω) ≤ ω by simp)
    ∀ {ι : Type*} [Fintype ι] (j : Affine → M) (hj : IsOpenEmbedding j)
      (hc0 : charts j hj 0∈IsManifold.maximalAtlas P ω M) (pi : M → Plane)
      (hp : ∀ p : Affine,pi (j p)=ThinPartRealModel.coordinates p.val.1)
      (hr : pi ⁻¹' T⊆range j) (A : Diffeomorph P P M M ω)
      (hA : ∀ y (u v : TangentSpace P y),
        inner ℝ (mfderiv P P A y u) (mfderiv P P A y v)=inner ℝ u v)
      (ha : ∀ p : Affine,A (j p)=j (flip p)) (H : ℂ → ℍ),
      (∀ p∈(charts j hj 0).target,DifferentiableAt ℂ (ambient H) (Complex.equivRealProdCLM.symm p)) →
      (∀ p∈(charts j hj 0).target,pr (planeLift H p)=(charts j hj 0).symm p) →
      ∀ (g : ι → M → ℝ),(∀ i,ContMDiff P IR ∞ (g i)) →
      (∀ i y,g i (A y)=g i y) → ∀ sigma : ℝ,
      (∫ y in pi ⁻¹' T,ThinPartChamberBudgets.massDensity g y ∂μ)=
        2*(∑ i,∫ p in T,coefficient H p*(g i ((charts j hj 0).symm p))^2) ∧
      (∫ y in pi ⁻¹' T,ThinPartChamberBudgets.energyDensity Γ h e g y ∂μ)=
        2*(∑ i,∫ p in T,
          (fderiv ℝ (g i ∘ (charts j hj 0).symm) p (1,0))^2+(fderiv ℝ (g i ∘ (charts j hj 0).symm) p (0,1))^2) ∧
      (∫ y in pi ⁻¹' T,ThinPartChamberBudgets.residualDensity Γ h e g sigma y ∂μ)=
        2*(∑ i,∫ p in T,coefficient H p*
          (ThinPartConformalLaplacian.flatLaplacian (g i ∘ (charts j hj 0).symm) p/coefficient H p-
            sigma*g i ((charts j hj 0).symm p))^2) := by
  letI := ThinPartSourceMetricRegularity.source_analytic_bundle pr sm hg
    (ThinPartCurvatureIntegral.source_surjective Γ pr e ep)
  letI : IsContMDiffRiemannianBundle P 1 Plane (fun y : M => TangentSpace P y) :=
    IsContMDiffRiemannianBundle.of_le (show (1 : ℕ∞ω) ≤ ω by simp)
  intro ι _ j hj hc0 pi hp hr A hA ha H hH hHproj g hs heven sigma
  let B : Fin 2 → Diffeomorph P P M M ω := fun k =>
    if k=1 then A else Diffeomorph.refl P M ω
  have hB : ∀ k y (u v : TangentSpace P y),
      inner ℝ (mfderiv P P (B k) y u) (mfderiv P P (B k) y v)=inner ℝ u v := by
    intro k y u v
    fin_cases k
    · change inner ℝ (mfderiv P P (id : M → M) y u) (mfderiv P P (id : M → M) y v)=_
      rw [mfderiv_id]
      rfl
    · exact hA y u v
  have he : ∀ k p,p∈T → B k ((charts j hj 0).symm p)=(charts j hj k).symm p := by
    intro k p hpt
    fin_cases k
    · rfl
    · exact charts_swap j hj A ha p hpt
  have hev : ∀ k i y,g i (B k y)=g i y := by
    intro k i y
    fin_cases k
    · rfl
    · exact heven i y
  have result := ThinPartSheetAtlasTransport.branch_sheet_budgets pr sm hg Γ h e ep
    (charts j hj) 0 hc0 T (charts_target j hj) pi (charts_projection j hj pi hp)
    (charts_coverage j hj pi hp hr) (charts_disjoint j hj) B hB he H hH hHproj g hs hev sigma
  simpa only [Fintype.card_fin,Nat.cast_ofNat] using result
end Budgets

end Bolza.ThinPartPromotedSheets
