/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.SignedCoordinateLabels
public import Bolza.ThinPartChamberBudgets

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Bolza.ThinPartCoordinateChambers
open Set Topology MeasureTheory

abbrev V := Fin 3 → ℝ
def sign (b : Bool) : ℝ := if b then -1 else 1

theorem sign_sq (b : Bool) : sign b^2=1 := by cases b <;> norm_num [sign]
theorem sign_ne (b : Bool) : sign b≠0 := by cases b <;> norm_num [sign]
theorem sign_abs (b : Bool) : |sign b|=1 := by cases b <;> norm_num [sign]

/-- Literal signed coordinate permutation and its genuine inverse. -/
def motion (g : Label) : V ≃L[ℝ] V where
  toLinearEquiv := {
    toFun := fun x i => sign (g.2 i)*x (g.1 i)
    invFun := fun x i => sign (g.2 (g.1.symm i))*x (g.1.symm i)
    left_inv := by intro x; funext i; simp only [Equiv.symm_apply_apply,Equiv.apply_symm_apply]; rw [← mul_assoc,← pow_two,sign_sq,one_mul]
    right_inv := by intro x; funext i; simp only [Equiv.symm_apply_apply,Equiv.apply_symm_apply]; rw [← mul_assoc,← pow_two,sign_sq,one_mul]
    map_add' := by intro x y; funext i; simp [mul_add]
    map_smul' := by intro a x; funext i; simp [mul_left_comm] }
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

theorem motion_apply (g : Label) (x : V) (i : Fin 3) : motion g x i=sign (g.2 i)*x (g.1 i) := rfl

theorem motion_abs (g : Label) (x : V) (i : Fin 3) : |motion g x i|=|x (g.1 i)| := by
  rw [motion_apply,abs_mul,sign_abs,one_mul]

theorem label_card : Fintype.card Label=48 := by
  norm_num [Label,Fintype.card_prod,Fintype.card_perm]

/-- The literal quadratic radius of the actual coordinate sphere. -/
def radiusSq (x : V) : ℝ := ∑ i,x i^2

theorem radiusSq_motion (g : Label) (x : V) : radiusSq (motion g x)=radiusSq x := by
  unfold radiusSq
  simp only [motion_apply,mul_pow,sign_sq,one_mul]
  exact Equiv.sum_comp g.1 (fun i => x i^2)

/-- The open ordered positive coordinate chamber. -/
def chamber : Set V := {x | (∀ i,0<x i) ∧ StrictAnti x}

/-- The exact excluded walls: zero coordinates and equal absolute coordinates. -/
def regular : Set V := {x | (∀ i,x i≠0) ∧ Function.Injective (fun i => |x i|)}

/-- Every actual triple can be put in weak descending order by a genuine permutation. -/
theorem sort_abs (x : V) : ∃ p : Equiv.Perm (Fin 3),Antitone (fun i => |x (p i)|) := by
  have ordered (f : V) (h01 : f 1≤f 0) (h12 : f 2≤f 1) : Antitone f := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all <;> linarith
  by_cases h01 : |x 1|≤|x 0|
  · by_cases h12 : |x 2|≤|x 1|
    · exact ⟨Equiv.refl _,ordered _ h01 h12⟩
    · by_cases h02 : |x 2|≤|x 0|
      · exact ⟨Equiv.ofBijective ![0,2,1] (by decide),ordered _ (by simpa using h02) (by simpa using (le_of_not_ge h12))⟩
      · exact ⟨Equiv.ofBijective ![2,0,1] (by decide),ordered _ (by simpa using (le_of_not_ge h02)) (by simpa using h01)⟩
  · by_cases h02 : |x 2|≤|x 0|
    · exact ⟨Equiv.ofBijective ![1,0,2] (by decide),ordered _ (by simpa using (le_of_not_ge h01)) (by simpa using h02)⟩
    · by_cases h12 : |x 2|≤|x 1|
      · exact ⟨Equiv.ofBijective ![1,2,0] (by decide),ordered _ (by simpa using h12) (by simpa using (le_of_not_ge h02))⟩
      · exact ⟨Equiv.ofBijective ![2,1,0] (by decide),ordered _ (by simpa using (le_of_not_ge h12)) (by simpa using (le_of_not_ge h01))⟩

/-- Away from the literal walls, an actual signed permutation puts the point in the open chamber. -/
theorem chamber_exists (x : V) (hx : x∈regular) : ∃ g : Label,motion g x∈chamber := by
  obtain ⟨p,hp⟩ := sort_abs x
  let b : Fin 3 → Bool := fun i => decide (x (p i)<0)
  have he (i : Fin 3) : motion (p,b) x i=|x (p i)| := by
    by_cases hi : x (p i)<0
    · simp [motion_apply,b,sign,hi,abs_of_neg hi]
    · simp [motion_apply,b,sign,hi,abs_of_nonneg (le_of_not_gt hi)]
  refine ⟨(p,b),?_,?_⟩
  · intro i
    rw [he]
    exact abs_pos.mpr (hx.1 _)
  · intro i j hij
    rw [he,he]
    apply lt_of_le_of_ne (hp hij.le)
    intro heq
    exact (ne_of_lt hij) (p.injective (hx.2 heq.symm))

/-- Positivity forces the unique sign at each actual coordinate. -/
theorem sign_unique (r : ℝ) (a b : Bool) (ha : 0<sign a*r) (hb : 0<sign b*r) : a=b := by
  cases a <;> cases b <;> simp_all [sign] <;> linarith

/-- Two actual normalizers of one regular triple have identical permutation and signs. -/
theorem chamber_unique (x : V) (g k : Label)
    (hg : motion g x∈chamber) (hk : motion k x∈chamber) : g=k := by
  have hga (i : Fin 3) : |x (g.1 i)|=motion g x i := by rw [← motion_abs,abs_of_pos (hg.1 i)]
  have hka (i : Fin 3) : |x (k.1 i)|=motion k x i := by rw [← motion_abs,abs_of_pos (hk.1 i)]
  let p : Equiv.Perm (Fin 3) := k.1.trans g.1.symm
  have hp : StrictMono p := by
    intro i j hij
    apply hg.2.lt_iff_gt.mp
    change motion g x (g.1.symm (k.1 j))<motion g x (g.1.symm (k.1 i))
    rw [← hga,← hga,g.1.apply_symm_apply,g.1.apply_symm_apply,hka,hka]
    exact hk.2 hij
  have hid : p=(Equiv.refl _) := by
    have he := StrictMono.eq_id hp
    apply Equiv.ext
    intro i
    exact congrFun he i
  have hperm : g.1=k.1 := by
    apply Equiv.ext
    intro i
    have he := congrArg g.1 (congrArg (fun q : Equiv.Perm (Fin 3) => q i) hid)
    simpa [p] using he.symm
  apply Prod.ext hperm
  funext i
  have ha := hg.1 i
  have hb := hk.1 i
  rw [motion_apply] at ha hb
  rw [← hperm] at hb
  exact sign_unique _ _ _ ha hb

/-- The48 chambers are actual inverse images of the same open chamber. -/
def tile (g : Label) : Set V := motion g ⁻¹' chamber

theorem tile_disjoint : Pairwise (fun g k : Label => Disjoint (tile g) (tile k)) := by
  intro g k hne
  apply Set.disjoint_left.mpr
  intro x hx hk
  exact hne (chamber_unique x g k hx hk)

theorem regular_covered : regular ⊆ ⋃ g : Label,tile g := by
  intro x hx
  obtain ⟨g,hg⟩ := chamber_exists x hx
  exact mem_iUnion.mpr ⟨g,hg⟩

theorem chamber_regular (x : V) (hx : x∈chamber) : x∈regular := by
  refine ⟨fun i => ne_of_gt (hx.1 i),?_⟩
  intro i j hij
  apply hx.2.injective
  simpa only [abs_of_pos (hx.1 _)] using hij

theorem motion_regular_iff (g : Label) (x : V) : motion g x∈regular ↔ x∈regular := by
  constructor
  · intro hx
    constructor
    · intro i hi
      have hn := hx.1 (g.1.symm i)
      simp [motion_apply,hi] at hn
    · intro i j he
      have he' : |motion g x (g.1.symm i)|=|motion g x (g.1.symm j)| := by
        simpa only [motion_abs,Equiv.apply_symm_apply] using he
      exact g.1.symm.injective (hx.2 he')
  · intro hx
    constructor
    · intro i
      exact mul_ne_zero (sign_ne _) (hx.1 _)
    · intro i j he
      simp only [motion_abs] at he
      exact g.1.injective (hx.2 he)

theorem tiles_eq_regular : (⋃ g : Label,tile g)=regular := by
  apply Subset.antisymm
  · intro x hx
    obtain ⟨g,hg⟩ := mem_iUnion.mp hx
    exact (motion_regular_iff g x).mp (chamber_regular _ hg)
  · exact regular_covered

/-- The maps preserve the actual unit-sphere equation. No metric or surface measure is defined by a count. -/
theorem unit_sphere_preserved (g : Label) (x : V) : radiusSq (motion g x)=1 ↔ radiusSq x=1 := by
  rw [radiusSq_motion]

/-- An actual nonzero unit-sphere point in the chamber, with no tied absolute coordinates. -/
theorem unit_model : ![(6/7 : ℝ),3/7,2/7]∈chamber ∧ radiusSq ![(6/7 : ℝ),3/7,2/7]=1 := by
  constructor
  · constructor
    · intro i; fin_cases i <;> norm_num
    · intro i j hij; fin_cases i <;> fin_cases j <;> norm_num at *
  · norm_num [radiusSq,Fin.sum_univ_succ]

/-- The chamber is a concrete open region given by three strict linear inequalities. -/
theorem chamber_iff (x : V) : x∈chamber ↔ 0<x 2 ∧ x 2<x 1 ∧ x 1<x 0 := by
  constructor
  · intro hx
    exact ⟨hx.1 2,hx.2 (by decide),hx.2 (by decide)⟩
  · rintro ⟨h0,h1,h2⟩
    constructor
    · intro i; fin_cases i <;> dsimp <;> linarith
    · intro i j hij; fin_cases i <;> fin_cases j <;> simp_all <;> linarith

theorem chamber_open : IsOpen chamber := by
  have he : chamber={x : V | 0<x 2} ∩ ({x : V | x 2<x 1} ∩ {x : V | x 1<x 0}) := by
    ext x
    exact chamber_iff x
  rw [he]
  exact (isOpen_lt continuous_const (continuous_apply 2)).inter
    ((isOpen_lt (continuous_apply 2) (continuous_apply 1)).inter
      (isOpen_lt (continuous_apply 1) (continuous_apply 0)))

theorem tile_open (g : Label) : IsOpen (tile g) := chamber_open.preimage (motion g).continuous

/-- Each tile is the actual image under the inverse coordinate motion. -/
theorem tile_image (g : Label) : (motion g).symm '' chamber=tile g := by
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    change motion g ((motion g).symm y)∈chamber
    simpa only [ContinuousLinearEquiv.apply_symm_apply] using hy
  · intro hx
    exact ⟨motion g x,hx,(motion g).symm_apply_apply x⟩

/-- All48 tiles meet the actual quadratic unit sphere in genuine interior points. -/
theorem tile_unit_nonempty (g : Label) : ∃ x∈tile g,radiusSq x=1 := by
  let v : V := ![(6/7 : ℝ),3/7,2/7]
  refine ⟨(motion g).symm v,?_,?_⟩
  · change motion g ((motion g).symm v)∈chamber
    rw [ContinuousLinearEquiv.apply_symm_apply]
    exact unit_model.1
  · have he := radiusSq_motion g ((motion g).symm v)
    rw [ContinuousLinearEquiv.apply_symm_apply] at he
    exact he.symm.trans unit_model.2

/-- Nullity is required only for the explicit finite coordinate walls. The lemma
claims nothing about ambient Lebesgue measure being a sphere surface measure. -/
theorem regular_pull_ae {X : Type*} [MeasurableSpace X] (μ : Measure X) (J : X → V)
    (h0 : ∀ i : Fin 3,μ {x | J x i=0}=0)
    (hp : ∀ i j : Fin 3,i≠j → μ {x | J x i=J x j}=0)
    (hn : ∀ i j : Fin 3,i≠j → μ {x | J x i= -J x j}=0) : ∀ᵐ x ∂μ,J x∈regular := by
  have hz : ∀ᵐ x ∂μ,∀ i : Fin 3,J x i≠0 := by
    rw [ae_all_iff]
    intro i
    rw [ae_iff]
    simpa only [not_not] using h0 i
  have heq : ∀ᵐ x ∂μ,∀ i j : Fin 3,i≠j → J x i≠J x j := by
    simp only [ae_all_iff]
    intro i j hij
    rw [ae_iff]
    simpa only [not_not] using hp i j hij
  have hneg : ∀ᵐ x ∂μ,∀ i j : Fin 3,i≠j → J x i≠ -J x j := by
    simp only [ae_all_iff]
    intro i j hij
    rw [ae_iff]
    simpa only [not_not] using hn i j hij
  filter_upwards [hz,heq,hneg] with x hx he hne
  refine ⟨hx,?_⟩
  intro i j habs
  by_contra hij
  rcases abs_eq_abs.mp habs with h | h
  · exact he i j hij h
  · exact hne i j hij h

theorem regular_ae (μ : Measure V)
    (h0 : ∀ i : Fin 3,μ {x | x i=0}=0)
    (hp : ∀ i j : Fin 3,i≠j → μ {x | x i=x j}=0)
    (hn : ∀ i j : Fin 3,i≠j → μ {x | x i= -x j}=0) : ∀ᵐ x ∂μ,x∈regular := regular_pull_ae μ id h0 hp hn

/-- Concrete coordinate-wall nullity now derives the a.e. chamber coverage and
pairwise disjointness; these are no longer supplied tiling predicates. -/
theorem coordinate_integral_48 (μ : Measure V)
    (hm : ∀ g : Label,MeasurePreserving (motion g).symm.toHomeomorph.toMeasurableEquiv μ μ)
    (h0 : ∀ i : Fin 3,μ {x | x i=0}=0)
    (hp : ∀ i j : Fin 3,i≠j → μ {x | x i=x j}=0)
    (hn : ∀ i j : Fin 3,i≠j → μ {x | x i= -x j}=0)
    (f : V → ℝ) (hi : Integrable f μ)
    (hf : ∀ g : Label,∀ x∈chamber,f ((motion g).symm x)=f x) :
    (∫ x,f x ∂μ)=48*(∫ x in chamber,f x ∂μ) := by
  have hd : Pairwise (fun g k : Label => AEDisjoint μ ((motion g).symm '' chamber) ((motion k).symm '' chamber)) := by
    intro g k hne
    rw [tile_image,tile_image]
    exact (tile_disjoint hne).aedisjoint
  have hc : ∀ᵐ x ∂μ,x∈⋃ g : Label,(motion g).symm '' chamber := by
    simpa only [tile_image,tiles_eq_regular] using regular_ae μ h0 hp hn
  have he := ThinPartChamberBudgets.integral_chambers μ chamber
    (fun g => (motion g).symm.toHomeomorph.toMeasurableEquiv) hm chamber_open.measurableSet hd hc f hi hf
  simpa only [label_card,Nat.cast_ofNat] using he


/-- Source chambers are literal inverse images under the actual three coordinate functions. -/
def sourceChamber {X : Type*} (J : X → V) : Set X := J ⁻¹' chamber

/-- Coordinate equivariance identifies the actual inverse symmetry image with
the coordinate tile. Neither injectivity of J nor coherent group lifts is needed. -/
theorem source_tile_image {X : Type*} (J : X → V) (g : Label) (D : X ≃ X)
    (hD : ∀ x,J (D x)=motion g (J x)) :
    D.symm '' sourceChamber J=J ⁻¹' tile g := by
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    change motion g (J (D.symm y))∈chamber
    rw [← hD,D.apply_symm_apply]
    exact hy
  · intro hx
    refine ⟨D x,?_,D.symm_apply_apply x⟩
    change J (D x)∈chamber
    rw [hD]
    exact hx

/-- The geometric tiling on the source follows from its actual coordinate laws,
with only the explicit zero/equal/opposite-coordinate walls removed. -/
theorem source_tiles {X : Type*} (J : X → V) (D : Label → X ≃ X)
    (hD : ∀ g x,J (D g x)=motion g (J x)) :
    Pairwise (fun g k : Label => Disjoint ((D g).symm '' sourceChamber J) ((D k).symm '' sourceChamber J)) ∧
    (⋃ g : Label,(D g).symm '' sourceChamber J)=J ⁻¹' regular := by
  constructor
  · intro g k hne
    rw [source_tile_image J g (D g) (hD g),source_tile_image J k (D k) (hD k)]
    exact (tile_disjoint hne).preimage J
  · simp_rw [source_tile_image J _ _ (hD _)]
    rw [← preimage_iUnion,tiles_eq_regular]

/-- Actual source coordinate wall nullity and actual coordinate equivariance
supply the entire48-chamber integral, not a tiling-correctness predicate. -/
theorem source_integral_48 {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (J : X → V) (hJ : Measurable J) (D : Label → X ≃ᵐ X)
    (hD : ∀ g x,J (D g x)=motion g (J x))
    (hm : ∀ g,MeasurePreserving (D g).symm μ μ)
    (h0 : ∀ i : Fin 3,μ {x | J x i=0}=0)
    (hp : ∀ i j : Fin 3,i≠j → μ {x | J x i=J x j}=0)
    (hn : ∀ i j : Fin 3,i≠j → μ {x | J x i= -J x j}=0)
    (f : X → ℝ) (hi : Integrable f μ)
    (hf : ∀ g,∀ x∈sourceChamber J,f ((D g).symm x)=f x) :
    (∫ x,f x ∂μ)=48*(∫ x in sourceChamber J,f x ∂μ) := by
  have ht := source_tiles J (fun g => (D g).toEquiv) hD
  have hc : ∀ᵐ x ∂μ,x∈⋃ g : Label,(D g).symm '' sourceChamber J := by
    filter_upwards [regular_pull_ae μ J h0 hp hn] with x hx
    have he : x∈⋃ g : Label,((D g).toEquiv).symm '' sourceChamber J := by
      rw [ht.2]
      exact hx
    exact he
  have he := ThinPartChamberBudgets.integral_chambers μ (sourceChamber J)
    (fun g => (D g).symm) hm (hJ chamber_open.measurableSet)
    (fun g k hne => (ht.1 hne).aedisjoint) hc f hi hf
  simpa only [label_card,Nat.cast_ofNat] using he

/-- The48 labels give48 different actual coordinate motions. -/
theorem motion_injective : Function.Injective motion := by
  intro g k he
  obtain ⟨x,hx,_⟩ := tile_unit_nonempty g
  apply chamber_unique x g k hx
  change motion k x∈chamber
  rw [← he]
  exact hx


section MetricSource
open Bundle
open scoped ContDiff Manifold Bundle UpperHalfPlane
open ThinPartFermi ThinPartEmbeddedCollar ThinPartAmbientCharts
local notation "P" => 𝓘(ℝ,Plane)
local notation "IR" => 𝓘(ℝ,ℝ)
variable {M : Type*} [PseudoEMetricSpace M] [ChartedSpace Plane M] [IsManifold P ω M]
    [MeasurableSpace M] [BorelSpace M] [RiemannianBundle (fun y : M => TangentSpace P y)] [CompactSpace M]
variable (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ) (pr : ℍ → M) (e : Ambient Γ ≃ₜ M)
    (ep : ∀ z,e (ambientProjection Γ z)=pr z) (sm : IsLocalDiffeomorph 𝓘(ℝ,ℂ) P ω pr)
    (hg : ∀ (z : ℍ) (u v : TangentSpace 𝓘(ℝ,ℂ) z),
      inner ℝ (mfderiv 𝓘(ℝ,ℂ) P pr z u) (mfderiv 𝓘(ℝ,ℂ) P pr z v)=
        upperMetric z (ThinPartFermiCovering.realTangent z u) (ThinPartFermiCovering.realTangent z v))
    [IsContMDiffRiemannianBundle P 1 Plane (fun y : M => TangentSpace P y)]
local notation "μ" => ThinPartSourceVolume.metricVolume Γ h e

include h ep sm hg in
/-- Actual coordinate laws and explicit wall nullity now give all three physical
48-chamber budgets. Neither source tiling, volume/integral compatibility, coordinate
injectivity, nor coherent group lifts are assumed. The actual metric/action and
coordinate-wall hypotheses still have to be instantiated for Bolza. -/
theorem source_budget_factors (J : M → V) (hJ : Measurable J)
    (D : Label → Diffeomorph P P M M ω)
    (hD : ∀ g y (u v : TangentSpace P y),inner ℝ (mfderiv P P (D g) y u) (mfderiv P P (D g) y v)=inner ℝ u v)
    (hcoord : ∀ g y,J (D g y)=motion g (J y))
    (h0 : ∀ i : Fin 3,μ {y | J y i=0}=0)
    (hp : ∀ i j : Fin 3,i≠j → μ {y | J y i=J y j}=0)
    (hn : ∀ i j : Fin 3,i≠j → μ {y | J y i= -J y j}=0)
    (phi : Fin 3 → M → ℝ) (hs : ∀ i,ContMDiff P IR ∞ (phi i))
    (he : ∀ g i y,phi i (D g y)=sign (g.2 i)*phi (g.1 i) y) (sigma : ℝ) :
    ThinPartSourceSmooth.trialMass Γ h e Finset.univ phi=48*(∫ y in sourceChamber J,ThinPartChamberBudgets.massDensity phi y ∂μ) ∧
    ThinPartSourceSmooth.trialEnergy Γ h e Finset.univ phi=48*(∫ y in sourceChamber J,ThinPartChamberBudgets.energyDensity Γ h e phi y ∂μ) ∧
    ThinPartSourceSmooth.trialResidual Γ h e Finset.univ phi sigma=48*(∫ y in sourceChamber J,ThinPartChamberBudgets.residualDensity Γ h e phi sigma y ∂μ) := by
  have factor (f : M → ℝ) (hi : Integrable f μ) (hf : ∀ g y,f (D g y)=f y) :
      (∫ y,f y ∂μ)=48*(∫ y in sourceChamber J,f y ∂μ) := by
    let E : Label → M ≃ᵐ M := fun g => (D g).toHomeomorph.toMeasurableEquiv
    have hm (g : Label) : MeasurePreserving (E g) μ μ :=
      ThinPartSourceSymmetry.measurePreserving Γ h pr e ep sm hg (D g) (hD g)
    apply source_integral_48 μ J hJ E hcoord
      (fun g => MeasurePreserving.symm (E g) (hm g)) h0 hp hn f hi
    intro g y hy
    have hh := hf g ((D g).symm y)
    rw [Diffeomorph.apply_symm_apply] at hh
    exact hh.symm
  have hi := ThinPartChamberBudgets.density_integrals Γ h pr e ep sm hg phi hs sigma
  refine ⟨?_,?_,?_⟩
  · rw [← hi.1.2]
    exact factor _ hi.1.1 (fun g y => ThinPartChamberBudgets.mass_invariant
      (D g) phi g.1 (fun i => sign (g.2 i)) (fun i => sign_sq _) (he g) y)
  · rw [← hi.2.1.2]
    exact factor _ hi.2.1.1 (fun g y => ThinPartChamberBudgets.energy_invariant Γ h pr e ep sm hg
      (D g) (hD g) phi hs g.1 (fun i => sign (g.2 i)) (fun i => sign_sq _) (he g) y)
  · rw [← hi.2.2.2]
    exact factor _ hi.2.2.1 (fun g y => ThinPartChamberBudgets.residual_invariant Γ h pr e ep sm hg
      (D g) (hD g) phi hs g.1 (fun i => sign (g.2 i)) (fun i => sign_sq _) (he g) sigma y)
end MetricSource

end Bolza.ThinPartCoordinateChambers
