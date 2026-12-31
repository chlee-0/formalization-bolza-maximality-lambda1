/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThinPartNativeClassification
public import Mathlib.GroupTheory.PresentedGroup

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Bolza.ThinPartSurfaceLift
open Topology Set
open scoped UpperHalfPlane MatrixGroups
open ThinPartUniformizingAction ThinPartIsometryAnalytic

/-- The actual fractional action at a fixed point gives both literal polynomial equations. -/
theorem fixed_equations (a : SL(2,ℝ)) (z : ℍ) (hz : nativeSL2 a z=z) :
    a 0 0*z.re+a 0 1 = z.re*(a 1 0*z.re+a 1 1)-z.im*(a 1 0*z.im) ∧
    a 0 0*z.im = z.re*(a 1 0*z.im)+z.im*(a 1 0*z.re+a 1 1) := by
  have hh := congrArg (fun w : ℍ => (w : ℂ)) hz
  change ((a • z : ℍ) : ℂ) = (z : ℂ) at hh
  rw [UpperHalfPlane.coe_specialLinearGroup_apply] at hh
  have he := (div_eq_iff (UpperHalfPlane.denom_ne_zero (Matrix.SpecialLinearGroup.mapGL ℝ a) z)).mp hh
  constructor
  · simpa [UpperHalfPlane.denom,Complex.mul_re,Complex.mul_im] using congrArg Complex.re he
  · simpa [UpperHalfPlane.denom,Complex.mul_re,Complex.mul_im] using congrArg Complex.im he

/-- The actual native action has exactly the two central sign matrices as its kernel. -/
theorem kernel_iff (a : SL(2,ℝ)) : nativeSL2 a=1 ↔ a=1 ∨ a=-1 := by
  constructor
  · intro ha
    have hz (z : ℍ) : nativeSL2 a z=z := by rw [ha]; rfl
    obtain ⟨h1,h2⟩ := fixed_equations a UpperHalfPlane.I (hz _)
    obtain ⟨h3,h4⟩ := fixed_equations a highAnchor (hz _)
    change a 0 0*0+a 0 1 = 0*(a 1 0*0+a 1 1)-1*(a 1 0*1) at h1
    change a 0 0*1 = 0*(a 1 0*1)+1*(a 1 0*0+a 1 1) at h2
    change a 0 0*0+a 0 1 = 0*(a 1 0*0+a 1 1)-2*(a 1 0*2) at h3
    have hb : a 0 1=0 := by linarith
    have hc : a 1 0=0 := by linarith
    have hd : a 1 1=a 0 0 := by linarith
    have hs : (a 0 0)^2=(1:ℝ)^2 := by
      have hh := ThinPartHyperbolicNormalForm.determinant a
      rw [hb,hc,hd] at hh
      nlinarith
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs with hp | hn
    · left
      apply Subtype.ext
      ext i j
      fin_cases i <;> fin_cases j <;> simp [hb,hc,hd,hp]
    · right
      apply Subtype.ext
      ext i j
      fin_cases i <;> fin_cases j <;> simp [hb,hc,hd,hn]
  · rintro (rfl|rfl)
    · exact map_one nativeSL2
    · exact nativeSL2_neg_one

/-- Any two actual matrix representatives of the same native action differ only by sign. -/
theorem same_action_iff (a b : SL(2,ℝ)) : nativeSL2 a=nativeSL2 b ↔ a=b ∨ a=-b := by
  constructor
  · intro hab
    have hk : nativeSL2 (a*b⁻¹)=1 := by rw [map_mul,map_inv,hab,mul_inv_cancel]
    rcases (kernel_iff _).mp hk with hp | hn
    · exact Or.inl (mul_inv_eq_one.mp hp)
    · right
      calc
        a = (a*b⁻¹)*b := by group
        _ = -b := by rw [hn,neg_mul,one_mul]
  · rintro (rfl|rfl)
    · rfl
    · exact nativeSL2_neg b

/-- A literal group commutator, with the convention a*b*a^-1*b^-1. -/
def comm {G : Type*} [Group G] (a b : G) : G := a*b*a⁻¹*b⁻¹

/-- The actual genus-two presentation word on its four generators. -/
def relation {G : Type*} [Group G] (a : Fin 4 → G) : G := comm (a 0) (a 1)*comm (a 2) (a 3)

theorem relation_map {G H : Type*} [Group G] [Group H] (f : G →* H) (a : Fin 4 → G) :
    f (relation a) = relation (fun i => f (a i)) := by simp [relation,comm]

theorem comm_sign (a b : SL(2,ℝ)) : comm (-a) b=comm a b ∧ comm a (-b)=comm a b := by
  constructor <;> simp [comm]

/-- Signs of individual generator lifts cannot change the commutator word. -/
theorem relation_sign_independent (a b : Fin 4 → SL(2,ℝ))
    (ha : ∀ i, nativeSL2 (a i)=nativeSL2 (b i)) : relation a=relation b := by
  have hc (i j : Fin 4) : comm (a i) (a j)=comm (b i) (b j) := by
    rcases (same_action_iff _ _).mp (ha i) with hi | hi
    · rcases (same_action_iff _ _).mp (ha j) with hj | hj
      · exact congrArg₂ comm hi hj
      · rw [hi,hj]
        exact (comm_sign _ _).2
    · rcases (same_action_iff _ _).mp (ha j) with hj | hj
      · rw [hi,hj]
        exact (comm_sign _ _).1
      · rw [hi,hj]
        exact ((comm_sign _ _).1).trans ((comm_sign _ _).2)
  exact congrArg₂ (·*·) (hc 0 1) (hc 2 3)

/-- One explicit relator in the actual free group, not an assumed surface correctness predicate. -/
def word : FreeGroup (Fin 4) := relation FreeGroup.of

def rels : Set (FreeGroup (Fin 4)) := {word}

/-- The infinite presented group used by the algebraic genus-two adapter.
No identification with an actual topological surface is assumed by its definition. -/
abbrev SurfaceGroup := PresentedGroup rels

def generator (i : Fin 4) : SurfaceGroup := PresentedGroup.of i

/-- The relator actually holds in the complete presented group. -/
theorem generator_relation : relation generator=1 := by
  have hh := PresentedGroup.one_of_mem (rels := rels) (show word∈rels from rfl)
  simpa [word,relation,comm,generator,PresentedGroup.of] using hh

/-- Any specified native representation sends the entire actual surface relator to the identity. -/
theorem representation_relation (ρ : SurfaceGroup →* (ℍ ≃ᵢ ℍ)) :
    relation (fun i => ρ (generator i))=1 := by
  rw [← relation_map, generator_relation,map_one]

/-- Arbitrary elementwise lifts yield one exact central sign, not automatically the positive sign. -/
theorem relation_dichotomy (ρ : SurfaceGroup →* (ℍ ≃ᵢ ℍ))
    (a : Fin 4 → SL(2,ℝ)) (ha : ∀ i, nativeSL2 (a i)=ρ (generator i)) :
    relation a=1 ∨ relation a=-1 := by
  apply (kernel_iff _).mp
  rw [relation_map]
  have he : (fun i => nativeSL2 (a i)) = fun i => ρ (generator i) := funext ha
  rw [he,representation_relation]

/-- The actual presented-group universal property constructs a coherent matrix homomorphism. -/
def matrixLift (a : Fin 4 → SL(2,ℝ)) (hr : relation a=1) : SurfaceGroup →* SL(2,ℝ) :=
  PresentedGroup.toGroup (f := a) (by
    intro r hr'
    have he : r=word := hr'
    subst r
    simpa [word,relation,comm] using hr)

theorem matrixLift_generator (a : Fin 4 → SL(2,ℝ)) (hr : relation a=1) (i : Fin 4) :
    matrixLift a hr (generator i)=a i := PresentedGroup.toGroup.of _

/-- Projection intertwines the complete actual matrix homomorphism with the native representation. -/
theorem matrixLift_native (ρ : SurfaceGroup →* (ℍ ≃ᵢ ℍ))
    (a : Fin 4 → SL(2,ℝ)) (ha : ∀ i, nativeSL2 (a i)=ρ (generator i)) (hr : relation a=1) :
    nativeSL2.comp (matrixLift a hr)=ρ := by
  apply PresentedGroup.ext
  intro i
  change nativeSL2 (matrixLift a hr (generator i))=ρ (generator i)
  rw [matrixLift_generator,ha]

/-- Coherent lifting is equivalent to the literal positive matrix relator for any chosen lifts.
The necessity uses sign independence, so rechoosing signs cannot repair a negative relator. -/
theorem lift_iff_relation (ρ : SurfaceGroup →* (ℍ ≃ᵢ ℍ))
    (a : Fin 4 → SL(2,ℝ)) (ha : ∀ i, nativeSL2 (a i)=ρ (generator i)) :
    (∃ s : SurfaceGroup →* SL(2,ℝ), nativeSL2.comp s=ρ) ↔ relation a=1 := by
  constructor
  · rintro ⟨s,hs⟩
    have he : relation a=relation (fun i => s (generator i)) := relation_sign_independent _ _ (by
      intro i
      rw [ha]
      exact (congrArg (fun f : SurfaceGroup →* (ℍ ≃ᵢ ℍ) => f (generator i)) hs).symm)
    rw [he,← relation_map,generator_relation,map_one]
  · intro hr
    exact ⟨matrixLift a hr,matrixLift_native ρ a ha hr⟩

/-- Transfer the constructed homomorphism across an actual whole-group presentation isomorphism. -/
def groupLift (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (e : SurfaceGroup ≃* Γ)
    (a : Fin 4 → SL(2,ℝ)) (hr : relation a=1) : Γ →* SL(2,ℝ) :=
  (matrixLift a hr).comp e.symm.toMonoidHom

theorem groupLift_native (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (e : SurfaceGroup ≃* Γ)
    (a : Fin 4 → SL(2,ℝ)) (ha : ∀ i, nativeSL2 (a i)=(e (generator i) : ℍ ≃ᵢ ℍ))
    (hr : relation a=1) (g : Γ) : nativeSL2 (groupLift Γ e a hr g)=(g : ℍ ≃ᵢ ℍ) := by
  have he := matrixLift_native (Γ.subtype.comp e.toMonoidHom) a ha hr
  have hh := congrArg (fun f : SurfaceGroup →* (ℍ ≃ᵢ ℍ) => f (e.symm g)) he
  simpa [groupLift] using hh

/-- The exact finite generator relator reaches the derived native thin endpoint, preserving full H1. -/
theorem firstValue_thin (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : ThinPartAmbientCharts.LocalDisjoint Γ)
    [CompactSpace (ThinPartEmbeddedCollar.Ambient Γ)] (e : SurfaceGroup ≃* Γ)
    (a : Fin 4 → SL(2,ℝ)) (ha : ∀ i, nativeSL2 (a i)=(e (generator i) : ℍ ≃ᵢ ℍ))
    (hr : relation a=1) (A : ThinPartAmbientL2.Cover Γ h)
    (hsys : ThinPartAmbientLengthMetric.rectifiableSystole Γ h (groups_analytic Γ) ≤ ENNReal.ofReal (31/20))
    (harea : (ThinPartAmbientVolume.metricVolume Γ h).real univ=4*Real.pi) :
    letI := finite_volume Γ h (groups_analytic Γ)
    ThinPartAmbientEigenspaces.firstValue A (groups_analytic Γ) < 3823719/1000000 :=
  ThinPartCoherentLift.firstValue_thin Γ h (groupLift Γ e a hr) (groupLift_native Γ e a ha hr) A hsys harea

/-- A literal nonidentity matrix family supplies a complete infinite presented-group lift. -/
def cyclicGenerators (i : Fin 4) : SL(2,ℝ) := if i=0 then periodMatrix 1 else 1

theorem cyclic_relation : relation cyclicGenerators=1 := by
  simp [relation,comm,cyclicGenerators]

/-- The negative central relator rules out every coherent lift, not only the selected matrices. -/
theorem negative_obstruction (ρ : SurfaceGroup →* (ℍ ≃ᵢ ℍ))
    (a : Fin 4 → SL(2,ℝ)) (ha : ∀ i, nativeSL2 (a i)=ρ (generator i))
    (hn : relation a=-1) : ¬∃ s : SurfaceGroup →* SL(2,ℝ), nativeSL2.comp s=ρ := by
  intro hs
  have hp := (lift_iff_relation ρ a ha).mp hs
  have hh : (1 : SL(2,ℝ))=-1 := hp.symm.trans hn
  have hz := congrArg (fun k : SL(2,ℝ) => k 0 0) hh
  norm_num at hz

/-- The constructed complete presented-group lift has a genuinely infinite-order generator. -/
theorem genuine_cyclic_surface_lift :
    ∃ s : SurfaceGroup →* SL(2,ℝ), nativeSL2 (s (generator 0)) ≠ 1 ∧
      ¬ IsOfFinOrder (generator 0) := by
  let s := matrixLift cyclicGenerators cyclic_relation
  have hs : s (generator 0)=periodMatrix 1 := by
    rw [matrixLift_generator]
    simp [cyclicGenerators]
  refine ⟨s,?_,?_⟩
  · rw [hs]
    exact ThinPartCoherentLift.genuine_period.1
  · intro hf
    have hh := (nativeSL2.comp s).isOfFinOrder hf
    change IsOfFinOrder (nativeSL2 (s (generator 0))) at hh
    rw [hs] at hh
    exact ThinPartCoherentLift.genuine_period.2 hh

/-- Four explicit determinant-one real matrices with a negative central genus-two relator. -/
def negativeA : SL(2,ℝ) := ⟨!![2,1;1,1],by norm_num⟩
def negativeB : SL(2,ℝ) := ⟨!![2,-1;-1,1],by norm_num⟩
def negativeC : SL(2,ℝ) := ⟨!![2,0;0,1/2],by norm_num⟩
def negativeD : SL(2,ℝ) := ⟨!![1,-2;0,1],by norm_num⟩

def negativeGenerators (i : Fin 4) : SL(2,ℝ) := ![negativeA,negativeB,negativeC,negativeD] i

/-- Exact rational matrix arithmetic, not numerical evidence, gives the negative sign. -/
theorem negative_relation : relation negativeGenerators=-1 := by
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [relation,comm,negativeGenerators,negativeA,negativeB,negativeC,negativeD,
      Matrix.SpecialLinearGroup.SL2_inv_expl,Matrix.mul_apply,Matrix.vecMul,dotProduct,Fin.sum_univ_two]

/-- The negative central matrix is actually invisible to the native action. -/
theorem negative_native_relation : relation (fun i => nativeSL2 (negativeGenerators i))=1 := by
  rw [← relation_map,negative_relation,nativeSL2_neg_one]

/-- An actual homomorphism on the entire genus-two presented group with a nonlifting sign. -/
def negativeRepresentation : SurfaceGroup →* (ℍ ≃ᵢ ℍ) :=
  PresentedGroup.toGroup (f := fun i => nativeSL2 (negativeGenerators i)) (by
    intro r hr
    have he : r=word := hr
    subst r
    simpa [word,relation,comm] using negative_native_relation)

theorem negativeRepresentation_generator (i : Fin 4) :
    negativeRepresentation (generator i)=nativeSL2 (negativeGenerators i) :=
  PresentedGroup.toGroup.of _

/-- Even an actual native representation of the complete genus-two presentation need not lift.
No faithful cocompact geometric surface action is asserted for this example. -/
theorem genuine_negative_no_lift :
    ¬∃ s : SurfaceGroup →* SL(2,ℝ), nativeSL2.comp s=negativeRepresentation :=
  negative_obstruction negativeRepresentation negativeGenerators
    (fun i => (negativeRepresentation_generator i).symm) negative_relation

/-- Every vector in the negative-sign representation still has an actual SL2 action representative. -/
theorem negative_elementwise (x : SurfaceGroup) :
    ∃ a : SL(2,ℝ), nativeSL2 a=negativeRepresentation x := by
  obtain ⟨w,rfl⟩ := PresentedGroup.mk_surjective rels x
  have he : nativeSL2.comp (FreeGroup.lift negativeGenerators) =
      negativeRepresentation.comp (PresentedGroup.mk rels) := by
    apply FreeGroup.ext_hom
    intro i
    change nativeSL2 (FreeGroup.lift negativeGenerators (FreeGroup.of i)) =
      negativeRepresentation (generator i)
    rw [FreeGroup.lift_apply_of,negativeRepresentation_generator]
  exact ⟨FreeGroup.lift negativeGenerators w,
    congrArg (fun f : FreeGroup (Fin 4) →* (ℍ ≃ᵢ ℍ) => f w) he⟩

/-- This concrete nonlifting representation has strictly positive actual Jacobians everywhere. -/
theorem negative_all_positive (x : SurfaceGroup) (p : ThinPartFermi.Plane) :
    0 < ThinPartSourceOrientation.jacobian
      (ThinPartNativeClassification.fermiMap (negativeRepresentation x)) p := by
  obtain ⟨a,ha⟩ := negative_elementwise x
  rw [← ha]
  exact ThinPartNativeClassification.nativeSL2_jacobian_pos a p

/-- The negative example cannot satisfy the compact free-action hypotheses of the physical route. -/
theorem negative_not_compact_free :
    ¬ (ThinPartAmbientCharts.LocalDisjoint negativeRepresentation.range ∧
      CompactSpace (ThinPartEmbeddedCollar.Ambient negativeRepresentation.range)) := by
  rintro ⟨hd,hc⟩
  letI := hc
  have hn : nativeSL2 negativeD ≠ 1 := by
    intro he
    have hh := (fixed_equations negativeD UpperHalfPlane.I (by rw [he]; rfl)).1
    norm_num [negativeD] at hh
  have hm : nativeSL2 negativeD ∈ negativeRepresentation.range := by
    refine ⟨generator 3,?_⟩
    rw [negativeRepresentation_generator]
    rfl
  have ht := ThinPartCoherentLift.compact_trace negativeRepresentation.range hd negativeD hm hn
  norm_num [ThinPartHyperbolicNormalForm.trace,negativeD] at ht

end Bolza.ThinPartSurfaceLift
