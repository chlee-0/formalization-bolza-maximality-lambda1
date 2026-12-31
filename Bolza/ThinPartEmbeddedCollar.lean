/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThinPartFermiWeakGradient
public import Mathlib.Algebra.Group.Subgroup.Ker

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Bolza.ThinPartEmbeddedCollar
open Topology MeasureTheory
open scoped UpperHalfPlane
open ThinPartFermi ThinPartFermiQuotient
variable (ell : ℝ) [NeZero ell]

/-- The actual native hyperbolic isometry implementing a Fermi angular translation. -/
def shiftEquiv (t : ℝ) : ℍ ≃ᵢ ℍ where
  toFun := shift ell t
  invFun := shift ell (-t)
  left_inv z := by rw [← shift_add ell (NeZero.ne ell),neg_add_cancel,shift_zero ell (NeZero.ne ell)]
  right_inv z := by rw [← shift_add ell (NeZero.ne ell),add_neg_cancel,shift_zero ell (NeZero.ne ell)]
  isometry_toFun := shift_isometry ell t

theorem shiftEquiv_apply (t : ℝ) (z : ℍ) : shiftEquiv ell t z = shift ell t z := rfl

/-- The cyclic dilation subgroup is constructed as the actual integer translation range. -/
def integerDilation : Multiplicative ℤ →* (ℍ ≃ᵢ ℍ) where
  toFun n := shiftEquiv ell ((Multiplicative.toAdd n : ℤ) : ℝ)
  map_one' := by
    apply IsometryEquiv.ext
    intro z
    rw [shiftEquiv_apply]
    simpa only [toAdd_one,Int.cast_zero,IsometryEquiv.coe_one,id_eq] using shift_zero ell (NeZero.ne ell) z
  map_mul' m n := by
    apply IsometryEquiv.ext
    intro z
    change shift ell ((Multiplicative.toAdd m+Multiplicative.toAdd n : ℤ) : ℝ) z =
      shift ell ((Multiplicative.toAdd m : ℤ) : ℝ) (shift ell ((Multiplicative.toAdd n : ℤ) : ℝ) z)
    rw [Int.cast_add,shift_add ell (NeZero.ne ell)]

def periodGroup : Subgroup (ℍ ≃ᵢ ℍ) := (integerDilation ell).range

theorem periodGroup_iff (g : ℍ ≃ᵢ ℍ) :
    g ∈ periodGroup ell ↔ ∃ n : ℤ, g = shiftEquiv ell n := by
  constructor
  · rintro ⟨n,hn⟩
    exact ⟨Multiplicative.toAdd n,hn.symm⟩
  · rintro ⟨n,rfl⟩
    exact ⟨Multiplicative.ofAdd n,rfl⟩

/-- The ambient space is the actual orbit quotient of hyperbolic isometries. -/
def ambientOrbit (Γ : Subgroup (ℍ ≃ᵢ ℍ)) : Setoid ℍ where
  r z u := ∃ g : Γ, (g : ℍ ≃ᵢ ℍ) z = u
  iseqv := ⟨fun z => ⟨1,rfl⟩,by
    rintro z u ⟨g,hg⟩
    refine ⟨g⁻¹,?_⟩
    change (g : ℍ ≃ᵢ ℍ).symm u = z
    rw [← hg]
    exact (g : ℍ ≃ᵢ ℍ).symm_apply_apply z,by
    rintro z u v ⟨g,hg⟩ ⟨h,hh⟩
    refine ⟨h*g,?_⟩
    change (h : ℍ ≃ᵢ ℍ) ((g : ℍ ≃ᵢ ℍ) z) = v
    rw [hg,hh]⟩

abbrev Ambient (Γ : Subgroup (ℍ ≃ᵢ ℍ)) := Quotient (ambientOrbit Γ)

def ambientProjection (Γ : Subgroup (ℍ ≃ᵢ ℍ)) : ℍ → Ambient Γ := Quotient.mk (ambientOrbit Γ)

theorem ambientProjection_eq_iff (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (z u : ℍ) :
    ambientProjection Γ z = ambientProjection Γ u ↔ ∃ g : Γ, (g : ℍ ≃ᵢ ℍ) z = u := Quotient.eq

theorem ambientProjection_continuous (Γ : Subgroup (ℍ ≃ᵢ ℍ)) : Continuous (ambientProjection Γ) :=
  continuous_quotient_mk'

theorem ambientProjection_open (Γ : Subgroup (ℍ ≃ᵢ ℍ)) : IsOpenMap (ambientProjection Γ) := by
  intro U hU
  apply (isQuotientMap_quotient_mk' (s := ambientOrbit Γ)).isCoinducing.isOpen_preimage.mp
  have he : ambientProjection Γ ⁻¹' (ambientProjection Γ '' U) =
      ⋃ g : Γ, (g : ℍ ≃ᵢ ℍ) '' U := by
    ext z
    constructor
    · rintro ⟨u,hu,he⟩
      obtain ⟨g,hg⟩ := (ambientProjection_eq_iff Γ u z).mp he
      exact Set.mem_iUnion.mpr ⟨g,u,hu,hg⟩
    · intro hz
      obtain ⟨g,u,hu,hg⟩ := Set.mem_iUnion.mp hz
      exact ⟨u,hu,(ambientProjection_eq_iff Γ u z).mpr ⟨g,hg⟩⟩
  change IsOpen (ambientProjection Γ ⁻¹' (ambientProjection Γ '' U))
  rw [he]
  exact isOpen_iUnion (fun g => (g : ℍ ≃ᵢ ℍ).toHomeomorph.isOpenMap U hU)

/-- Inclusion of the primitive cyclic group descends the actual cylinder into the ambient quotient. -/
def ambientMap (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (hΓ : periodGroup ell ≤ Γ) : Space ell → Ambient Γ :=
  Quotient.lift (ambientProjection Γ) (by
    intro z u h
    obtain ⟨n,hn⟩ := (project_eq_iff ell (NeZero.ne ell) z u).mp h
    apply (ambientProjection_eq_iff Γ z u).mpr
    exact ⟨⟨shiftEquiv ell n,hΓ ((periodGroup_iff ell _).mpr ⟨n,rfl⟩)⟩,hn.symm⟩)

theorem ambientMap_mk (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (hΓ : periodGroup ell ≤ Γ) (z : ℍ) :
    ambientMap ell Γ hΓ (quotientMap ell z) = ambientProjection Γ z := rfl

theorem ambientMap_continuous (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (hΓ : periodGroup ell ≤ Γ) :
    Continuous (ambientMap ell Γ hΓ) := by
  apply (quotientMap_openQuotient ell (NeZero.ne ell)).isQuotientMap.continuous_iff.mpr
  exact ambientProjection_continuous Γ

theorem ambientMap_open (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (hΓ : periodGroup ell ≤ Γ) :
    IsOpenMap (ambientMap ell Γ hΓ) :=
  (quotientMap_openQuotient ell (NeZero.ne ell)).isOpenMap_iff.mpr (ambientProjection_open Γ)

/-- The literal Fermi strip upstairs; no surface collar is assumed in this definition. -/
def upperStrip (W : ℝ) : Set ℍ := {z | -W < ThinPartFermi.radius z ∧ ThinPartFermi.radius z < W}

def strip (W : ℝ) : Set (Space ell) :=
  {q | -W < ThinPartFermiRiemannian.radius ell q ∧ ThinPartFermiRiemannian.radius ell q < W}

theorem upperStrip_open (W : ℝ) : IsOpen (upperStrip W) := by
  have hc : Continuous ThinPartFermi.radius := continuous_fst.comp (inverse_continuous 1)
  exact isOpen_Ioo.preimage hc

theorem strip_open (W : ℝ) : IsOpen (strip ell W) :=
  isOpen_Ioo.preimage (ThinPartFermiRiemannian.radius_analytic ell).continuous

theorem radius_mk (z : ℍ) : ThinPartFermiRiemannian.radius ell (quotientMap ell z) = ThinPartFermi.radius z := rfl

theorem strip_preimage (W : ℝ) : quotientMap ell ⁻¹' strip ell W = upperStrip W := rfl

/-- Exact classical collar input: noncyclic translates of the actual strip are disjoint.
This input still requires the geometric collar lemma on the intended surface. -/
def Separated (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (W : ℝ) : Prop :=
  ∀ g : ℍ ≃ᵢ ℍ, g ∈ Γ → g ∉ periodGroup ell → Disjoint (g '' upperStrip W) (upperStrip W)

def collarMap (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (hΓ : periodGroup ell ≤ Γ) (W : ℝ) :
    strip ell W → Ambient Γ := fun q => ambientMap ell Γ hΓ q.val

theorem collarMap_continuous (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (hΓ : periodGroup ell ≤ Γ) (W : ℝ) :
    Continuous (collarMap ell Γ hΓ W) := (ambientMap_continuous ell Γ hΓ).comp continuous_subtypeVal

theorem collarMap_open (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (hΓ : periodGroup ell ≤ Γ) (W : ℝ) :
    IsOpenMap (collarMap ell Γ hΓ W) :=
  (ambientMap_open ell Γ hΓ).comp (strip_open ell W).isOpenMap_subtypeVal

/-- Strip separation derives actual injectivity of the constructed quotient collar. -/
theorem collarMap_injective (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (hΓ : periodGroup ell ≤ Γ) (W : ℝ)
    (hsep : Separated ell Γ W) : Function.Injective (collarMap ell Γ hΓ W) := by
  intro p q hpq
  obtain ⟨z,hz⟩ := quotientMap_surjective ell p.val
  obtain ⟨u,hu⟩ := quotientMap_surjective ell q.val
  have hzS : z ∈ upperStrip W := by
    change quotientMap ell z ∈ strip ell W
    rw [hz]; exact p.property
  have huS : u ∈ upperStrip W := by
    change quotientMap ell u ∈ strip ell W
    rw [hu]; exact q.property
  have he : ambientProjection Γ z = ambientProjection Γ u := by
    simpa only [collarMap,← hz,← hu,ambientMap_mk] using hpq
  obtain ⟨g,hg⟩ := (ambientProjection_eq_iff Γ z u).mp he
  have hgP : (g : ℍ ≃ᵢ ℍ) ∈ periodGroup ell := by
    by_contra hn
    exact Set.disjoint_left.mp (hsep g g.property hn) ⟨z,hzS,hg⟩ huS
  obtain ⟨n,hn⟩ := (periodGroup_iff ell g).mp hgP
  apply Subtype.ext
  rw [← hz,← hu]
  apply (quotientMap_eq_iff ell (NeZero.ne ell) z u).mpr
  rw [hn] at hg
  change shift ell n z = u at hg
  exact ⟨n,hg.symm⟩

theorem collar_openEmbedding (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (hΓ : periodGroup ell ≤ Γ) (W : ℝ)
    (hsep : Separated ell Γ W) : IsOpenEmbedding (collarMap ell Γ hΓ W) :=
  IsOpenEmbedding.of_continuous_injective_isOpenMap (collarMap_continuous ell Γ hΓ W)
    (collarMap_injective ell Γ hΓ W hsep) (collarMap_open ell Γ hΓ W)

def collarHomeomorph (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (hΓ : periodGroup ell ≤ Γ) (W : ℝ)
    (hsep : Separated ell Γ W) : strip ell W ≃ₜ Set.range (collarMap ell Γ hΓ W) :=
  (collar_openEmbedding ell Γ hΓ W hsep).isEmbedding.toHomeomorph

theorem collar_range (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (hΓ : periodGroup ell ≤ Γ) (W : ℝ) :
    Set.range (collarMap ell Γ hΓ W) = ambientProjection Γ '' upperStrip W := by
  ext y
  constructor
  · rintro ⟨q,rfl⟩
    obtain ⟨z,hz⟩ := quotientMap_surjective ell q.val
    refine ⟨z,?_,?_⟩
    · change quotientMap ell z ∈ strip ell W
      rw [hz]; exact q.property
    · rw [← ambientMap_mk ell Γ hΓ z,hz]; rfl
  · rintro ⟨z,hz,rfl⟩
    exact ⟨⟨quotientMap ell z,hz⟩,rfl⟩

theorem collar_range_open (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (hΓ : periodGroup ell ≤ Γ) (W : ℝ) :
    IsOpen (Set.range (collarMap ell Γ hΓ W)) := by
  rw [collar_range]
  exact ambientProjection_open Γ _ (upperStrip_open W)

/-- The cyclic native hyperbolic model genuinely satisfies the stated separation input. -/
theorem cyclic_separated (W : ℝ) : Separated ell (periodGroup ell) W := by
  intro g hg hn
  exact (hn hg).elim

theorem ambientMap_surjective (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (hΓ : periodGroup ell ≤ Γ) :
    Function.Surjective (ambientMap ell Γ hΓ) := by
  intro q
  obtain ⟨z,rfl⟩ := Quotient.mk_surjective q
  exact ⟨quotientMap ell z,rfl⟩

theorem cyclicMap_injective :
    Function.Injective (ambientMap ell (periodGroup ell) le_rfl) := by
  intro p q hpq
  obtain ⟨z,rfl⟩ := quotientMap_surjective ell p
  obtain ⟨u,rfl⟩ := quotientMap_surjective ell q
  obtain ⟨g,hg⟩ := (ambientProjection_eq_iff (periodGroup ell) z u).mp hpq
  obtain ⟨n,hn⟩ := (periodGroup_iff ell g).mp g.property
  apply (quotientMap_eq_iff ell (NeZero.ne ell) z u).mpr
  rw [hn] at hg
  change shift ell n z = u at hg
  exact ⟨n,hg.symm⟩

/-- The native cyclic model is genuinely the preceding complete hyperbolic cylinder. -/
def cyclicHomeomorph : Space ell ≃ₜ Ambient (periodGroup ell) :=
  (IsOpenEmbedding.of_continuous_injective_isOpenMap
    (ambientMap_continuous ell (periodGroup ell) le_rfl) (cyclicMap_injective ell)
    (ambientMap_open ell (periodGroup ell) le_rfl)).isEmbedding.toHomeomorphOfSurjective
      (ambientMap_surjective ell (periodGroup ell) le_rfl)

theorem cyclicHausdorff : T2Space (Ambient (periodGroup ell)) := by
  letI := hausdorff ell (NeZero.ne ell)
  exact (cyclicHomeomorph ell).symm.isEmbedding.t2Space

/-- Compact support inside the open collar remains compact when restricted to that collar. -/
theorem restriction_compact (W : ℝ) (f : Space ell → ℝ) (hc : HasCompactSupport f)
    (hs : tsupport f ⊆ strip ell W) :
    HasCompactSupport (fun q : strip ell W => f q.val) := by
  letI := hausdorff ell (NeZero.ne ell)
  have hK : IsCompact ((Subtype.val : strip ell W → Space ell) ⁻¹' tsupport f) :=
    Topology.IsInducing.subtypeVal.isCompact_preimage' hc (by simpa only [Subtype.range_coe] using hs)
  apply HasCompactSupport.of_support_subset_isCompact hK
  intro q hq
  exact subset_tsupport f hq

/-- Pull back the literal function through the constructed embedded collar inverse. -/
def collarFunction (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (hΓ : periodGroup ell ≤ Γ) (W : ℝ)
    (hsep : Separated ell Γ W) (f : Space ell → ℝ) : Set.range (collarMap ell Γ hΓ W) → ℝ :=
  fun y => f ((collarHomeomorph ell Γ hΓ W hsep).symm y).val

/-- An actual scalar zero extension on the ambient hyperbolic orbit quotient. -/
def zeroExtension (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (hΓ : periodGroup ell ≤ Γ) (W : ℝ)
    (hsep : Separated ell Γ W) (f : Space ell → ℝ) : Ambient Γ → ℝ :=
  Subtype.val.extend (collarFunction ell Γ hΓ W hsep f) 0

theorem zeroExtension_apply (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (hΓ : periodGroup ell ≤ Γ) (W : ℝ)
    (hsep : Separated ell Γ W) (f : Space ell → ℝ) (q : strip ell W) :
    zeroExtension ell Γ hΓ W hsep f (collarMap ell Γ hΓ W q) = f q.val := by
  change (Subtype.val.extend (collarFunction ell Γ hΓ W hsep f) 0)
    ((collarHomeomorph ell Γ hΓ W hsep q : Set.range (collarMap ell Γ hΓ W)) : Ambient Γ) = _
  rw [Subtype.val_injective.extend_apply]
  unfold collarFunction
  rw [(collarHomeomorph ell Γ hΓ W hsep).symm_apply_apply]

theorem zeroExtension_outside (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (hΓ : periodGroup ell ≤ Γ) (W : ℝ)
    (hsep : Separated ell Γ W) (f : Space ell → ℝ) (y : Ambient Γ)
    (hy : y ∉ Set.range (collarMap ell Γ hΓ W)) : zeroExtension ell Γ hΓ W hsep f y = 0 := by
  unfold zeroExtension
  rw [Function.extend_apply' _ _ _ ?_]
  · rfl
  · rintro ⟨q,hq⟩
    exact hy (hq ▸ q.property)

theorem collarFunction_compact (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (hΓ : periodGroup ell ≤ Γ) (W : ℝ)
    (hsep : Separated ell Γ W) (f : Space ell → ℝ) (hc : HasCompactSupport f)
    (hs : tsupport f ⊆ strip ell W) : HasCompactSupport (collarFunction ell Γ hΓ W hsep f) :=
  (restriction_compact ell W f hc hs).comp_isClosedEmbedding
    (collarHomeomorph ell Γ hΓ W hsep).symm.isClosedEmbedding

/-- Hausdorffness is a separate ambient input, supplied for example by a proper surface action. -/
theorem zeroExtension_compact (Γ : Subgroup (ℍ ≃ᵢ ℍ)) [T2Space (Ambient Γ)]
    (hΓ : periodGroup ell ≤ Γ) (W : ℝ) (hsep : Separated ell Γ W)
    (f : Space ell → ℝ) (hc : HasCompactSupport f) (hs : tsupport f ⊆ strip ell W) :
    HasCompactSupport (zeroExtension ell Γ hΓ W hsep f) :=
  (collarFunction_compact ell Γ hΓ W hsep f hc hs).extend_zero continuous_subtypeVal

theorem zeroExtension_continuous (Γ : Subgroup (ℍ ≃ᵢ ℍ)) [T2Space (Ambient Γ)]
    (hΓ : periodGroup ell ≤ Γ) (W : ℝ) (hsep : Separated ell Γ W)
    (f : Space ell → ℝ) (hf : Continuous f) (hc : HasCompactSupport f) (hs : tsupport f ⊆ strip ell W) :
    Continuous (zeroExtension ell Γ hΓ W hsep f) :=
  HasCompactSupport.continuous_extend_zero (collar_range_open ell Γ hΓ W)
    ((hf.comp continuous_subtypeVal).comp (collarHomeomorph ell Γ hΓ W hsep).symm.continuous)
    (collarFunction_compact ell Γ hΓ W hsep f hc hs)

/-- Closed support of the actual ambient extension stays inside the open embedded collar. -/
theorem zeroExtension_tsupport (Γ : Subgroup (ℍ ≃ᵢ ℍ)) [T2Space (Ambient Γ)]
    (hΓ : periodGroup ell ≤ Γ) (W : ℝ) (hsep : Separated ell Γ W)
    (f : Space ell → ℝ) (hc : HasCompactSupport f) (hs : tsupport f ⊆ strip ell W) :
    tsupport (zeroExtension ell Γ hΓ W hsep f) ⊆ Set.range (collarMap ell Γ hΓ W) :=
  ((collarFunction_compact ell Γ hΓ W hsep f hc hs).tsupport_extend_zero_subset
    continuous_subtypeVal).trans (Subtype.coe_image_subset _ _)

/-- Arbitrary literal radial zero extensions have compact support on the quotient cylinder. -/
theorem radial_compact (f : ℝ → ℝ) (w : ℝ) :
    HasCompactSupport (fun q : Space ell => ThinPartCollarExtension.extend w f (ThinPartFermiRiemannian.radius ell q)) := by
  let H := cylinderHomeomorph ell (NeZero.ne ell)
  have hc := (ThinPartCollarCylinder.cutoff_compactSupport w (fun p => f p.1)).comp_isClosedEmbedding H.isClosedEmbedding
  convert hc using 1
  funext q
  exact (ThinPartCollarCylinder.cutoff_radial w f (H q)).symm

/-- Strict width, rather than endpoint differentiability, gives closed support room. -/
theorem radial_tsupport_inside (f : ℝ → ℝ) (w W : ℝ) (hwW : w < W) :
    tsupport (fun q : Space ell => ThinPartCollarExtension.extend w f (ThinPartFermiRiemannian.radius ell q)) ⊆ strip ell W := by
  have hs : Function.support (fun q : Space ell => ThinPartCollarExtension.extend w f (ThinPartFermiRiemannian.radius ell q)) ⊆
      {q | ThinPartFermiRiemannian.radius ell q ∈ Set.Icc (-w) w} := by
    intro q hq
    exact ThinPartCollarExtension.extend_support w f hq
  have hc : IsClosed {q | ThinPartFermiRiemannian.radius ell q ∈ Set.Icc (-w) w} :=
    isClosed_Icc.preimage (ThinPartFermiRiemannian.radius_analytic ell).continuous
  intro q hq
  have hr := closure_minimal hs hc hq
  exact ⟨by linarith [hr.1],by linarith [hr.2]⟩

theorem trial_compact (w : ℝ) : HasCompactSupport (trial ell (NeZero.ne ell) w) :=
  radial_compact ell (ThinPartCollarIntegrals.psi w) w

theorem trial_tsupport_inside (w W : ℝ) (hwW : w < W) : tsupport (trial ell (NeZero.ne ell) w) ⊆ strip ell W :=
  radial_tsupport_inside ell (ThinPartCollarIntegrals.psi w) w W hwW

/-- The actual collar trial has a continuous compact ambient zero extension, conditionally on geometry. -/
theorem trial_zeroExtension (Γ : Subgroup (ℍ ≃ᵢ ℍ)) [T2Space (Ambient Γ)]
    (hΓ : periodGroup ell ≤ Γ) (W : ℝ) (hsep : Separated ell Γ W)
    (w : ℝ) (hw : 0 < w) (hwW : w < W) :
    Continuous (zeroExtension ell Γ hΓ W hsep (trial ell (NeZero.ne ell) w)) ∧
    HasCompactSupport (zeroExtension ell Γ hΓ W hsep (trial ell (NeZero.ne ell) w)) ∧
    tsupport (zeroExtension ell Γ hΓ W hsep (trial ell (NeZero.ne ell) w)) ⊆ Set.range (collarMap ell Γ hΓ W) :=
  ⟨zeroExtension_continuous ell Γ hΓ W hsep _ (trial_continuous ell (NeZero.ne ell) w hw)
      (trial_compact ell w) (trial_tsupport_inside ell w W hwW),
    zeroExtension_compact ell Γ hΓ W hsep _ (trial_compact ell w) (trial_tsupport_inside ell w W hwW),
    zeroExtension_tsupport ell Γ hΓ W hsep _ (trial_compact ell w) (trial_tsupport_inside ell w W hwW)⟩

/-- A genuine interior core point tests the ambient extension at the actual hyperbolic point i. -/
theorem trial_zeroExtension_core (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (hΓ : periodGroup ell ≤ Γ)
    (W : ℝ) (hW : 0 < W) (hsep : Separated ell Γ W) (w : ℝ) (hw : 0 < w) :
    zeroExtension ell Γ hΓ W hsep (trial ell (NeZero.ne ell) w) (ambientProjection Γ UpperHalfPlane.I) = 1 := by
  have hr : ThinPartFermi.radius UpperHalfPlane.I = 0 := by simp [ThinPartFermi.radius]
  let q : strip ell W := ⟨quotientMap ell UpperHalfPlane.I,by simp [strip,radius_mk,hr,hW]⟩
  have he := zeroExtension_apply ell Γ hΓ W hsep (trial ell (NeZero.ne ell) w) q
  change zeroExtension ell Γ hΓ W hsep (trial ell (NeZero.ne ell) w) (ambientProjection Γ UpperHalfPlane.I) = _ at he
  rw [he,trial_mk]
  change ThinPartCollarExtension.test w (ThinPartFermi.radius UpperHalfPlane.I) = 1
  rw [hr,ThinPartCollarExtension.test_at_zero w hw]

/-- A half-period is a genuine distinct point of the actual period-one cylinder. -/
theorem half_period_distinct (z : ℍ) :
    quotientMap ell z ≠ quotientMap ell (shift ell (1/2) z) := by
  intro h
  obtain ⟨n,hn⟩ := (quotientMap_eq_iff ell (NeZero.ne ell) z _).mp h
  have ht := congrArg (fun u : ℍ => (inverse ell u).2) hn
  simp only [inverse_shift ell (NeZero.ne ell)] at ht
  have hc : (0 : ℝ) < (n : ℝ) ∧ (n : ℝ) < 1 := by constructor <;> linarith
  have hi : (0 : ℤ) < n ∧ n < 1 := by exact_mod_cast hc
  omega

/-- Subgroup inclusion alone does not give a collar: actual half-period data collapse in the full group. -/
theorem inclusion_not_enough (W : ℝ) (hW : 0 < W) :
    ¬Function.Injective (collarMap ell ⊤ le_top W) := by
  have hrI : ThinPartFermi.radius UpperHalfPlane.I = 0 := by simp [ThinPartFermi.radius]
  have hs : ∀ t : ℝ, quotientMap ell (shift ell t UpperHalfPlane.I) ∈ strip ell W := by
    intro t
    have hr : ThinPartFermi.radius (shift ell t UpperHalfPlane.I) = ThinPartFermi.radius UpperHalfPlane.I :=
      congrArg Prod.fst (inverse_shift ell (NeZero.ne ell) t UpperHalfPlane.I)
    change -W < ThinPartFermi.radius (shift ell t UpperHalfPlane.I) ∧
      ThinPartFermi.radius (shift ell t UpperHalfPlane.I) < W
    rw [hr,hrI]
    exact ⟨by linarith,hW⟩
  let p : strip ell W := ⟨quotientMap ell UpperHalfPlane.I,by simpa only [shift_zero ell (NeZero.ne ell)] using hs 0⟩
  let q : strip ell W := ⟨quotientMap ell (shift ell (1/2) UpperHalfPlane.I),hs (1/2)⟩
  have he : collarMap ell ⊤ le_top W p = collarMap ell ⊤ le_top W q := by
    change ambientProjection ⊤ UpperHalfPlane.I = ambientProjection ⊤ (shift ell (1/2) UpperHalfPlane.I)
    exact (ambientProjection_eq_iff ⊤ _ _).mpr ⟨⟨shiftEquiv ell (1/2),Subgroup.mem_top _⟩,rfl⟩
  intro h
  exact half_period_distinct ell UpperHalfPlane.I (congrArg Subtype.val (h he))

/-- The checked thin-range collar product supplies strict support room for the literal trial.
The geometric collar theorem remains the explicit noncyclic-translate input below. -/
theorem thin_trial_extension (hell : 0 < ell) (hmax : ell ≤ 31/20)
    (Γ : Subgroup (ℍ ≃ᵢ ℍ)) [T2Space (Ambient Γ)] (hΓ : periodGroup ell ≤ Γ)
    (hcollar : ∀ W : ℝ, 0 < W → Real.sinh (ell/2)*Real.sinh W < 1 → Separated ell Γ W) :
    ∃ W : ℝ, ∃ F : Ambient Γ → ℝ,
      ThinPartCollar.width < W ∧ Real.sinh (ell/2)*Real.sinh W < 1 ∧
      Continuous F ∧ HasCompactSupport F ∧ F (ambientProjection Γ UpperHalfPlane.I) = 1 ∧
      (∀ q : strip ell W, F (collarMap ell Γ hΓ W q) = trial ell (NeZero.ne ell) ThinPartCollar.width q.val) ∧
      tsupport F ⊆ ambientProjection Γ '' upperStrip W := by
  obtain ⟨W,hwW,hprod⟩ := ThinPartFermiVolume.exists_larger_width ell hell.le hmax
  have hw : 0 < ThinPartCollar.width := by norm_num [ThinPartCollar.width]
  have hW : 0 < W := lt_trans hw hwW
  have hsep := hcollar W hW hprod
  let F := zeroExtension ell Γ hΓ W hsep (trial ell (NeZero.ne ell) ThinPartCollar.width)
  obtain ⟨hC,hK,hS⟩ := trial_zeroExtension ell Γ hΓ W hsep ThinPartCollar.width hw hwW
  refine ⟨W,F,hwW,hprod,hC,hK,trial_zeroExtension_core ell Γ hΓ W hW hsep ThinPartCollar.width hw,?_,?_⟩
  · intro q
    exact zeroExtension_apply ell Γ hΓ W hsep _ q
  · rw [← collar_range ell Γ hΓ W]
    exact hS

end Bolza.ThinPartEmbeddedCollar
