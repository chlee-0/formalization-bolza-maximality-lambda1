/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThinPartSourceThin

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Bolza.ThinPartCoherentLift
open Topology Set Filter
open scoped UpperHalfPlane MatrixGroups ContDiff Manifold Bundle
open ThinPartEmbeddedCollar ThinPartAmbientCharts ThinPartUniformizingAction
open ThinPartHyperbolicNormalForm ThinPartCompactDisplacement

/-- A matrix presentation constructed from an actual group homomorphism, rather than pointwise lifts. -/
def matrixGroup (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (s : Γ →* SL(2,ℝ)) : Subgroup SL(2,ℝ) := s.range

section Lift
variable (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (s : Γ →* SL(2,ℝ))
variable (hs : ∀ g : Γ, nativeSL2 (s g) = (g : ℍ ≃ᵢ ℍ))
include hs

/-- An actual lift of the effective inclusion is automatically faithful. -/
theorem lift_injective : Function.Injective s := by
  intro g k he
  apply Subtype.ext
  rw [← hs g,← hs k,he]

/-- The matrix presentation has exactly the original native image. -/
theorem native_image : nativeGroup (matrixGroup Γ s) = Γ := by
  ext g
  constructor
  · rintro ⟨a,⟨k,rfl⟩,rfl⟩
    rw [hs k]
    exact k.property
  · intro hg
    exact ⟨s ⟨g,hg⟩,⟨⟨g,hg⟩,rfl⟩,hs ⟨g,hg⟩⟩

theorem native_mem (a : matrixGroup Γ s) : nativeSL2 (a : SL(2,ℝ)) ∈ Γ := by
  obtain ⟨g,hg⟩ := a.property
  have he : nativeSL2 (a : SL(2,ℝ)) = (g : ℍ ≃ᵢ ℍ) :=
    (congrArg nativeSL2 hg).symm.trans (hs g)
  rw [he]
  exact g.property

/-- No central action kernel survives in the image of a coherent lift. -/
theorem native_injective : Function.Injective
    (fun a : matrixGroup Γ s => nativeSL2 (a : SL(2,ℝ))) := by
  rintro ⟨a,⟨g,rfl⟩⟩ ⟨b,⟨k,rfl⟩⟩ he
  have hk : g = k := Subtype.ext (by simpa only [hs] using he)
  subst k
  rfl

/-- Local disjointness isolates the identity in the actual matrix-subgroup topology. -/
theorem matrix_discrete (h : LocalDisjoint Γ) : DiscreteTopology (matrixGroup Γ s) := by
  apply discreteTopology_of_isOpen_singleton_one
  apply isOpen_iff_mem_nhds.mpr
  intro a ha
  have ha1 : a = 1 := ha
  subst a
  obtain ⟨U,hU,hd⟩ := h UpperHalfPlane.I
  have hI : UpperHalfPlane.I ∈ U := mem_of_mem_nhds hU
  have hc : Continuous (fun a : matrixGroup Γ s => (a : SL(2,ℝ)) • UpperHalfPlane.I) :=
    continuous_subtypeVal.smul continuous_const
  have hn : ∀ᶠ a : matrixGroup Γ s in 𝓝 1, (a : SL(2,ℝ)) • UpperHalfPlane.I ∈ U :=
    hc.continuousAt.preimage_mem_nhds (by simpa using hU)
  apply Filter.mem_of_superset hn
  intro a ha
  have hm := native_mem Γ s hs a
  have he := hd ⟨nativeSL2 (a : SL(2,ℝ)),hm⟩
    ⟨nativeSL2 (a : SL(2,ℝ)) UpperHalfPlane.I,⟨UpperHalfPlane.I,hI,rfl⟩,ha⟩
  have he' : nativeSL2 (a : SL(2,ℝ)) = 1 := congrArg Subtype.val he
  have hh : a = 1 := native_injective Γ s hs (by simpa using he')
  exact hh

end Lift

/-- A compact locally disjoint native action excludes both elliptic and parabolic nonidentity lifts. -/
theorem compact_trace (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ)
    [CompactSpace (Ambient Γ)] (a : SL(2,ℝ)) (ha : nativeSL2 a ∈ Γ)
    (hn : nativeSL2 a ≠ 1) : 2 < |trace a| := by
  have ht : 2 ≤ |trace a| := by
    by_contra hh
    obtain ⟨z,hz⟩ := ThinPartTraceClassification.elliptic_fixed a (lt_of_not_ge hh)
    exact hn (congrArg Subtype.val (localDisjoint_free Γ h ⟨nativeSL2 a,ha⟩ z hz))
  refine lt_of_le_of_ne ht ?_
  intro he
  obtain ⟨K,hK,hc⟩ := compact_orbits_exist Γ
  obtain ⟨d,hd,hb⟩ := uniform_bound Γ h K hK hc
  obtain ⟨z,hz⟩ := boundary_small a he.symm d hd
  have hh : (⟨nativeSL2 a,ha⟩ : Γ) ≠ 1 := fun hh => hn (congrArg Subtype.val hh)
  exact (not_lt_of_ge (hb z _ hh)) hz

/-- The literal period isometry has no positive power equal to the identity. -/
theorem period_infinite (ell : ℝ) (hell : 0 < ell) :
    ¬ IsOfFinOrder (nativeSL2 (periodMatrix ell)) := by
  intro hf
  obtain ⟨n,hn,he⟩ := hf.exists_pow_eq_one
  have hp : 0 < (n:ℝ)*ell := mul_pos (Nat.cast_pos.mpr hn) hell
  have hh : nativeSL2 (periodMatrix ((n:ℝ)*ell)) = 1 := by
    rw [← ThinPartAttainedDisplacement.periodMatrix_pow,map_pow,he]
  have hd := periodMatrix_displacement ((n:ℝ)*ell) hp
  rw [hh] at hd
  simp only [IsometryEquiv.coe_one,id_eq,dist_self] at hd
  exact (ne_of_gt hp) hd.symm

/-- The existing signed normal form proves infinite order for every hyperbolic native action. -/
theorem hyperbolic_infinite (a : SL(2,ℝ)) (ha : 2 < |trace a|) :
    ¬ IsOfFinOrder (nativeSL2 a) := by
  obtain ⟨ell,hell,p,hp⟩ := native_normal_form a ha
  intro hf
  have hc := ((MulAut.conj ((nativeSL2 p)⁻¹)).toMonoidHom).isOfFinOrder hf
  change IsOfFinOrder ((nativeSL2 p)⁻¹*nativeSL2 a*((nativeSL2 p)⁻¹)⁻¹) at hc
  have hh : IsOfFinOrder ((nativeSL2 p)⁻¹*nativeSL2 a*nativeSL2 p) := by
    simpa only [MulAut.conj_apply,inv_inv] using hc
  rw [hp] at hh
  exact period_infinite ell hell hh

/-- Reuse the proved matrix-source endpoint for any identical effective native presentation. -/
theorem presentation_thin (Λ : Subgroup SL(2,ℝ)) [DiscreteTopology Λ] [IsMulTorsionFree Λ]
    (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ) [CompactSpace (Ambient Γ)]
    (he : nativeGroup Λ = Γ) (A : ThinPartAmbientL2.Cover Γ h)
    (hsys : ThinPartAmbientLengthMetric.rectifiableSystole Γ h
      (ThinPartIsometryAnalytic.groups_analytic Γ) ≤ ENNReal.ofReal (31/20))
    (harea : (ThinPartAmbientVolume.metricVolume Γ h).real univ = 4*Real.pi) :
    letI := finite_volume Γ h (ThinPartIsometryAnalytic.groups_analytic Γ)
    ThinPartAmbientEigenspaces.firstValue A (ThinPartIsometryAnalytic.groups_analytic Γ) < 3823719/1000000 := by
  subst Γ
  exact ThinPartAmbientEigenspaces.source_firstValue_thin Λ A hsys harea

section CompactLift
variable (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ) [CompactSpace (Ambient Γ)]
variable (s : Γ →* SL(2,ℝ)) (hs : ∀ g : Γ, nativeSL2 (s g) = (g : ℍ ≃ᵢ ℍ))
include hs h

/-- Compact native geometry, not a new algebraic torsion premise, makes the lifted image torsion free. -/
theorem matrix_torsionFree : IsMulTorsionFree (matrixGroup Γ s) := by
  apply IsMulTorsionFree.of_not_isOfFinOrder
  intro a ha hf
  have hn : nativeSL2 (a : SL(2,ℝ)) ≠ 1 := by
    intro he
    exact ha (native_injective Γ s hs (by simpa using he))
  have hm := native_mem Γ s hs a
  exact hyperbolic_infinite (a : SL(2,ℝ)) (compact_trace Γ h _ hm hn)
    ((nativeSL2.comp (matrixGroup Γ s).subtype).isOfFinOrder hf)

/-- The derived matrix presentation reaches the canonical native thin endpoint with no discrete/torsion inputs. -/
theorem firstValue_thin (A : ThinPartAmbientL2.Cover Γ h)
    (hsys : ThinPartAmbientLengthMetric.rectifiableSystole Γ h
      (ThinPartIsometryAnalytic.groups_analytic Γ) ≤ ENNReal.ofReal (31/20))
    (harea : (ThinPartAmbientVolume.metricVolume Γ h).real univ = 4*Real.pi) :
    letI := finite_volume Γ h (ThinPartIsometryAnalytic.groups_analytic Γ)
    ThinPartAmbientEigenspaces.firstValue A (ThinPartIsometryAnalytic.groups_analytic Γ) < 3823719/1000000 := by
  letI := matrix_discrete Γ s hs h
  letI := matrix_torsionFree Γ h s hs
  exact presentation_thin (matrixGroup Γ s) Γ h (native_image Γ s hs) A hsys harea

end CompactLift

section OriginalSource
local notation "C" => 𝓘(ℝ, ℂ)
local notation "P" => 𝓘(ℝ, ThinPartFermi.Plane)
variable (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ)
variable (s : Γ →* SL(2,ℝ)) (hs : ∀ g : Γ, nativeSL2 (s g) = (g : ℍ ≃ᵢ ℍ))
variable {M : Type*} [PseudoEMetricSpace M] [ChartedSpace ThinPartFermi.Plane M]
variable [IsManifold P ω M] [MeasurableSpace M] [BorelSpace M]
variable [Bundle.RiemannianBundle (fun y : M => TangentSpace P y)] [IsRiemannianManifold P M] [CompactSpace M]
variable (pr : ℍ → M) (e : Ambient Γ ≃ₜ M) (ep : ∀ z, e (ambientProjection Γ z) = pr z)
variable (sm : IsLocalDiffeomorph C P ω pr)
variable (hg : ∀ (z : ℍ) (v u : TangentSpace C z),
  @inner ℝ (TangentSpace P (pr z)) _ (mfderiv C P pr z v) (mfderiv C P pr z u) =
    ThinPartFermi.upperMetric z (ThinPartFermiCovering.realTangent z v) (ThinPartFermiCovering.realTangent z u))
include hs ep sm hg

/-- Original metric systole and original Gram area reach the source thin theorem from a coherent lift alone. -/
theorem original_firstValue_thin (A : ThinPartAmbientL2.Cover Γ h)
    (hsys : ThinPartSourceThin.rectifiableSystole M ≤ ENNReal.ofReal (31/20))
    (harea : (ThinPartSourceVolume.metricVolume (M := M) Γ h e).real univ = 4*Real.pi) :
    ThinPartSourceThin.firstValue (M := M) Γ h e A < 3823719/1000000 := by
  letI : CompactSpace (Ambient Γ) := e.symm.compactSpace
  have ht : ThinPartAmbientLengthMetric.rectifiableSystole Γ h
      (ThinPartIsometryAnalytic.groups_analytic Γ) ≤ ENNReal.ofReal (31/20) := by
    rw [← ThinPartSourceThin.source_systole Γ h pr e ep sm hg]
    exact hsys
  have hv : (ThinPartAmbientVolume.metricVolume Γ h).real univ = 4*Real.pi := by
    change ((ThinPartSourceVolume.metricVolume (M := M) Γ h e) univ).toReal = _ at harea
    change ((ThinPartAmbientVolume.metricVolume Γ h) univ).toReal = _
    rw [ThinPartSourceVolume.total_volume (M := M) Γ h pr e ep sm hg] at harea
    exact harea
  exact firstValue_thin Γ h s hs A ht hv

end OriginalSource

/-- An actual nonidentity period has infinite native order, not just a nontrivial matrix representative. -/
theorem genuine_period : nativeSL2 (periodMatrix 1) ≠ 1 ∧
    ¬ IsOfFinOrder (nativeSL2 (periodMatrix 1)) := by
  refine ⟨?_,period_infinite 1 (by norm_num)⟩
  intro he
  exact period_infinite 1 (by norm_num)
    (isOfFinOrder_iff_pow_eq_one.mpr ⟨1,by norm_num,by simpa only [pow_one] using he⟩)

/-- Actual Fermi angular coordinates make the full integer period representation injective. -/
theorem integer_injective : Function.Injective (integerDilation 1) := by
  intro m n he
  have hz := congrArg (fun g : ℍ ≃ᵢ ℍ => (ThinPartFermi.inverse 1 (g UpperHalfPlane.I)).2) he
  change (ThinPartFermi.inverse 1 (ThinPartFermiQuotient.shift 1 ((Multiplicative.toAdd m : ℤ) : ℝ) UpperHalfPlane.I)).2 =
    (ThinPartFermi.inverse 1 (ThinPartFermiQuotient.shift 1 ((Multiplicative.toAdd n : ℤ) : ℝ) UpperHalfPlane.I)).2 at hz
  rw [ThinPartFermiQuotient.inverse_shift 1 (by norm_num),
    ThinPartFermiQuotient.inverse_shift 1 (by norm_num)] at hz
  have hh : ((Multiplicative.toAdd m : ℤ) : ℝ) = ((Multiplicative.toAdd n : ℤ) : ℝ) := by
    change (ThinPartFermi.inverse 1 UpperHalfPlane.I).2 + ((Multiplicative.toAdd m : ℤ) : ℝ) =
      (ThinPartFermi.inverse 1 UpperHalfPlane.I).2 + ((Multiplicative.toAdd n : ℤ) : ℝ) at hz
    linarith
  apply Multiplicative.toAdd.injective
  exact_mod_cast hh

/-- Integer powers, with their actual multiplication law, give the cyclic matrix lift. -/
def cyclicMatrix : Multiplicative ℤ →* SL(2,ℝ) where
  toFun n := (periodMatrix 1)^(Multiplicative.toAdd n)
  map_one' := by simp
  map_mul' m n := by simp only [toAdd_mul,zpow_add]

theorem cyclic_projection (n : Multiplicative ℤ) :
    nativeSL2 (cyclicMatrix n) = integerDilation 1 n := by
  have hn : n = (Multiplicative.ofAdd (1:ℤ))^(Multiplicative.toAdd n) := by
    apply Multiplicative.toAdd.injective
    simp
  calc
    nativeSL2 (cyclicMatrix n) = (shiftEquiv 1 1)^(Multiplicative.toAdd n) := by
      change nativeSL2 ((periodMatrix 1)^(Multiplicative.toAdd n)) = _
      rw [map_zpow,periodMatrix_native]
    _ = integerDilation 1 n := by
      conv_rhs => rw [hn,map_zpow]
      simp only [integerDilation,MonoidHom.coe_mk,OneHom.coe_mk,toAdd_ofAdd,Int.cast_one]

/-- The inverse of the faithful full integer action produces a coherent lift on its entire native image. -/
def cyclicLift : periodGroup 1 →* SL(2,ℝ) :=
  cyclicMatrix.comp (MonoidHom.ofInjective integer_injective).symm.toMonoidHom

theorem cyclic_lift_native (g : periodGroup 1) : nativeSL2 (cyclicLift g) = (g : ℍ ≃ᵢ ℍ) := by
  change nativeSL2 (cyclicMatrix ((MonoidHom.ofInjective integer_injective).symm g)) = _
  rw [cyclic_projection,MonoidHom.apply_ofInjective_symm]

/-- Nontrivial actual coherent lift and its derived discrete matrix topology; the cylinder is not compact. -/
theorem genuine_cyclic_lift : ∃ s : periodGroup 1 →* SL(2,ℝ),
    (∀ g, nativeSL2 (s g) = (g : ℍ ≃ᵢ ℍ)) ∧ DiscreteTopology (matrixGroup (periodGroup 1) s) ∧
    ∃ g, s g ≠ 1 := by
  refine ⟨cyclicLift,cyclic_lift_native,matrix_discrete _ _ cyclic_lift_native (cyclic_localDisjoint 1),?_⟩
  let g : periodGroup 1 := ⟨nativeSL2 (periodMatrix 1),
    ⟨Multiplicative.ofAdd (1:ℤ),by simpa only [integerDilation,MonoidHom.coe_mk,
      OneHom.coe_mk,toAdd_ofAdd,Int.cast_one] using (periodMatrix_native 1).symm⟩⟩
  refine ⟨g,?_⟩
  intro he
  have hh := cyclic_lift_native g
  rw [he,map_one] at hh
  exact genuine_period.1 hh.symm

end Bolza.ThinPartCoherentLift
