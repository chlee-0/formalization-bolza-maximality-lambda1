/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThinPartAmbientEigenspaces

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Bolza.ThinPartConjugatedOperator
open Topology MeasureTheory Set Filter Metric Bundle
open scoped UpperHalfPlane ENNReal ContDiff Manifold InnerProductSpace MatrixGroups
open ThinPartFermi ThinPartEmbeddedCollar ThinPartAmbientCharts ThinPartAmbientScalarH1
open ThinPartUniformizingAction ThinPartConjugatedAction ThinPartConjugatedGeometry ThinPartConjugatedH1
open ThinPartAmbientResolvent ThinPartAmbientOperator
variable (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (p : SL(2,ℝ)) (h : LocalDisjoint Γ) (ha : AnalyticAction Γ)
local notation "Γp" => conjugated Γ (nativeSL2 p)
local notation "hp" => localDisjoint Γ (nativeSL2 p) h
local notation "hap" => analyticAction Γ p ha
variable (A : ThinPartAmbientL2.Cover Γ h) (B : ThinPartAmbientL2.Cover (conjugated Γ (nativeSL2 p)) (localDisjoint Γ (nativeSL2 p) h))
local notation "U" => (scalarL2Equiv Γ p h ha)
local notation "T" => (h1LinearEquiv Γ p h ha A B)

/-- Actual full-H1 transport has precisely the existing volume-preserving scalar L2 value. -/
theorem pull_value (u : ScalarH1 A ha) : value B hap (T u) = U (value A ha u) := rfl

/-- The installed full Dirichlet pairing transports, beyond its diagonal energy. -/
theorem pull_dirichlet (u v : ScalarH1 A ha) :
    dirichlet B hap (T u) (T v) = dirichlet A ha u v := by
  letI := scalarNormedGroup A ha
  letI := scalarNormedSpace A ha
  letI := scalarInnerProduct A ha
  letI := scalarNormedGroup B hap
  letI := scalarNormedSpace B hap
  letI := scalarInnerProduct B hap
  have hH := (h1Isometry Γ p h ha A B).inner_map_map u v
  change inner ℝ (T u) (T v) = inner ℝ u v at hH
  have hL := (scalarL2Equiv Γ p h ha).inner_map_map (value A ha u) (value A ha v)
  change inner ℝ (value B hap (T u)) (value B hap (T v)) =
    inner ℝ (value A ha u) (value A ha v) at hL
  exact congrArg₂ (fun a b : ℝ => a-b) hH hL

/-- Representation by every actual H1 test transports in both directions. -/
theorem weak_pull_iff (u : ScalarH1 A ha) (f : ThinPartAmbientWeakGraph.Scalar Γ h) :
    (∀ v : ScalarH1 A ha, dirichlet A ha u v = inner ℝ f (value A ha v)) ↔
    (∀ w : ScalarH1 B hap, dirichlet B hap (T u) w = inner ℝ (U f) (value B hap w)) := by
  constructor
  · intro hw w
    let v := (h1LinearEquiv Γ p h ha A B).symm w
    have he : T v = w := (h1LinearEquiv Γ p h ha A B).apply_symm_apply w
    calc
      _ = dirichlet B hap (T u) (T v) := congrArg (dirichlet B hap (T u)) he.symm
      _ = dirichlet A ha u v := pull_dirichlet Γ p h ha A B u v
      _ = inner ℝ f (value A ha v) := hw v
      _ = inner ℝ (U f) (U (value A ha v)) := ((scalarL2Equiv Γ p h ha).inner_map_map f (value A ha v)).symm
      _ = _ := by rw [← pull_value Γ p h ha A B,he]
  · intro hw v
    have hh := hw (T v)
    rw [pull_dirichlet Γ p h ha A B,pull_value Γ p h ha A B,(scalarL2Equiv Γ p h ha).inner_map_map] at hh
    exact hh

/-- Conjugation identifies the entire actual unbounded-operator graph, including domain proofs. -/
theorem operator_graph_iff (x f : ThinPartAmbientWeakGraph.Scalar Γ h) :
    (∃ hx : x ∈ operatorDomain A ha, laplace A ha ⟨x,hx⟩ = f) ↔
    (∃ hx : U x ∈ operatorDomain B hap, laplace B hap ⟨U x,hx⟩ = U f) := by
  constructor
  · rintro ⟨hx,he⟩
    let w : operatorDomain A ha := ⟨x,hx⟩
    have hw : ∀ v : ScalarH1 A ha, dirichlet A ha (h1Lift A ha w) v = inner ℝ f (value A ha v) := by
      intro v
      rw [laplace_weak,he]
    have hh := (weak_iff_operator B hap (T (h1Lift A ha w)) (U f)).mp
      ((weak_pull_iff Γ p h ha A B _ f).mp hw)
    rwa [pull_value Γ p h ha A B,h1Lift_value] at hh
  · rintro ⟨hx,he⟩
    let w : operatorDomain B hap := ⟨U x,hx⟩
    let v := h1Lift B hap w
    let u := (h1LinearEquiv Γ p h ha A B).symm v
    have hu : T u = v := (h1LinearEquiv Γ p h ha A B).apply_symm_apply v
    have hv : value A ha u = x := by
      apply (scalarL2Equiv Γ p h ha).injective
      calc
        _ = value B hap (T u) := (pull_value Γ p h ha A B u).symm
        _ = value B hap v := congrArg (value B hap) hu
        _ = U x := h1Lift_value B hap w
    have hw : ∀ z : ScalarH1 B hap, dirichlet B hap (T u) z = inner ℝ (U f) (value B hap z) := by
      intro z
      rw [hu]
      exact (laplace_weak B hap w z).trans (congrArg (fun y => inner ℝ y (value B hap z)) he)
    have hh := (weak_iff_operator A ha u f).mp ((weak_pull_iff Γ p h ha A B u f).mpr hw)
    rwa [hv] at hh

/-- Stronger-domain membership is transported, rather than inferred from an H1 value. -/
theorem operator_domain_iff (x : ThinPartAmbientWeakGraph.Scalar Γ h) :
    x ∈ operatorDomain A ha ↔ U x ∈ operatorDomain B hap := by
  constructor
  · intro hx
    exact ((operator_graph_iff Γ p h ha A B x (laplace A ha ⟨x,hx⟩)).mp ⟨hx,rfl⟩).choose
  · intro hx
    let f := (scalarL2Equiv Γ p h ha).symm (laplace B hap ⟨U x,hx⟩)
    have hh : ∃ hy : U x ∈ operatorDomain B hap, laplace B hap ⟨U x,hy⟩ = U f :=
      ⟨hx,((scalarL2Equiv Γ p h ha).apply_symm_apply _).symm⟩
    exact ((operator_graph_iff Γ p h ha A B x f).mpr hh).choose

theorem operator_domain_map :
    (operatorDomain A ha).map (scalarL2Equiv Γ p h ha).toLinearEquiv.toLinearMap = operatorDomain B hap := by
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact (operator_domain_iff Γ p h ha A B x).mp hx
  · intro hy
    refine ⟨(scalarL2Equiv Γ p h ha).symm y,?_,(scalarL2Equiv Γ p h ha).apply_symm_apply y⟩
    apply (operator_domain_iff Γ p h ha A B _).mpr
    simpa only [LinearIsometryEquiv.apply_symm_apply] using hy

/-- Actual scalar L2 isometry restricted to the two entire stronger operator domains. -/
def domainIsometry : operatorDomain A ha ≃ₗᵢ[ℝ] operatorDomain B hap :=
  ((scalarL2Equiv Γ p h ha).submoduleMap (operatorDomain A ha)).trans
    (LinearIsometryEquiv.ofEq _ _ (operator_domain_map Γ p h ha A B))

theorem domainIsometry_value (u : operatorDomain A ha) :
    (domainIsometry Γ p h ha A B u).val = U u.val := rfl

/-- The genuine negative-divergence operator intertwines on its full derived domain. -/
theorem laplace_intertwine (u : operatorDomain A ha) :
    laplace B hap (domainIsometry Γ p h ha A B u) = U (laplace A ha u) := by
  obtain ⟨hd,he⟩ := (operator_graph_iff Γ p h ha A B u.val (laplace A ha u)).mp ⟨u.property,rfl⟩
  exact he

/-- Both the actual L2 norm and actual operator-output norm are preserved. -/
theorem graph_norm_square (u : operatorDomain A ha) :
    ‖(domainIsometry Γ p h ha A B u).val‖^2+‖laplace B hap (domainIsometry Γ p h ha A B u)‖^2 =
      ‖u.val‖^2+‖laplace A ha u‖^2 := by
  rw [domainIsometry_value,laplace_intertwine,(scalarL2Equiv Γ p h ha).norm_map,(scalarL2Equiv Γ p h ha).norm_map]

theorem h1Lift_intertwine (u : operatorDomain A ha) :
    h1Lift B hap (domainIsometry Γ p h ha A B u) = T (h1Lift A ha u) := by
  apply value_injective Γp hp hap B
  rw [h1Lift_value,domainIsometry_value,pull_value Γ p h ha A B,h1Lift_value]

/-- The actual unit-shift inverse intertwines for every L2 load. -/
theorem resolvent_intertwine (f : ThinPartAmbientWeakGraph.Scalar Γ h) :
    resolvent B hap (U f) = U (resolvent A ha f) := by
  let u := domainIsometry Γ p h ha A B (rangeEquiv A ha f)
  have he : laplace B hap u+u.val = U f := by
    dsimp only [u]
    rw [laplace_intertwine,domainIsometry_value,rangeEquiv_value,← map_add,shifted_inverse]
  exact (shifted_unique B hap u (U f) he).symm

/-- The full actual shifted weak H1 solution is transported too. -/
theorem solve_intertwine (f : ThinPartAmbientWeakGraph.Scalar Γ h) :
    solve B hap (U f) = T (solve A ha f) := by
  apply value_injective Γp hp hap B
  rw [← resolvent_apply,pull_value Γ p h ha A B,← resolvent_apply,resolvent_intertwine]

/-- Complete operator eigenspaces transport for every real value, including zero. -/
theorem eigen_iff (lambda : ℝ) (x : ThinPartAmbientWeakGraph.Scalar Γ h) :
    x ∈ ThinPartAmbientEigenspaces.eigenspace A ha lambda ↔
      U x ∈ ThinPartAmbientEigenspaces.eigenspace B hap lambda := by
  rw [ThinPartAmbientEigenspaces.eigenspace_iff,ThinPartAmbientEigenspaces.eigenspace_iff]
  simpa only [map_smul] using operator_graph_iff Γ p h ha A B x (lambda • x)

theorem eigenspace_map (lambda : ℝ) :
    (ThinPartAmbientEigenspaces.eigenspace A ha lambda).map (scalarL2Equiv Γ p h ha).toLinearEquiv.toLinearMap =
      ThinPartAmbientEigenspaces.eigenspace B hap lambda := by
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact (eigen_iff Γ p h ha A B lambda x).mp hx
  · intro hy
    refine ⟨(scalarL2Equiv Γ p h ha).symm y,?_,(scalarL2Equiv Γ p h ha).apply_symm_apply y⟩
    apply (eigen_iff Γ p h ha A B lambda _).mpr
    simpa only [LinearIsometryEquiv.apply_symm_apply] using hy

/-- All eigenvectors, all linear combinations and their L2 geometry survive actual conjugation. -/
def eigenspaceIsometry (lambda : ℝ) :
    ThinPartAmbientEigenspaces.eigenspace A ha lambda ≃ₗᵢ[ℝ]
      ThinPartAmbientEigenspaces.eigenspace B hap lambda :=
  ((scalarL2Equiv Γ p h ha).submoduleMap (ThinPartAmbientEigenspaces.eigenspace A ha lambda)).trans
    (LinearIsometryEquiv.ofEq _ _ (eigenspace_map Γ p h ha A B lambda))

theorem eigenspaceIsometry_value (lambda : ℝ) (f : ThinPartAmbientEigenspaces.eigenspace A ha lambda) :
    (eigenspaceIsometry Γ p h ha A B lambda f).val = U f.val := rfl

theorem multiplicity_eq (lambda : ℝ) :
    Module.finrank ℝ (ThinPartAmbientEigenspaces.eigenspace A ha lambda) =
      Module.finrank ℝ (ThinPartAmbientEigenspaces.eigenspace B hap lambda) :=
  (eigenspaceIsometry Γ p h ha A B lambda).toLinearEquiv.finrank_eq

include A in
/-- Compact source geometry supplies actual finite target multiplicities through the complete isometry. -/
theorem compact_eigenspace_finite [CompactSpace (Ambient Γ)] (lambda : ℝ) :
    FiniteDimensional ℝ (ThinPartAmbientEigenspaces.eigenspace B hap lambda) := by
  letI := finite_volume Γ h ha
  letI := ThinPartAmbientEigenspaces.eigenspace_finite A ha lambda
  exact Module.Finite.equiv (eigenspaceIsometry Γ p h ha A B lambda).toLinearEquiv

/-- A nonzero actual compact-source first eigenvector exercises the whole eigenspace map. -/
theorem compact_nonzero_eigen [CompactSpace (Ambient Γ)] :
    ∃ lambda : ℝ, 0 < lambda ∧ ∃ f : ThinPartAmbientWeakGraph.Scalar Γ h,
      f ≠ 0 ∧ f ∈ ThinPartAmbientEigenspaces.eigenspace A ha lambda ∧
      U f ≠ 0 ∧ U f ∈ ThinPartAmbientEigenspaces.eigenspace B hap lambda := by
  letI := finite_volume Γ h ha
  obtain ⟨f,hfn,hf⟩ := ThinPartAmbientEigenspaces.firstValue_attained A ha
  refine ⟨_,ThinPartAmbientEigenspaces.firstValue_pos A ha,f,hfn,hf,?_,(eigen_iff Γ p h ha A B _ f).mp hf⟩
  intro hz
  apply hfn
  exact (scalarL2Equiv Γ p h ha).injective (hz.trans (map_zero U).symm)

/-- The genuine cyclic stronger domain transports to an actual nondiagonal conjugate. -/
theorem genuine_cyclic_operator :
    let Γ := periodGroup 1
    let p := ThinPartHyperbolicNormalForm.genuineMatrix
    let h := cyclic_localDisjoint 1
    let ha := cyclic_analytic 1
    let A := ThinPartAmbientL2.canonicalCover Γ h
    let B := ThinPartAmbientL2.canonicalCover (conjugated Γ (nativeSL2 p)) (localDisjoint Γ (nativeSL2 p) h)
    ∃ u : operatorDomain A ha, u.val ≠ 0 ∧
      (domainIsometry Γ p h ha A B u).val ≠ 0 ∧
      laplace B (analyticAction Γ p ha) (domainIsometry Γ p h ha A B u) =
        scalarL2Equiv Γ p h ha (laplace A ha u) := by
  dsimp only
  obtain ⟨u,hu⟩ := genuine_cyclic_domain
  refine ⟨u,hu,?_,laplace_intertwine (periodGroup 1) ThinPartHyperbolicNormalForm.genuineMatrix
    (cyclic_localDisjoint 1) (cyclic_analytic 1) _ _ u⟩
  rw [domainIsometry_value]
  intro hz
  apply hu
  exact (scalarL2Equiv (periodGroup 1) ThinPartHyperbolicNormalForm.genuineMatrix
    (cyclic_localDisjoint 1) (cyclic_analytic 1)).injective (hz.trans (map_zero _).symm)

end Bolza.ThinPartConjugatedOperator
