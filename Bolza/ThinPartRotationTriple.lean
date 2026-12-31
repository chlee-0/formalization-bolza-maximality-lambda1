/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThinPartSourceEquivariance

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Bolza.ThinPartRotationTriple
open scoped InnerProductSpace

abbrev Triple := Fin 3 → ℝ

/-- Coefficient action of the actual [Z,X,Y] half turn about X. -/
def halfX (u : Triple) : Triple := ![-u 0,u 1,-u 2]
/-- Coefficient action of the actual half turn about Z. -/
def halfZ (u : Triple) : Triple := ![u 0,-u 1,-u 2]
/-- Coefficients transform by the transpose of the literal cyclic component matrix. -/
def cycle (u : Triple) : Triple := ![u 1,u 2,u 0]
def axis (i : Fin 3) : Triple := Pi.single i 1

theorem decompose (u : Triple) : u=u 0 • axis 0+u 1 • axis 1+u 2 • axis 2 := by
  ext i
  fin_cases i <;> simp [axis,Pi.single_apply]

/-- Two actual half turns extract every coordinate of an invariant submodule. -/
theorem coordinate_mem (K : Submodule ℝ Triple)
    (hX : ∀ u ∈ K,halfX u ∈ K) (hZ : ∀ u ∈ K,halfZ u ∈ K)
    (u : Triple) (hu : u ∈ K) (i : Fin 3) : u i • axis i ∈ K := by
  have h0 : u 0 • axis 0 ∈ K := by
    have hh := K.smul_mem (1/2 : ℝ) (K.add_mem hu (hZ u hu))
    convert hh using 1
    ext j
    fin_cases j <;> simp [halfZ,axis,Pi.single_apply,Matrix.vecHead,Matrix.vecTail] <;> ring
  have h1 : u 1 • axis 1 ∈ K := by
    have hh := K.smul_mem (1/2 : ℝ) (K.add_mem hu (hX u hu))
    convert hh using 1
    ext j
    fin_cases j <;> simp [halfX,axis,Pi.single_apply,Matrix.vecHead,Matrix.vecTail] <;> ring
  fin_cases i
  · exact h0
  · exact h1
  · have hh := K.sub_mem (K.sub_mem hu h0) h1
    convert hh using 1
    ext j
    fin_cases j <;> simp [axis,Pi.single_apply] <;> ring

/-- A nonzero coordinate supplies its genuine coordinate basis vector. -/
theorem axis_mem (K : Submodule ℝ Triple)
    (hX : ∀ u ∈ K,halfX u ∈ K) (hZ : ∀ u ∈ K,halfZ u ∈ K)
    (u : Triple) (hu : u ∈ K) (i : Fin 3) (hi : u i≠0) : axis i ∈ K := by
  have hh := K.smul_mem (u i)⁻¹ (coordinate_mem K hX hZ u hu i)
  simpa only [smul_smul,inv_mul_cancel₀ hi,one_smul] using hh

theorem cycle_axis (i : Fin 3) : cycle (axis i)=axis (![2,0,1] i) := by
  fin_cases i <;> ext j <;> fin_cases j <;> norm_num [cycle,axis,Pi.single_apply]

/-- The concrete half-turn and cycle actions have no proper nonzero invariant submodule.
No irreducibility predicate or finite-group representation is supplied. -/
theorem invariant_submodule (K : Submodule ℝ Triple)
    (hX : ∀ u ∈ K,halfX u ∈ K) (hZ : ∀ u ∈ K,halfZ u ∈ K)
    (hC : ∀ u ∈ K,cycle u ∈ K) : K=⊥ ∨ K=⊤ := by
  by_cases hK : K=⊥
  · exact Or.inl hK
  right
  obtain ⟨u,hu,hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hK
  have hi : ∃ i,u i≠0 := by
    by_contra hh
    apply hne
    ext i
    simpa using not_exists.mp hh i
  obtain ⟨i,hi⟩ := hi
  have ha := axis_mem K hX hZ u hu i hi
  have hb := hC _ ha
  have hc := hC _ hb
  rw [cycle_axis] at hb
  rw [cycle_axis,cycle_axis] at hc
  have hall : ∀ j,axis j ∈ K := by
    fin_cases i <;> intro j <;> fin_cases j <;> simpa using (by assumption)
  apply top_unique
  intro v hv
  rw [decompose v]
  exact K.add_mem (K.add_mem (K.smul_mem _ (hall 0)) (K.smul_mem _ (hall 1))) (K.smul_mem _ (hall 2))

variable {H : Type*} [AddCommGroup H] [Module ℝ H]
    (L : Triple →ₗ[ℝ] H) (X Z C : H →ₗ[ℝ] H)
    (hX : ∀ u,X (L u)=L (halfX u)) (hZ : ∀ u,Z (L u)=L (halfZ u))
    (hC : ∀ u,C (L u)=L (cycle u))
include hX hZ hC

/-- The kernel of an actual generator-intertwining map is invariant. -/
theorem kernel_invariant : LinearMap.ker L=⊥ ∨ LinearMap.ker L=⊤ := by
  apply invariant_submodule (LinearMap.ker L)
  · intro u hu
    change L (halfX u)=0
    rw [← hX,LinearMap.mem_ker.mp hu,map_zero]
  · intro u hu
    change L (halfZ u)=0
    rw [← hZ,LinearMap.mem_ker.mp hu,map_zero]
  · intro u hu
    change L (cycle u)=0
    rw [← hC,LinearMap.mem_ker.mp hu,map_zero]

/-- A nonzero actual equivariant map contains an independent rotation triple. -/
theorem intertwiner_injective (hne : L≠0) : Function.Injective L := by
  apply LinearMap.ker_eq_bot.mp
  rcases kernel_invariant L X Z C hX hZ hC with hk|hk
  · exact hk
  · exact False.elim (hne (LinearMap.ker_eq_top.mp hk))

/-- The actual image has dimension exactly three, not merely three named components. -/
theorem range_finrank (hne : L≠0) : Module.finrank ℝ (LinearMap.range L)=3 := by
  simpa using LinearMap.finrank_range_of_inj (intertwiner_injective L X Z C hX hZ hC hne)

omit hX hZ hC

/-- Nontrivial concrete generator on coefficient space, for the exact model instance. -/
def halfXMap : Triple →ₗ[ℝ] Triple where
  toFun := halfX
  map_add' := by intro u v; ext i; fin_cases i <;> simp [halfX,add_comm]
  map_smul' := by intro r u; ext i; fin_cases i <;> simp [halfX,add_comm]

def halfZMap : Triple →ₗ[ℝ] Triple where
  toFun := halfZ
  map_add' := by intro u v; ext i; fin_cases i <;> simp [halfZ,add_comm]
  map_smul' := by intro r u; ext i; fin_cases i <;> simp [halfZ,add_comm]

def cycleMap : Triple →ₗ[ℝ] Triple where
  toFun := cycle
  map_add' := by intro u v; ext i; fin_cases i <;> simp [cycle]
  map_smul' := by intro r u; ext i; fin_cases i <;> simp [cycle]

/-- The genuine nonzero coordinate representation has the derived three-dimensional image. -/
theorem identity_model : Module.finrank ℝ (LinearMap.range (LinearMap.id : Triple →ₗ[ℝ] Triple))=3 := by
  apply range_finrank (LinearMap.id : Triple →ₗ[ℝ] Triple) halfXMap halfZMap cycleMap
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
  intro he
  have hh := congrArg (fun F : Triple →ₗ[ℝ] Triple => F (axis 0) 0) he
  norm_num [axis,Pi.single_apply] at hh

section OriginalSource
open Topology Set MeasureTheory Bundle
open scoped ContDiff Manifold Bundle UpperHalfPlane ENNReal
open ThinPartFermi ThinPartEmbeddedCollar ThinPartAmbientCharts
local notation "P" => 𝓘(ℝ,ThinPartFermi.Plane)
variable {M : Type*} [PseudoEMetricSpace M] [ChartedSpace ThinPartFermi.Plane M] [IsManifold P ω M]
    [MeasurableSpace M] [BorelSpace M] [RiemannianBundle (fun y : M => TangentSpace P y)]
    [IsContMDiffRiemannianBundle P 1 ThinPartFermi.Plane (fun y : M => TangentSpace P y)]
variable (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ) (pr : ℍ → M) (e : Ambient Γ ≃ₜ M)
    (ep : ∀ z,e (ambientProjection Γ z)=pr z) (sm : IsLocalDiffeomorph 𝓘(ℝ,ℂ) P ω pr)
    (hg : ∀ (z : ℍ) (u v : TangentSpace 𝓘(ℝ,ℂ) z),
      inner ℝ (mfderiv 𝓘(ℝ,ℂ) P pr z u) (mfderiv 𝓘(ℝ,ℂ) P pr z v) =
        upperMetric z (ThinPartFermiCovering.realTangent z u) (ThinPartFermiCovering.realTangent z v))
variable (G : Fin 3 → Diffeomorph P P M M ω)
    (hG : ∀ k (y : M) (u v : TangentSpace P y),
      inner ℝ (mfderiv P P (G k) y u) (mfderiv P P (G k) y v)=inner ℝ u v)
    (A : ThinPartAmbientL2.Cover Γ h)
local notation "μ" => ThinPartSourceVolume.metricVolume Γ h e
local notation "S" => (fun k : Fin 3 => ThinPartSourceSymmetry.scalarPull Γ h pr e ep sm hg (G k) (hG k))
local notation "E" => (fun l : ℝ => ThinPartSourceOperator.eigenspace Γ h pr e ep sm hg A l)
variable (B : Triple →ₗ[ℝ] Lp ℝ 2 (ThinPartSourceVolume.metricVolume Γ h e))

/-- The actual projected family with its scalar and source types fixed explicitly. -/
def projected (lambda : ℝ) [(E lambda).HasOrthogonalProjection] : Triple →ₗ[ℝ] Lp ℝ 2 μ where
  toFun := fun u : Triple => (E lambda).starProjection (B u)
  map_add' := by intro u v; simp
  map_smul' := by intro r u; simp

variable (hBX : ∀ u,ThinPartSourceSymmetry.scalarPull Γ h pr e ep sm hg (G 0) (hG 0) (B u)=B (halfX u))
    (hBZ : ∀ u,ThinPartSourceSymmetry.scalarPull Γ h pr e ep sm hg (G 1) (hG 1) (B u)=B (halfZ u))
    (hBC : ∀ u,ThinPartSourceSymmetry.scalarPull Γ h pr e ep sm hg (G 2) (hG 2) (B u)=B (cycle u))
include hBX hBZ hBC

/-- A nonzero actual eigenprojection of an equivariant triple is still injective.
The projection commutation is derived from actual metric symmetries, not assumed. -/
theorem projected_injective (lambda : ℝ) [(E lambda).HasOrthogonalProjection]
    (hne : projected Γ h pr e ep sm hg A B lambda≠0) :
    Function.Injective (projected Γ h pr e ep sm hg A B lambda) := by
  apply intertwiner_injective _ (S 0).toLinearMap (S 1).toLinearMap (S 2).toLinearMap
    ?_ ?_ ?_ hne
  · intro u
    exact (ThinPartSourceEquivariance.projection_pull Γ h pr e ep sm hg (G 0) (hG 0) A lambda (B u)).symm.trans
      (congrArg (E lambda).starProjection (hBX u))
  · intro u
    exact (ThinPartSourceEquivariance.projection_pull Γ h pr e ep sm hg (G 1) (hG 1) A lambda (B u)).symm.trans
      (congrArg (E lambda).starProjection (hBZ u))
  · intro u
    exact (ThinPartSourceEquivariance.projection_pull Γ h pr e ep sm hg (G 2) (hG 2) A lambda (B u)).symm.trans
      (congrArg (E lambda).starProjection (hBC u))

/-- Every nonzero actual projected rotation triple spans three dimensions in the full eigenspace. -/
theorem projected_range_finrank (lambda : ℝ) [(E lambda).HasOrthogonalProjection]
    (hne : projected Γ h pr e ep sm hg A B lambda≠0) :
    Module.finrank ℝ (LinearMap.range (projected Γ h pr e ep sm hg A B lambda))=3 := by
  simpa using LinearMap.finrank_range_of_inj
    (projected_injective Γ h pr e ep sm hg G hG A B hBX hBZ hBC lambda hne)

/-- Compact-source multiplicity is at least three whenever this genuine eigenspace
has a nonzero projected rotation triple. No spectral selection or gap is assumed proved. -/
theorem multiplicity_lower [CompactSpace M] (lambda : ℝ) [(E lambda).HasOrthogonalProjection]
    (hne : projected Γ h pr e ep sm hg A B lambda≠0) :
    3≤Module.finrank ℝ (E lambda) := by
  letI : FiniteDimensional ℝ (E lambda) :=
    ThinPartSourceOperator.compact_eigenspace_finite Γ h pr e ep sm hg A lambda
  let J : Triple →ₗ[ℝ] E lambda := (E lambda).orthogonalProjectionOnto.toLinearMap.comp B
  have hj : Function.Injective J := by
    intro u v heq
    apply projected_injective Γ h pr e ep sm hg G hG A B hBX hBZ hBC lambda hne
    exact congrArg Subtype.val heq
  simpa using LinearMap.finrank_le_finrank_of_injective hj
end OriginalSource
end Bolza.ThinPartRotationTriple
