/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThinPartConnectionTransport

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Bolza.ThinPartCurvatureLocality
open Topology Bundle Filter
open scoped ContDiff Manifold Bundle UpperHalfPlane
open ThinPartFermi ThinPartConnectionTransport
local notation "P" => 𝓘(ℝ, Plane)

section Germs
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M] [IsManifold P ω M]
    [RiemannianBundle (fun q : M => TangentSpace P q)]
    [IsContMDiffRiemannianBundle P 1 Plane (fun q : M => TangentSpace P q)]

/-- Actual connection values depend on a differentiable section germ, not a global extension. -/
theorem connection_germ {Z Z' : (q : M) → TangentSpace P q} {q : M}
    (hZ : MDifferentiableAt P (P).tangent (fun y => (⟨y,Z y⟩ : TangentBundle P M)) q)
    (eZ : ∀ᶠ y in 𝓝 q, Z y = Z' y) : connection M Z q = connection M Z' q := by
  have ht : (fun y => (⟨y,Z' y⟩ : TangentBundle P M)) =ᶠ[𝓝 q]
      (fun y => (⟨y,Z y⟩ : TangentBundle P M)) := by
    filter_upwards [eZ] with y hy
    rw [hy]
  exact (connection M).isCovariantDerivativeOnUniv.congr_of_eventuallyEq
    hZ (hZ.congr_of_eventuallyEq ht) (by simp) eZ

/-- The full inner connection field agrees near the point under local differentiability alone. -/
theorem connection_eventually_germ {Y Z Y' Z' : (q : M) → TangentSpace P q} {q : M}
    (hZ : ∀ᶠ y in 𝓝 q, MDifferentiableAt P (P).tangent
      (fun z => (⟨z,Z z⟩ : TangentBundle P M)) y)
    (eY : ∀ᶠ y in 𝓝 q, Y y = Y' y) (eZ : ∀ᶠ y in 𝓝 q, Z y = Z' y) :
    ∀ᶠ y in 𝓝 q, connection M Z y (Y y) = connection M Z' y (Y' y) := by
  filter_upwards [hZ,eY,eventually_eventually_nhds.mpr eZ] with y hZy hYy hZeq
  rw [connection_germ hZy hZeq,hYy]

/-- Actual iterated curvature is local on its admitted derivative domain.
Only the differentiated field needs neighborhood regularity; no global field admission is used. -/
theorem curvature_germ {X Y Z X' Y' Z' : (q : M) → TangentSpace P q} {q : M}
    (hZ : ∀ᶠ y in 𝓝 q, MDifferentiableAt P (P).tangent
      (fun z => (⟨z,Z z⟩ : TangentBundle P M)) y)
    (hYZ : MDifferentiableAt P (P).tangent
      (fun y => (⟨y,connection M Z y (Y y)⟩ : TangentBundle P M)) q)
    (hXZ : MDifferentiableAt P (P).tangent
      (fun y => (⟨y,connection M Z y (X y)⟩ : TangentBundle P M)) q)
    (eX : ∀ᶠ y in 𝓝 q, X y = X' y) (eY : ∀ᶠ y in 𝓝 q, Y y = Y' y)
    (eZ : ∀ᶠ y in 𝓝 q, Z y = Z' y) :
    curvature M X Y Z q = curvature M X' Y' Z' q := by
  have hyz := connection_germ hYZ (connection_eventually_germ hZ eY eZ)
  have hxz := connection_germ hXZ (connection_eventually_germ hZ eX eZ)
  unfold curvature
  rw [hyz,hxz,eX.self_of_nhds,eY.self_of_nhds,
    connection_germ hZ.self_of_nhds eZ,Filter.EventuallyEq.mlieBracket_vectorField_eq eX eY]

end Germs

section LocalTransport
variable {N M : Type*} [TopologicalSpace N] [ChartedSpace Plane N] [IsManifold P ω N]
    [TopologicalSpace M] [ChartedSpace Plane M] [IsManifold P ω M]
    [RiemannianBundle (fun x : N => TangentSpace P x)]
    [RiemannianBundle (fun y : M => TangentSpace P y)]
    [IsContMDiffRiemannianBundle P 1 Plane (fun x : N => TangentSpace P x)]
    [IsContMDiffRiemannianBundle P 1 Plane (fun y : M => TangentSpace P y)]
variable (f : N → M) (sm : IsLocalDiffeomorph P P ω f)
    (hg : ∀ (x : N) (u v : TangentSpace P x),
      inner ℝ (mfderiv P P f x u) (mfderiv P P f x v) = inner ℝ u v)
include sm hg

/-- Local admitted fields suffice for the actual connection-field identity as a germ. -/
theorem connection_pullback_germ (Y Z : (y : M) → TangentSpace P y) (x : N)
    (hY : ∀ᶠ y in 𝓝 (f x), MDifferentiableAt P (P).tangent
      (fun z => (⟨z,Y z⟩ : TangentBundle P M)) y)
    (hZ : ∀ᶠ y in 𝓝 (f x), MDifferentiableAt P (P).tangent
      (fun z => (⟨z,Z z⟩ : TangentBundle P M)) y) :
    ∀ᶠ q in 𝓝 x, VectorField.mpullback P P f (fun y => connection M Z y (Y y)) q =
      connection N (VectorField.mpullback P P f Z) q (VectorField.mpullback P P f Y q) := by
  have hf := ((sm.mdifferentiable (by simp)) x).continuousAt
  filter_upwards [hf.eventually hY,hf.eventually hZ] with q hYq hZq
  exact connection_pullback f sm hg Y Z q hYq hZq

/-- Actual curvature naturality requires differentiability near the target point, not globally. -/
theorem curvature_natural_local (X Y Z : (y : M) → TangentSpace P y) (x : N)
    (hX : ∀ᶠ y in 𝓝 (f x), MDifferentiableAt P (P).tangent
      (fun z => (⟨z,X z⟩ : TangentBundle P M)) y)
    (hY : ∀ᶠ y in 𝓝 (f x), MDifferentiableAt P (P).tangent
      (fun z => (⟨z,Y z⟩ : TangentBundle P M)) y)
    (hZ : ∀ᶠ y in 𝓝 (f x), MDifferentiableAt P (P).tangent
      (fun z => (⟨z,Z z⟩ : TangentBundle P M)) y)
    (hYZ : MDifferentiableAt P (P).tangent
      (fun y => (⟨y,connection M Z y (Y y)⟩ : TangentBundle P M)) (f x))
    (hXZ : MDifferentiableAt P (P).tangent
      (fun y => (⟨y,connection M Z y (X y)⟩ : TangentBundle P M)) (f x)) :
    VectorField.mpullback P P f (curvature M X Y Z) x =
      curvature N (VectorField.mpullback P P f X) (VectorField.mpullback P P f Y)
        (VectorField.mpullback P P f Z) x := by
  have hyz := connection_pullback_germ f sm hg Y Z x hY hZ
  have hxz := connection_pullback_germ f sm hg X Z x hX hZ
  have hpYZ := hYZ.mpullback_vectorField (sm.contMDiff x)
    (sm.isInvertible_mfderiv (by simp) x) (by simp)
  have hpXZ := hXZ.mpullback_vectorField (sm.contMDiff x)
    (sm.isInvertible_mfderiv (by simp) x) (by simp)
  have h₁ := connection_pullback f sm hg X (fun y => connection M Z y (Y y)) x
    hX.self_of_nhds hYZ
  have h₂ := connection_pullback f sm hg Y (fun y => connection M Z y (X y)) x
    hY.self_of_nhds hXZ
  have hbr := VectorField.mpullback_mlieBracket hX.self_of_nhds hY.self_of_nhds
    (sm.contMDiff x) (by simp)
  have hlast : VectorField.mpullback P P f
      (fun y => connection M Z y (VectorField.mlieBracket P X Y y)) x =
      connection N (VectorField.mpullback P P f Z) x
        (VectorField.mlieBracket P (VectorField.mpullback P P f X)
          (VectorField.mpullback P P f Y) x) := by
    rw [← hbr]
    exact connection_direction f sm hg Z x (VectorField.mlieBracket P X Y (f x)) hZ.self_of_nhds
  unfold curvature
  simp only [VectorField.mpullback_apply,map_sub]
  change VectorField.mpullback P P f (fun y => connection M (fun y => connection M Z y (Y y)) y (X y)) x -
    VectorField.mpullback P P f (fun y => connection M (fun y => connection M Z y (X y)) y (Y y)) x -
    VectorField.mpullback P P f (fun y => connection M Z y (VectorField.mlieBracket P X Y y)) x = _
  rw [h₁,h₂,hlast,connection_germ hpYZ hyz,connection_germ hpXZ hxz]
  rfl

end LocalTransport

section Fermi
local instance : RiemannianBundle (fun p : Plane => TangentSpace P p) := ThinPartFermiCurvature.bundle
local instance : IsContMDiffRiemannianBundle P 1 Plane (fun p : Plane => TangentSpace P p) :=
  ⟨ThinPartFermiCurvature.metricMap,ThinPartFermiCurvature.smoothMetric.contMDiff.of_le (by simp),
    fun _ _ _ => rfl⟩

/-- Inner connection outputs for constant Fermi fields genuinely belong to the iterated domain. -/
theorem fermi_constant_output_regular (u v : Plane) (p : Plane) :
    ContMDiffAt P (P).tangent 1
      (fun q => (⟨q,connection Plane (fun _ => v) q u⟩ : TangentBundle P Plane)) p := by
  apply contMDiffAt_vectorSpace_iff_contDiffAt.mpr
  have he : (fun q => connection Plane (fun _ => v) q u) =
      (fun q : Plane => (-Real.cosh q.1*Real.sinh q.1*u.2*v.2,
        Real.tanh q.1*(u.1*v.2+u.2*v.1))) := by
    funext q
    exact ThinPartFermiCurvature.connection_constant q u v
  rw [he]
  simp only [Real.tanh_eq_sinh_div_cosh]
  fun_prop (disch := exact ne_of_gt (Real.cosh_pos _))

/-- Local constant coordinate germs determine actual curvature for every tangent triple. -/
theorem fermi_curvature_germ (X Y Z : Plane → Plane) (p u v w : Plane)
    (eX : X =ᶠ[𝓝 p] fun _ => u) (eY : Y =ᶠ[𝓝 p] fun _ => v)
    (eZ : Z =ᶠ[𝓝 p] fun _ => w) :
    ThinPartFermiCurvature.curvature X Y Z p =
      ThinPartFermiCurvature.metric p u w • v - ThinPartFermiCurvature.metric p v w • u := by
  have hZ : ∀ᶠ q in 𝓝 p, MDifferentiableAt P (P).tangent
      (fun r => (⟨r,w⟩ : TangentBundle P Plane)) q :=
    Filter.Eventually.of_forall (fun q =>
      (ThinPartFermiCurvature.constant_regular w).mdifferentiable (by simp) q)
  have h := curvature_germ hZ
    ((fermi_constant_output_regular v w p).mdifferentiableAt (by simp))
    ((fermi_constant_output_regular u w p).mdifferentiableAt (by simp)) eX.symm eY.symm eZ.symm
  rw [fermi_curvature,fermi_curvature] at h
  exact h.symm.trans (ThinPartFermiCurvature.curvature_constant p u v w)

/-- Every nondegenerate local constant coordinate frame has actual sectional value minus one. -/
theorem fermi_sectional_germ (X Y : Plane → Plane) (p u v : Plane)
    (eX : X =ᶠ[𝓝 p] fun _ => u) (eY : Y =ᶠ[𝓝 p] fun _ => v)
    (h : u.1*v.2-u.2*v.1 ≠ 0) :
    ThinPartFermiCurvature.metric p (ThinPartFermiCurvature.curvature X Y Y p) u /
      (ThinPartFermiCurvature.metric p u u*ThinPartFermiCurvature.metric p v v-
        (ThinPartFermiCurvature.metric p u v)^2) = -1 := by
  rw [fermi_curvature_germ X Y Y p u v v eX eY eY,
    ← ThinPartFermiCurvature.curvature_constant p u v v]
  exact ThinPartFermiCurvature.sectional_all p u v h

end Fermi
section LocalFrames
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M] [IsManifold P ω M]
variable (f : Plane → M) (sm : IsLocalDiffeomorph P P ω f)

/-- A genuine local coordinate extension using the actual analytic inverse branch. -/
def localFrame (p u : Plane) : (q : M) → TangentSpace P q :=
  VectorField.mpullback P P (sm p).localInverse (fun _ => u)

/-- The constructed local coordinate extension is analytic at its specified point. -/
theorem localFrame_regular (p u : Plane) :
    ContMDiffAt P (P).tangent ω
      (fun q => (⟨q,localFrame f sm p u q⟩ : TangentBundle P M)) (f p) := by
  exact (ThinPartFermiCurvature.constant_regular u _).mpullback_vectorField_preimage
    (sm p).contMDiffAt_localInverse
    ((sm p).localInverse_isLocalDiffeomorphAt.isInvertible_mfderiv (by simp)) (by simp)

/-- The entire constructed field has the prescribed constant germ in the original coordinates. -/
theorem localFrame_pullback (p u : Plane) :
    VectorField.mpullback P P f (localFrame f sm p u) =ᶠ[𝓝 p] (fun _ => u) := by
  let g := (sm p).localInverse
  have he : g ∘ f =ᶠ[𝓝 p] id := (sm p).localInverse_eventuallyEq_left
  have hc := (sm p).continuousAt_localInverse
  have hsource := (sm p).localInverse.open_source.mem_nhds (sm p).localInverse_mem_source
  have hf := (sm.mdifferentiable (by simp) p).continuousAt
  filter_upwards [he.eventuallyEq_nhds,hf.eventually hsource] with q hq hqs
  have hg := (sm p).localInverse.isLocalDiffeomorphAt P P ω hqs
  have hm := VectorField.mpullbackWithin_comp_of_right
    (V := fun _ : Plane => u) (s := Set.univ) (t := Set.univ)
    (hg.mdifferentiableAt (by simp)).mdifferentiableWithinAt
    (Set.mapsTo_univ _ _) (uniqueMDiffWithinAt_univ P)
    (by simpa only [mfderivWithin_univ] using (sm q).isInvertible_mfderiv (by simp))
  simp only [VectorField.mpullbackWithin_univ] at hm
  change VectorField.mpullback P P (g ∘ f) (fun _ => u) q =
    VectorField.mpullback P P f (localFrame f sm p u) q at hm
  rw [← hm]
  unfold VectorField.mpullback
  rw [mfderiv_eq_fderiv,hq.fderiv_eq]
  simp
  rfl

/-- Every constructed frame is analytic on an actual open inverse-branch neighborhood. -/
theorem localFrame_regular_near (p u : Plane) :
    ∀ᶠ q in 𝓝 (f p), ContMDiffAt P (P).tangent ω
      (fun r => (⟨r,localFrame f sm p u r⟩ : TangentBundle P M)) q := by
  filter_upwards [(sm p).localInverse.open_source.mem_nhds (sm p).localInverse_mem_source]
    with q hq
  have hd := (sm p).localInverse.isLocalDiffeomorphAt P P ω hq
  exact (ThinPartFermiCurvature.constant_regular u _).mpullback_vectorField_preimage
    hd.contMDiffAt (hd.isInvertible_mfderiv (by simp)) (by simp)

/-- Pullback through the actual inverse branch reverses full vector-field pullback as a germ. -/
theorem localInverse_pullback (p : Plane) (Y : (q : M) → TangentSpace P q) :
    VectorField.mpullback P P (sm p).localInverse (VectorField.mpullback P P f Y) =ᶠ[𝓝 (f p)] Y := by
  let g := (sm p).localInverse
  have he : f ∘ g =ᶠ[𝓝 (f p)] id := (sm p).localInverse_eventuallyEq_right
  filter_upwards [he.eventuallyEq_nhds,
    (sm p).localInverse.open_source.mem_nhds (sm p).localInverse_mem_source] with q hq hqs
  have hd := (sm p).localInverse.isLocalDiffeomorphAt P P ω hqs
  have hm := VectorField.mpullbackWithin_comp_of_right
    (V := Y) (s := Set.univ) (t := Set.univ)
    ((sm (g q)).mdifferentiableAt (by simp)).mdifferentiableWithinAt
    (Set.mapsTo_univ _ _) (uniqueMDiffWithinAt_univ P)
    (by simpa only [mfderivWithin_univ] using hd.isInvertible_mfderiv (by simp))
  simp only [VectorField.mpullbackWithin_univ] at hm
  change VectorField.mpullback P P (f ∘ g) Y q =
    VectorField.mpullback P P g (VectorField.mpullback P P f Y) q at hm
  rw [← hm]
  have hid : mfderiv P P (f ∘ g) q = ContinuousLinearMap.id ℝ Plane := by
    have hh := hq.mfderiv_eq (I := P) (I' := P)
    rw [mfderiv_id,ContinuousLinearMap.comp_id] at hh
    apply ContinuousLinearMap.ext
    intro v
    exact congrArg (fun L : Plane →L[ℝ] Plane => L v) hh
  unfold VectorField.mpullback
  rw [hid]
  change (ContinuousLinearMap.id ℝ Plane).inverse (Y ((f ∘ g) q)) = Y q
  have hinv : (ContinuousLinearMap.id ℝ Plane).inverse = ContinuousLinearMap.id ℝ Plane :=
    ContinuousLinearMap.inverse_eq (by ext <;> rfl) (by ext <;> rfl)
  rw [hinv]
  change Y ((f ∘ g) q) = Y q
  rw [hq.self_of_nhds]
  rfl

include sm in
/-- Actual local inverse branches descend differentiability of a full pulled tangent section. -/
theorem pullback_regular_descend (p : Plane) (Y : (q : M) → TangentSpace P q)
    (hY : MDifferentiableAt P (P).tangent
      (fun q => (⟨q,VectorField.mpullback P P f Y q⟩ : TangentBundle P Plane)) p) :
    MDifferentiableAt P (P).tangent
      (fun q => (⟨q,Y q⟩ : TangentBundle P M)) (f p) := by
  have hp : MDifferentiableAt P (P).tangent
      (fun q => (⟨q,VectorField.mpullback P P f Y q⟩ : TangentBundle P Plane))
      ((sm p).localInverse (f p)) := by
    rw [(sm p).localInverse_left_inv (sm p).localInverse_mem_target]
    exact hY
  have hd := hp.mpullback_vectorField (sm p).contMDiffAt_localInverse
    ((sm p).localInverse_isLocalDiffeomorphAt.isInvertible_mfderiv (by simp)) (by simp)
  apply hd.congr_of_eventuallyEq
  exact (localInverse_pullback f sm p Y).symm.mono (fun q h => by dsimp only; rw [h])

end LocalFrames

section LocalFrameCurvature
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M] [IsManifold P ω M]
    [RiemannianBundle (fun q : M => TangentSpace P q)]
    [IsContMDiffRiemannianBundle P 1 Plane (fun q : M => TangentSpace P q)]
local instance : RiemannianBundle (fun p : Plane => TangentSpace P p) := ThinPartFermiCurvature.bundle
local instance : IsContMDiffRiemannianBundle P 1 Plane (fun p : Plane => TangentSpace P p) :=
  ⟨ThinPartFermiCurvature.metricMap,ThinPartFermiCurvature.smoothMetric.contMDiff.of_le (by simp),
    fun _ _ _ => rfl⟩
variable (f : Plane → M) (sm : IsLocalDiffeomorph P P ω f)
    (hg : ∀ (p : Plane) (u v : TangentSpace P p),
      inner ℝ (mfderiv P P f p u) (mfderiv P P f p v) = inner ℝ u v)
include hg

/-- Analytic local coordinate frames have genuinely differentiable inner connection outputs. -/
theorem localFrame_output_regular (p u v : Plane) :
    MDifferentiableAt P (P).tangent (fun q =>
      (⟨q,connection M (localFrame f sm p v) q (localFrame f sm p u q)⟩ : TangentBundle P M)) (f p) := by
  let Y := localFrame f sm p u
  let Z := localFrame f sm p v
  have hY := (localFrame_regular_near f sm p u).mono
    (fun _ h => h.mdifferentiableAt (by simp))
  have hZ := (localFrame_regular_near f sm p v).mono
    (fun _ h => h.mdifferentiableAt (by simp))
  have ey := localFrame_pullback f sm p u
  have ez := localFrame_pullback f sm p v
  have hpZ : ∀ᶠ q in 𝓝 p, MDifferentiableAt P (P).tangent
      (fun r => (⟨r,VectorField.mpullback P P f Z r⟩ : TangentBundle P Plane)) q := by
    filter_upwards [ez.eventuallyEq_nhds] with q hq
    apply ((ThinPartFermiCurvature.constant_regular v).mdifferentiable (by simp) q).congr_of_eventuallyEq
    exact hq.mono (fun r hr => by dsimp only [Z]; rw [hr])
  have he₁ := connection_pullback_germ f sm hg Y Z p hY hZ
  have he₂ := connection_eventually_germ hpZ ey ez
  have he : ∀ᶠ q in 𝓝 p, VectorField.mpullback P P f (fun r => connection M Z r (Y r)) q =
      connection Plane (fun _ => v) q u := by
    filter_upwards [he₁,he₂] with q h₁ h₂
    exact h₁.trans h₂
  apply pullback_regular_descend f sm p
    (fun q => connection M Z q (Y q))
  apply ((fermi_constant_output_regular u v p).mdifferentiableAt (by simp)).congr_of_eventuallyEq
  exact he.mono (fun q hq => by dsimp only; rw [hq])

/-- Actual curvature on every constructed local tangent triple, with no output-regularity input. -/
theorem localFrame_curvature (p u v w : Plane) :
    curvature M (localFrame f sm p u) (localFrame f sm p v) (localFrame f sm p w) (f p) =
      mfderiv P P f p (ThinPartFermiCurvature.metric p u w • v -
        ThinPartFermiCurvature.metric p v w • u) := by
  have hr (a : Plane) := (localFrame_regular_near f sm p a).mono
    (fun _ h => h.mdifferentiableAt (by simp))
  have ht := curvature_natural_local f sm hg (localFrame f sm p u)
    (localFrame f sm p v) (localFrame f sm p w) p (hr u) (hr v) (hr w)
    (localFrame_output_regular f sm hg p v w) (localFrame_output_regular f sm hg p u w)
  rw [fermi_curvature] at ht
  have hc := ht.trans (fermi_curvature_germ _ _ _ p u v w
    (localFrame_pullback f sm p u) (localFrame_pullback f sm p v) (localFrame_pullback f sm p w))
  have he := congrArg (mfderiv P P f p) hc
  rw [pullback_forward f sm] at he
  exact he

/-- Every nondegenerate local coordinate tangent basis has actual target sectional value -1. -/
theorem localFrame_sectional (p u v : Plane) (h : u.1*v.2-u.2*v.1 ≠ 0) :
    inner ℝ (curvature M (localFrame f sm p u) (localFrame f sm p v)
      (localFrame f sm p v) (f p)) (mfderiv P P f p u) /
      (inner ℝ (mfderiv P P f p u) (mfderiv P P f p u) *
        inner ℝ (mfderiv P P f p v) (mfderiv P P f p v) -
        (inner ℝ (mfderiv P P f p u) (mfderiv P P f p v))^2) = -1 := by
  rw [localFrame_curvature f sm hg p u v v,hg,hg,hg,hg]
  simp only [ThinPartFermiCurvature.installed_inner]
  rw [← ThinPartFermiCurvature.curvature_constant p u v v]
  exact ThinPartFermiCurvature.sectional_all p u v h

/-- Every actual nondegenerate target tangent pair is realized by the constructed local frames. -/
theorem targetBasis_sectional (p : Plane) (U V : TangentSpace P (f p))
    (h : inner ℝ U U * inner ℝ V V - (inner ℝ U V)^2 ≠ 0) :
    let u := (mfderiv P P f p).inverse U
    let v := (mfderiv P P f p).inverse V
    inner ℝ (curvature M (localFrame f sm p u) (localFrame f sm p v)
      (localFrame f sm p v) (f p)) U /
      (inner ℝ U U * inner ℝ V V - (inner ℝ U V)^2) = -1 := by
  let u := (mfderiv P P f p).inverse U
  let v := (mfderiv P P f p).inverse V
  have hu : mfderiv P P f p u = U := (sm.isInvertible_mfderiv (by simp) p).self_apply_inverse U
  have hv : mfderiv P P f p v = V := (sm.isInvertible_mfderiv (by simp) p).self_apply_inverse V
  have hsource : ThinPartFermiCurvature.metric p u u * ThinPartFermiCurvature.metric p v v -
      (ThinPartFermiCurvature.metric p u v)^2 ≠ 0 := by
    rw [← ThinPartFermiCurvature.installed_inner p u u,
      ← ThinPartFermiCurvature.installed_inner p v v,
      ← ThinPartFermiCurvature.installed_inner p u v,← hg p u u,← hg p v v,← hg p u v,hu,hv]
    exact h
  have hdet : u.1*v.2-u.2*v.1 ≠ 0 := by
    intro hz
    apply hsource
    rw [ThinPartFermiCurvature.metric_gram,hz]
    simp
  have hc := localFrame_sectional f sm hg p u v hdet
  rw [hu,hv] at hc
  exact hc


end LocalFrameCurvature

section Native
open ThinPartEmbeddedCollar ThinPartAmbientCharts
variable (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ)

/-- Actual native quotient sectional curvature on every nondegenerate tangent pair,
using genuine analytic local frame extensions and the actual iterated Levi-Civita operator. -/
theorem native_sectional :
  letI := chartedSpace Γ h
  letI := analytic_manifold Γ h (ThinPartIsometryAnalytic.groups_analytic Γ)
  letI : RiemannianBundle (fun q : Ambient Γ => TangentSpace P q) :=
    ThinPartAmbientMetric.bundle Γ h (ThinPartIsometryAnalytic.groups_analytic Γ)
  letI : IsContMDiffRiemannianBundle P 1 Plane (fun q : Ambient Γ => TangentSpace P q) :=
    letI := ThinPartAmbientMetric.analytic_bundle Γ h (ThinPartIsometryAnalytic.groups_analytic Γ)
    IsContMDiffRiemannianBundle.of_le (n := ω) (by simp)
  ∀ (p : Plane) (U V : TangentSpace P (projection Γ p)),
    inner ℝ U U * inner ℝ V V - (inner ℝ U V)^2 ≠ 0 →
    let sm := projection_localDiffeomorph Γ h
    let u := (mfderiv P P (projection Γ) p).inverse U
    let v := (mfderiv P P (projection Γ) p).inverse V
    inner ℝ (curvature (Ambient Γ) (localFrame (projection Γ) sm p u)
      (localFrame (projection Γ) sm p v) (localFrame (projection Γ) sm p v) (projection Γ p)) U /
      (inner ℝ U U * inner ℝ V V - (inner ℝ U V)^2) = -1 := by
  letI := chartedSpace Γ h
  letI := analytic_manifold Γ h (ThinPartIsometryAnalytic.groups_analytic Γ)
  letI : RiemannianBundle (fun q : Ambient Γ => TangentSpace P q) :=
    ThinPartAmbientMetric.bundle Γ h (ThinPartIsometryAnalytic.groups_analytic Γ)
  letI : IsContMDiffRiemannianBundle P 1 Plane (fun q : Ambient Γ => TangentSpace P q) :=
    letI := ThinPartAmbientMetric.analytic_bundle Γ h (ThinPartIsometryAnalytic.groups_analytic Γ)
    IsContMDiffRiemannianBundle.of_le (n := ω) (by simp)
  letI : RiemannianBundle (fun p : Plane => TangentSpace P p) := ThinPartFermiCurvature.bundle
  letI : IsContMDiffRiemannianBundle P 1 Plane (fun p : Plane => TangentSpace P p) :=
    ⟨ThinPartFermiCurvature.metricMap,ThinPartFermiCurvature.smoothMetric.contMDiff.of_le (by simp),
      fun _ _ _ => rfl⟩
  intro p U V hUV
  exact targetBasis_sectional (projection Γ) (projection_localDiffeomorph Γ h)
    (fun p u v => (projection_metric Γ h p u v).trans
      (ThinPartFermiCurvature.installed_inner p u v).symm) p U V hUV

/-- The quotient has a genuine everywhere nonzero curvature vector on its local coordinate fields. -/
theorem native_curvature_nonzero :
  letI := chartedSpace Γ h
  letI := analytic_manifold Γ h (ThinPartIsometryAnalytic.groups_analytic Γ)
  letI : RiemannianBundle (fun q : Ambient Γ => TangentSpace P q) :=
    ThinPartAmbientMetric.bundle Γ h (ThinPartIsometryAnalytic.groups_analytic Γ)
  letI : IsContMDiffRiemannianBundle P 1 Plane (fun q : Ambient Γ => TangentSpace P q) :=
    letI := ThinPartAmbientMetric.analytic_bundle Γ h (ThinPartIsometryAnalytic.groups_analytic Γ)
    IsContMDiffRiemannianBundle.of_le (n := ω) (by simp)
  ∀ p : Plane,
    let sm := projection_localDiffeomorph Γ h
    curvature (Ambient Γ) (localFrame (projection Γ) sm p (1,0))
      (localFrame (projection Γ) sm p (0,1))
      (localFrame (projection Γ) sm p (0,1)) (projection Γ p) ≠ 0 := by
  letI := chartedSpace Γ h
  letI := analytic_manifold Γ h (ThinPartIsometryAnalytic.groups_analytic Γ)
  letI : RiemannianBundle (fun q : Ambient Γ => TangentSpace P q) :=
    ThinPartAmbientMetric.bundle Γ h (ThinPartIsometryAnalytic.groups_analytic Γ)
  letI : IsContMDiffRiemannianBundle P 1 Plane (fun q : Ambient Γ => TangentSpace P q) :=
    letI := ThinPartAmbientMetric.analytic_bundle Γ h (ThinPartIsometryAnalytic.groups_analytic Γ)
    IsContMDiffRiemannianBundle.of_le (n := ω) (by simp)
  letI : RiemannianBundle (fun p : Plane => TangentSpace P p) := ThinPartFermiCurvature.bundle
  letI : IsContMDiffRiemannianBundle P 1 Plane (fun p : Plane => TangentSpace P p) :=
    ⟨ThinPartFermiCurvature.metricMap,ThinPartFermiCurvature.smoothMetric.contMDiff.of_le (by simp),
      fun _ _ _ => rfl⟩
  intro p
  dsimp only
  rw [localFrame_curvature (projection Γ) (projection_localDiffeomorph Γ h)
    (fun p u v => (projection_metric Γ h p u v).trans
      (ThinPartFermiCurvature.installed_inner p u v).symm)]
  rw [← ThinPartFermiCurvature.curvature_constant p (1,0) (0,1) (0,1),
    ThinPartFermiCurvature.curvature_coordinate]
  apply projection_tangent_nonzero Γ h p
  intro hz
  have hf := congrArg Prod.fst hz
  simp only [Prod.fst_zero] at hf
  have hc := Real.cosh_pos p.1
  nlinarith

end Native

section Original
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M] [IsManifold P ω M]
    [RiemannianBundle (fun q : M => TangentSpace P q)]
    [IsContMDiffRiemannianBundle P 1 Plane (fun q : M => TangentSpace P q)]
variable (pr : ℍ → M)
    (sm : IsLocalDiffeomorph 𝓘(ℝ,ℂ) P ω pr)
    (hg : ∀ (z : ℍ) (u v : TangentSpace 𝓘(ℝ,ℂ) z),
      inner ℝ (mfderiv 𝓘(ℝ,ℂ) P pr z u) (mfderiv 𝓘(ℝ,ℂ) P pr z v) =
        upperMetric z (ThinPartFermiCovering.realTangent z u) (ThinPartFermiCovering.realTangent z v))

include sm in
/-- The original analytic covering in genuine Fermi coordinates has actual analytic local inverses. -/
theorem sourceProjection_local : IsLocalDiffeomorph P P ω (pr ∘ lift 1) := by
  let d : Diffeomorph P 𝓘(ℝ,ℂ) Plane ℍ ω :=
    { toEquiv := (ThinPartFermi.homeomorph 1 one_ne_zero).toEquiv
      contMDiff_toFun := ThinPartFermiCovering.lift_analytic 1
      contMDiff_invFun := ThinPartFermiCovering.inverse_analytic 1 }
  intro p
  exact (d.isLocalDiffeomorph p).comp P M (sm (lift 1 p))

include sm hg in
/-- The literal original covering metric law computes its entire Fermi pullback. -/
theorem sourceProjection_metric (p u v : Plane) :
    inner ℝ (mfderiv P P (pr ∘ lift 1) p u) (mfderiv P P (pr ∘ lift 1) p v) =
      ThinPartFermiCurvature.metric p u v := by
  have hf := mfderiv_comp p ((sm.mdifferentiable (by simp)) _)
    ((ThinPartFermiCovering.lift_analytic 1).mdifferentiable (by simp) p)
  rw [hf]
  change inner ℝ (mfderiv 𝓘(ℝ,ℂ) P pr (lift 1 p) (mfderiv P 𝓘(ℝ,ℂ) (lift 1) p u))
    (mfderiv 𝓘(ℝ,ℂ) P pr (lift 1 p) (mfderiv P 𝓘(ℝ,ℂ) (lift 1) p v)) = _
  rw [hg]
  change upperMetric (lift 1 p)
    (ThinPartFermiCovering.realTangent (lift 1 p) (ThinPartFermiCovering.liftTangent 1 p u))
    (ThinPartFermiCovering.realTangent (lift 1 p) (ThinPartFermiCovering.liftTangent 1 p v)) = _
  rw [ThinPartFermiCovering.lift_realTangent,ThinPartFermiCovering.lift_realTangent,
    ← ThinPartFermi.actual_fderiv]
  exact (ThinPartFermiCurvature.metric_native p u v).symm

include sm hg in
/-- Actual original-source sectional curvature on every target tangent basis at each covering lift.
The original metric C1 class is retained; no volume, compactness or topological-genus input is used. -/
theorem source_sectional (p : Plane) (U V : TangentSpace P (pr (lift 1 p)))
    (h : inner ℝ U U * inner ℝ V V - (inner ℝ U V)^2 ≠ 0) :
    let f := pr ∘ lift 1
    let hs := sourceProjection_local pr sm
    let u := (mfderiv P P f p).inverse U
    let v := (mfderiv P P f p).inverse V
    inner ℝ (curvature M (localFrame f hs p u) (localFrame f hs p v)
      (localFrame f hs p v) (f p)) U /
      (inner ℝ U U * inner ℝ V V - (inner ℝ U V)^2) = -1 := by
  letI : RiemannianBundle (fun p : Plane => TangentSpace P p) := ThinPartFermiCurvature.bundle
  exact targetBasis_sectional (pr ∘ lift 1) (sourceProjection_local pr sm)
    (fun p u v => (sourceProjection_metric pr sm hg p u v).trans
      (ThinPartFermiCurvature.installed_inner p u v).symm) p U V h

end Original

end Bolza.ThinPartCurvatureLocality
