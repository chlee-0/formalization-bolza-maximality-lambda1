/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThinPartCurvatureLocality

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Bolza.ThinPartCurvatureDirections
open Topology Bundle Filter
open scoped ContDiff Manifold Bundle UpperHalfPlane
open ThinPartFermi ThinPartConnectionTransport ThinPartCurvatureLocality
local notation "P" => 𝓘(ℝ, Plane)

section Directions
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M] [IsManifold P ω M]
    [RiemannianBundle (fun q : M => TangentSpace P q)]
    [IsContMDiffRiemannianBundle P 1 Plane (fun q : M => TangentSpace P q)]

/-- Alternation of the actual iterated operator uses the actual bracket sign law. -/
theorem curvature_swap (X Y Z : (q : M) → TangentSpace P q) (q : M) :
    curvature M X Y Z q = -curvature M Y X Z q := by
  unfold curvature
  rw [VectorField.mlieBracket_swap (I := P) (V := X) (W := Y)]
  simp only [Pi.neg_apply,map_neg]
  abel

/-- Direction-linearity identifies the actual entire inner connection field. -/
theorem connection_direction_add (X X' Z : (q : M) → TangentSpace P q) :
    (fun q => connection M Z q ((X + X') q)) =
      (fun q => connection M Z q (X q)) + (fun q => connection M Z q (X' q)) := by
  funext q
  exact map_add _ _ _

/-- Direction-linearity identifies the actual scalar-multiplied inner connection field. -/
theorem connection_direction_smul (f : M → ℝ) (X Z : (q : M) → TangentSpace P q) :
    (fun q => connection M Z q ((f • X) q)) =
      f • (fun q => connection M Z q (X q)) := by
  funext q
  exact (connection M Z q).map_smul (f q) (X q)

/-- First-slot additivity on the exact admitted inner-derivative domain. -/
theorem curvature_add_first (X X' Y Z : (q : M) → TangentSpace P q) (q : M)
    (hX : MDifferentiableAt P (P).tangent (fun y => (⟨y,X y⟩ : TangentBundle P M)) q)
    (hX' : MDifferentiableAt P (P).tangent (fun y => (⟨y,X' y⟩ : TangentBundle P M)) q)
    (hZX : MDifferentiableAt P (P).tangent
      (fun y => (⟨y,connection M Z y (X y)⟩ : TangentBundle P M)) q)
    (hZX' : MDifferentiableAt P (P).tangent
      (fun y => (⟨y,connection M Z y (X' y)⟩ : TangentBundle P M)) q) :
    curvature M (X + X') Y Z q = curvature M X Y Z q + curvature M X' Y Z q := by
  unfold curvature
  rw [connection_direction_add,VectorField.mlieBracket_add_left hX hX',
    (connection M).isCovariantDerivativeOnUniv.add hZX hZX']
  simp only [Pi.add_apply,map_add,IsAddApply.add_apply]
  abel

/-- First-slot scalarity; the scalar derivative cancels with the literal bracket term. -/
theorem curvature_smul_first (f : M → ℝ) (X Y Z : (q : M) → TangentSpace P q) (q : M)
    (hf : MDifferentiableAt P 𝓘(ℝ,ℝ) f q)
    (hX : MDifferentiableAt P (P).tangent (fun y => (⟨y,X y⟩ : TangentBundle P M)) q)
    (hZX : MDifferentiableAt P (P).tangent
      (fun y => (⟨y,connection M Z y (X y)⟩ : TangentBundle P M)) q) :
    curvature M (f • X) Y Z q = f q • curvature M X Y Z q := by
  unfold curvature
  rw [connection_direction_smul,VectorField.mlieBracket_smul_left hf hX,
    (connection M).isCovariantDerivativeOnUniv.leibniz hZX hf]
  simp only [Pi.smul_apply,map_smul,map_add,map_neg,IsAddApply.add_apply,
    IsSMulApply.smul_apply,ContinuousLinearMap.smulRight_apply]
  have hfx : (f • X) q = f q • X q := rfl
  rw [hfx,map_smul]
  module

/-- The exact universal inner-derivative admission law suffices for first-slot tensoriality. -/
theorem tensorial_first (Y Z : (q : M) → TangentSpace P q) (q : M)
    (hreg : ∀ X : (y : M) → TangentSpace P y,
      MDifferentiableAt P (P).tangent (fun y => (⟨y,X y⟩ : TangentBundle P M)) q →
      MDifferentiableAt P (P).tangent
        (fun y => (⟨y,connection M Z y (X y)⟩ : TangentBundle P M)) q) :
    TensorialAt P Plane (fun X => curvature M X Y Z q) q where
  smul hf hX := curvature_smul_first _ _ _ _ _ hf hX (hreg _ hX)
  add hX hX' := curvature_add_first _ _ _ _ _ hX hX' (hreg _ hX) (hreg _ hX')

/-- The same actual admission law gives tensoriality in the second direction. -/
theorem tensorial_second (X Z : (q : M) → TangentSpace P q) (q : M)
    (hreg : ∀ Y : (y : M) → TangentSpace P y,
      MDifferentiableAt P (P).tangent (fun y => (⟨y,Y y⟩ : TangentBundle P M)) q →
      MDifferentiableAt P (P).tangent
        (fun y => (⟨y,connection M Z y (Y y)⟩ : TangentBundle P M)) q) :
    TensorialAt P Plane (fun Y => curvature M X Y Z q) q where
  smul {f} {Y} hf hY := by
    rw [curvature_swap,curvature_smul_first _ _ _ _ _ hf hY (hreg _ hY),
      curvature_swap Y X Z q]
    simp
  add {Y} {Y'} hY hY' := by
    rw [curvature_swap,curvature_add_first _ _ _ _ _ hY hY' (hreg _ hY) (hreg _ hY'),
      curvature_swap Y X Z q,curvature_swap Y' X Z q]
    abel

/-- Both arbitrary differentiable direction extensions can be replaced by their actual values. -/
theorem directions_pointwise (X Y X' Y' Z : (q : M) → TangentSpace P q) (q : M)
    (hreg : ∀ V : (y : M) → TangentSpace P y,
      MDifferentiableAt P (P).tangent (fun y => (⟨y,V y⟩ : TangentBundle P M)) q →
      MDifferentiableAt P (P).tangent
        (fun y => (⟨y,connection M Z y (V y)⟩ : TangentBundle P M)) q)
    (hX : MDifferentiableAt P (P).tangent (fun y => (⟨y,X y⟩ : TangentBundle P M)) q)
    (hY : MDifferentiableAt P (P).tangent (fun y => (⟨y,Y y⟩ : TangentBundle P M)) q)
    (hX' : MDifferentiableAt P (P).tangent (fun y => (⟨y,X' y⟩ : TangentBundle P M)) q)
    (hY' : MDifferentiableAt P (P).tangent (fun y => (⟨y,Y' y⟩ : TangentBundle P M)) q)
    (eX : X q = X' q) (eY : Y q = Y' q) :
    curvature M X Y Z q = curvature M X' Y' Z q := by
  exact ((tensorial_first Y Z q hreg).pointwise hX hX' eX).trans
    ((tensorial_second X' Z q hreg).pointwise hY hY' eY)

end Directions

section Fermi
local instance : RiemannianBundle (fun p : Plane => TangentSpace P p) := ThinPartFermiCurvature.bundle
local instance : IsContMDiffRiemannianBundle P 1 Plane (fun p : Plane => TangentSpace P p) :=
  ⟨ThinPartFermiCurvature.metricMap,ThinPartFermiCurvature.smoothMetric.contMDiff.of_le (by simp),
    fun _ _ _ => rfl⟩

/-- Differentiable bundle sections in the actual coordinate plane have differentiable values. -/
theorem coordinate_field_differentiable (X : Plane → Plane) (p : Plane)
    (hX : MDifferentiableAt P (P).tangent
      (fun q => (⟨q,X q⟩ : TangentBundle P Plane)) p) : DifferentiableAt ℝ X p := by
  have hs : ContMDiff (P).tangent P ω (fun t : TangentBundle P Plane => t.2) :=
    contMDiff_snd_tangentBundle_modelSpace Plane P
  have hv : MDifferentiableAt P P X p := (hs.mdifferentiable (by simp) _).comp p hX
  exact mdifferentiableAt_iff_differentiableAt.mp hv

/-- The actual connection output is differentiable for every differentiable direction and constant Z. -/
theorem fermi_output_regular (w : Plane) (X : Plane → Plane) (p : Plane)
    (hX : MDifferentiableAt P (P).tangent
      (fun q => (⟨q,X q⟩ : TangentBundle P Plane)) p) :
    MDifferentiableAt P (P).tangent
      (fun q => (⟨q,connection Plane (fun _ => w) q (X q)⟩ : TangentBundle P Plane)) p := by
  have hx := coordinate_field_differentiable X p hX
  have he : (fun q => connection Plane (fun _ => w) q (X q)) =
      (fun q : Plane => (-Real.cosh q.1*Real.sinh q.1*(X q).2*w.2,
        Real.tanh q.1*((X q).1*w.2+(X q).2*w.1))) := by
    funext q
    exact ThinPartFermiCurvature.connection_constant q (X q) w
  have hv : DifferentiableAt ℝ (fun q => connection Plane (fun _ => w) q (X q)) p := by
    rw [he]
    have ht := (ThinPartCollarIntegrals.tanh_derivative p.1).differentiableAt.comp p differentiableAt_fst
    exact ((((differentiableAt_fst.cosh.neg.mul differentiableAt_fst.sinh).mul hx.snd).mul_const w.2).prodMk
      (ht.mul ((hx.fst.mul_const w.2).add (hx.snd.mul_const w.1))))
  apply (mdifferentiableAt_totalSpace P _).mpr
  refine ⟨mdifferentiableAt_id,?_⟩
  convert! hv.mdifferentiableAt with y
  simp

/-- Actual curvature for arbitrary differentiable directions with a constant third field.
Its inner-derivative domain is proved, not assumed. -/
theorem fermi_arbitrary_directions (X Y : Plane → Plane) (p w : Plane)
    (hX : MDifferentiableAt P (P).tangent
      (fun q => (⟨q,X q⟩ : TangentBundle P Plane)) p)
    (hY : MDifferentiableAt P (P).tangent
      (fun q => (⟨q,Y q⟩ : TangentBundle P Plane)) p) :
    ThinPartFermiCurvature.curvature X Y (fun _ => w) p =
      ThinPartFermiCurvature.metric p (X p) w • Y p -
        ThinPartFermiCurvature.metric p (Y p) w • X p := by
  have hc (v : Plane) := (ThinPartFermiCurvature.constant_regular v).mdifferentiable (by simp) p
  have h := directions_pointwise X Y (fun _ => X p) (fun _ => Y p) (fun _ => w) p
    (fun V hv => fermi_output_regular w V p hv) hX hY (hc _) (hc _) rfl rfl
  rw [fermi_curvature,fermi_curvature] at h
  exact h.trans (ThinPartFermiCurvature.curvature_constant p (X p) (Y p) w)

end Fermi
section FrameDirections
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

/-- Actual frame connection outputs admit every direction differentiable at the point.
No neighborhood differentiability of the direction is required. -/
theorem frame_output_regular_any (p w : Plane) (X : (q : M) → TangentSpace P q)
    (hX : MDifferentiableAt P (P).tangent
      (fun q => (⟨q,X q⟩ : TangentBundle P M)) (f p)) :
    MDifferentiableAt P (P).tangent (fun q =>
      (⟨q,connection M (localFrame f sm p w) q (X q)⟩ : TangentBundle P M)) (f p) := by
  let Z := localFrame f sm p w
  let U := VectorField.mpullback P P f X
  have hZ := (localFrame_regular_near f sm p w).mono
    (fun _ h => h.mdifferentiableAt (by simp))
  have hf := (sm.mdifferentiable (by simp) p).continuousAt
  have ez := localFrame_pullback f sm p w
  have he : ∀ᶠ q in 𝓝 p, VectorField.mpullback P P f
      (fun r => connection M Z r (X r)) q = connection Plane (fun _ => w) q (U q) := by
    filter_upwards [hf.eventually hZ,ez.eventuallyEq_nhds] with q hZq heq
    have hd := connection_direction f sm hg Z q (X (f q)) hZq
    have hz : MDifferentiableAt P (P).tangent
        (fun r => (⟨r,VectorField.mpullback P P f Z r⟩ : TangentBundle P Plane)) q := by
      apply ((ThinPartFermiCurvature.constant_regular w).mdifferentiable (by simp) q).congr_of_eventuallyEq
      exact heq.mono (fun r hr => by dsimp only [Z]; rw [hr])
    have hc := connection_germ hz heq
    exact hd.trans (congrArg (fun L => L (U q)) hc)
  have hpX := hX.mpullback_vectorField (sm.contMDiff p)
    (sm.isInvertible_mfderiv (by simp) p) (by simp)
  apply pullback_regular_descend f sm p (fun q => connection M Z q (X q))
  apply (fermi_output_regular w U p hpX).congr_of_eventuallyEq
  exact he.mono (fun q hq => by dsimp only; rw [hq])

omit hg in
/-- Each actual analytic inverse-branch frame has the prescribed tangent value. -/
theorem localFrame_value (p u : Plane) :
    localFrame f sm p u (f p) = mfderiv P P f p u := by
  have h := pullback_forward f sm (localFrame f sm p u) p
  rw [(localFrame_pullback f sm p u).self_of_nhds] at h
  exact h.symm

/-- Both direction extensions are arbitrary differentiable fields; the third field is the
actual analytic inverse-branch frame. The output-regularity law is derived. -/
theorem frame_arbitrary_directions (p w : Plane) (X Y : (q : M) → TangentSpace P q)
    (hX : MDifferentiableAt P (P).tangent (fun q => (⟨q,X q⟩ : TangentBundle P M)) (f p))
    (hY : MDifferentiableAt P (P).tangent (fun q => (⟨q,Y q⟩ : TangentBundle P M)) (f p)) :
    curvature M X Y (localFrame f sm p w) (f p) =
      inner ℝ (X (f p)) (localFrame f sm p w (f p)) • Y (f p) -
        inner ℝ (Y (f p)) (localFrame f sm p w (f p)) • X (f p) := by
  let u := (mfderiv P P f p).inverse (X (f p))
  let v := (mfderiv P P f p).inverse (Y (f p))
  have hu : mfderiv P P f p u = X (f p) := (sm.isInvertible_mfderiv (by simp) p).self_apply_inverse _
  have hv : mfderiv P P f p v = Y (f p) := (sm.isInvertible_mfderiv (by simp) p).self_apply_inverse _
  have hc (a : Plane) := (localFrame_regular f sm p a).mdifferentiableAt (by simp)
  have he := directions_pointwise X Y (localFrame f sm p u) (localFrame f sm p v)
    (localFrame f sm p w) (f p) (fun V hV => frame_output_regular_any f sm hg p w V hV)
    hX hY (hc u) (hc v) (by rw [localFrame_value f sm p u,hu])
    (by rw [localFrame_value f sm p v,hv])
  rw [he,localFrame_curvature f sm hg p u v w,localFrame_value f sm p w]
  rw [map_sub,map_smul,map_smul,← ThinPartFermiCurvature.installed_inner p u w,
    ← ThinPartFermiCurvature.installed_inner p v w,← hg p u w,← hg p v w,hu,hv]

end FrameDirections

section Native
open ThinPartEmbeddedCollar ThinPartAmbientCharts
variable (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ)

/-- Actual native direction-extension independence with the analytic third frame retained. -/
theorem native_arbitrary_directions :
  letI := chartedSpace Γ h
  letI := analytic_manifold Γ h (ThinPartIsometryAnalytic.groups_analytic Γ)
  letI : RiemannianBundle (fun q : Ambient Γ => TangentSpace P q) :=
    ThinPartAmbientMetric.bundle Γ h (ThinPartIsometryAnalytic.groups_analytic Γ)
  letI : IsContMDiffRiemannianBundle P 1 Plane (fun q : Ambient Γ => TangentSpace P q) :=
    letI := ThinPartAmbientMetric.analytic_bundle Γ h (ThinPartIsometryAnalytic.groups_analytic Γ)
    IsContMDiffRiemannianBundle.of_le (n := ω) (by simp)
  ∀ (p w : Plane) (X Y : (q : Ambient Γ) → TangentSpace P q),
    MDifferentiableAt P (P).tangent (fun q => (⟨q,X q⟩ : TangentBundle P (Ambient Γ))) (projection Γ p) →
    MDifferentiableAt P (P).tangent (fun q => (⟨q,Y q⟩ : TangentBundle P (Ambient Γ))) (projection Γ p) →
    let Z := localFrame (projection Γ) (projection_localDiffeomorph Γ h) p w
    curvature (Ambient Γ) X Y Z (projection Γ p) =
      inner ℝ (X (projection Γ p)) (Z (projection Γ p)) • Y (projection Γ p) -
        inner ℝ (Y (projection Γ p)) (Z (projection Γ p)) • X (projection Γ p) := by
  letI := chartedSpace Γ h
  letI := analytic_manifold Γ h (ThinPartIsometryAnalytic.groups_analytic Γ)
  letI : RiemannianBundle (fun q : Ambient Γ => TangentSpace P q) :=
    ThinPartAmbientMetric.bundle Γ h (ThinPartIsometryAnalytic.groups_analytic Γ)
  letI : IsContMDiffRiemannianBundle P 1 Plane (fun q : Ambient Γ => TangentSpace P q) :=
    letI := ThinPartAmbientMetric.analytic_bundle Γ h (ThinPartIsometryAnalytic.groups_analytic Γ)
    IsContMDiffRiemannianBundle.of_le (n := ω) (by simp)
  letI : RiemannianBundle (fun p : Plane => TangentSpace P p) := ThinPartFermiCurvature.bundle
  intro p w X Y hX hY
  exact frame_arbitrary_directions (projection Γ) (projection_localDiffeomorph Γ h)
    (fun p u v => (projection_metric Γ h p u v).trans
      (ThinPartFermiCurvature.installed_inner p u v).symm) p w X Y hX hY

end Native

section Original
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M] [IsManifold P ω M]
    [RiemannianBundle (fun q : M => TangentSpace P q)]
    [IsContMDiffRiemannianBundle P 1 Plane (fun q : M => TangentSpace P q)]
variable (pr : ℍ → M) (sm : IsLocalDiffeomorph 𝓘(ℝ,ℂ) P ω pr)
    (hg : ∀ (z : ℍ) (u v : TangentSpace 𝓘(ℝ,ℂ) z),
      inner ℝ (mfderiv 𝓘(ℝ,ℂ) P pr z u) (mfderiv 𝓘(ℝ,ℂ) P pr z v) =
        upperMetric z (ThinPartFermiCovering.realTangent z u) (ThinPartFermiCovering.realTangent z v))
include hg
/-- Actual original-atlas direction-extension independence under the literal covering metric law. -/
theorem source_arbitrary_directions (p w : Plane) (X Y : (q : M) → TangentSpace P q)
    (hX : MDifferentiableAt P (P).tangent
      (fun q => (⟨q,X q⟩ : TangentBundle P M)) (pr (lift 1 p)))
    (hY : MDifferentiableAt P (P).tangent
      (fun q => (⟨q,Y q⟩ : TangentBundle P M)) (pr (lift 1 p))) :
    let f := pr ∘ lift 1
    let Z := localFrame f (sourceProjection_local pr sm) p w
    curvature M X Y Z (f p) =
      inner ℝ (X (f p)) (Z (f p)) • Y (f p) - inner ℝ (Y (f p)) (Z (f p)) • X (f p) := by
  letI : RiemannianBundle (fun p : Plane => TangentSpace P p) := ThinPartFermiCurvature.bundle
  exact frame_arbitrary_directions (pr ∘ lift 1) (sourceProjection_local pr sm)
    (fun p u v => (sourceProjection_metric pr sm hg p u v).trans
      (ThinPartFermiCurvature.installed_inner p u v).symm) p w X Y hX hY

end Original

end Bolza.ThinPartCurvatureDirections
