/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThinPartSourceSymmetry

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 40000
namespace Bolza.ThinPartSourceEquivariance
open Topology Set Filter MeasureTheory Bundle
open scoped ContDiff Manifold Bundle UpperHalfPlane ENNReal InnerProductSpace
open ThinPartFermi ThinPartEmbeddedCollar ThinPartAmbientCharts
local notation "P" => 𝓘(ℝ,Plane)
variable {M : Type*} [PseudoEMetricSpace M] [ChartedSpace Plane M] [IsManifold P ω M]
    [MeasurableSpace M] [BorelSpace M] [RiemannianBundle (fun y : M => TangentSpace P y)]
variable (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ) (pr : ℍ → M) (e : Ambient Γ ≃ₜ M)
    (ep : ∀ z,e (ambientProjection Γ z)=pr z) (sm : IsLocalDiffeomorph 𝓘(ℝ,ℂ) P ω pr)
    (hg : ∀ (z : ℍ) (u v : TangentSpace 𝓘(ℝ,ℂ) z),
      inner ℝ (mfderiv 𝓘(ℝ,ℂ) P pr z u) (mfderiv 𝓘(ℝ,ℂ) P pr z v) =
        upperMetric z (ThinPartFermiCovering.realTangent z u) (ThinPartFermiCovering.realTangent z v))
variable (F : Diffeomorph P P M M ω)
    (hF : ∀ (y : M) (u v : TangentSpace P y),
      inner ℝ (mfderiv P P F y u) (mfderiv P P F y v)=inner ℝ u v)
local notation "μ" => ThinPartSourceVolume.metricVolume Γ h e
local notation "eF" => e.trans F.toHomeomorph
local notation "μF" => ThinPartSourceVolume.metricVolume Γ h eF
local notation "epF" => ThinPartSourceSymmetry.moved_projection Γ h pr e ep F
local notation "smF" => ThinPartSourceSymmetry.moved_local pr sm F
local notation "hgF" => ThinPartSourceSymmetry.moved_metric pr sm hg F hF
local notation "U" => ThinPartSourceVolume.scalarL2Equiv Γ h pr e ep sm hg
local notation "UF" => ThinPartSourceVolume.scalarL2Equiv Γ h (F ∘ pr) eF epF smF hgF
local notation "S" => ThinPartSourceSymmetry.scalarPull Γ h pr e ep sm hg F hF

include ep sm hg hF in
/-- Composing an actual source cover with a metric diffeomorphism does not change
the independent original metric volume. -/
theorem moved_volume : μF = μ :=
  (ThinPartSourceAtlasVolume.atlasVolume_eq Γ h (F ∘ pr) eF epF smF hgF).symm.trans
    (ThinPartSourceAtlasVolume.atlasVolume_eq Γ h pr e ep sm hg)

/-- The canonical L2 identification for literally equal measures. -/
def measureL2 {ν ξ : Measure M} (he : ν = ξ) : Lp ℝ 2 ν ≃ₗᵢ[ℝ] Lp ℝ 2 ξ := by
  let L := Lp.compMeasurePreservingₗᵢ (E := ℝ) (p := 2) ℝ id
    (show MeasurePreserving id ξ ν from ⟨measurable_id,(Measure.map_id).trans he.symm⟩)
  refine { toLinearEquiv := { L.toLinearMap with
    invFun := Lp.compMeasurePreserving id
      (show MeasurePreserving id ν ξ from ⟨measurable_id,(Measure.map_id).trans he⟩)
    left_inv := ?_
    right_inv := ?_ }, norm_map' := L.norm_map }
  · subst ξ
    intro x
    change Lp.compMeasurePreserving id _ (Lp.compMeasurePreserving id _ x)=x
    simp
  · subst ξ
    intro x
    change Lp.compMeasurePreserving id _ (Lp.compMeasurePreserving id _ x)=x
    simp

theorem measureL2_ae {ν ξ : Measure M} (he : ν = ξ) (x : Lp ℝ 2 ν) :
    ∀ᵐ y ∂ξ,measureL2 he x y=x y :=
  Lp.coeFn_compMeasurePreserving x _

theorem measureL2_self (ν : Measure M) (x : Lp ℝ 2 ν) : measureL2 rfl x=x := by
  change Lp.compMeasurePreserving id _ x=x
  simp

/-- Rebase to the moved cover by equality of actual measures, without composing scalars. -/
def rebase : Lp ℝ 2 μ ≃ₗᵢ[ℝ] Lp ℝ 2 μF :=
  measureL2 (moved_volume Γ h pr e ep sm hg F hF).symm

include ep sm hg hF in
theorem rebase_ae (x : Lp ℝ 2 μ) :
    ∀ᵐ y ∂μF,rebase Γ h pr e ep sm hg F hF x y=x y := by
  unfold rebase
  exact measureL2_ae (ν := μ) (ξ := μF) (moved_volume Γ h pr e ep sm hg F hF).symm x

include ep sm hg hF in
/-- The same native scalar is obtained by pulling the original scalar through F,
or by using the genuinely moved source reconstruction. -/
theorem scalar_native (x : Lp ℝ 2 μ) :
    U (S x) = UF (rebase Γ h pr e ep sm hg F hF x) := by
  apply Lp.ext
  filter_upwards [ThinPartSourceVolume.scalarPull_ae Γ h pr e ep sm hg (S x),
    (ThinPartSourceVolume.measurePreserving Γ h pr e ep sm hg).quasiMeasurePreserving.ae
      (ThinPartSourceSymmetry.scalarPull_ae Γ h pr e ep sm hg F hF x),
    ThinPartSourceVolume.scalarPull_ae Γ h (F ∘ pr) eF epF smF hgF
      (rebase Γ h pr e ep sm hg F hF x),
    (ThinPartSourceVolume.measurePreserving Γ h (F ∘ pr) eF epF smF hgF).quasiMeasurePreserving.ae
      (rebase_ae Γ h pr e ep sm hg F hF x)] with q h1 h2 h3 h4
  exact (h1.trans h2).trans (h3.trans h4).symm

variable [IsContMDiffRiemannianBundle P 1 Plane (fun y : M => TangentSpace P y)]

/-- The full intrinsic graph is unchanged by literal equality of measures. -/
theorem represents_measure_congr {ν ξ : Measure M} (he : ν=ξ) (x f : Lp ℝ 2 ν) :
    ThinPartIntrinsicSpectrum.Represents ν x f ↔
      ThinPartIntrinsicSpectrum.Represents ξ (measureL2 he x) (measureL2 he f) := by
  subst ξ
  simp only [measureL2_self]

include ep sm hg hF in
/-- Both source constructions specify the identical full intrinsic weak-form graph.
Every admitted H1 value and every gradient representative is retained. -/
theorem metric_rebase (x f : Lp ℝ 2 μ) :
    ThinPartMetricWeakForm.Represents Γ h e x f ↔
      ThinPartMetricWeakForm.Represents Γ h eF
        (rebase Γ h pr e ep sm hg F hF x) (rebase Γ h pr e ep sm hg F hF f) := by
  simpa only [ThinPartMetricWeakForm.Represents,ThinPartMetricWeakForm.IsWeakGradient,
    ThinPartIntrinsicSpectrum.Represents,ThinPartIntrinsicSpectrum.IsWeakGradient,rebase] using
    (represents_measure_congr (ν := μ) (ξ := μF) (moved_volume Γ h pr e ep sm hg F hF).symm x f)

variable (A : ThinPartAmbientL2.Cover Γ h)

include ep sm hg hF A in
/-- The actual scalar symmetry preserves the entire intrinsic metric weak-form graph.
This is obtained from full source reconstruction, with no smooth-core premise. -/
theorem metric_graph (x f : Lp ℝ 2 μ) :
    ThinPartMetricWeakForm.Represents Γ h e (S x) (S f) ↔
      ThinPartMetricWeakForm.Represents Γ h e x f := by
  rw [ThinPartMetricWeakForm.represents_iff Γ h e pr ep sm hg A,
    ThinPartSourceOperator.represents_iff_native Γ h pr e ep sm hg A,
    scalar_native Γ h pr e ep sm hg F hF x,scalar_native Γ h pr e ep sm hg F hF f]
  rw [← ThinPartSourceOperator.represents_iff_native Γ h (F ∘ pr) eF epF smF hgF A,
    ← ThinPartMetricWeakForm.represents_iff Γ h eF (F ∘ pr) epF smF hgF A]
  exact (metric_rebase Γ h pr e ep sm hg F hF x f).symm

/-- The actual scalar pullback is surjective, with inverse provided by the two
complete source/native reconstructions. -/
def scalarEquiv : Lp ℝ 2 μ ≃ₗᵢ[ℝ] Lp ℝ 2 μ :=
  ((rebase Γ h pr e ep sm hg F hF).trans UF).trans (U).symm

include ep sm hg hF in
theorem scalarEquiv_apply (x : Lp ℝ 2 μ) : scalarEquiv Γ h pr e ep sm hg F hF x=S x := by
  change (U).symm (UF (rebase Γ h pr e ep sm hg F hF x))=S x
  apply (U).injective
  exact ((U).apply_symm_apply _).trans (scalar_native Γ h pr e ep sm hg F hF x).symm

local notation "T" => ThinPartSourceOperator.laplace Γ h pr e ep sm hg A
local notation "D" => ThinPartSourceOperator.operatorDomain Γ h pr e ep sm hg A

include ep sm hg hF in
/-- Exact invariance of the complete original stronger operator graph. -/
theorem operator_graph (x f : Lp ℝ 2 μ) :
    (∃ hx : S x ∈ D,T ⟨S x,hx⟩=S f) ↔ (∃ hx : x ∈ D,T ⟨x,hx⟩=f) := by
  rw [ThinPartMetricWeakForm.operator_graph_iff Γ h e pr ep sm hg A,
    ThinPartMetricWeakForm.operator_graph_iff Γ h e pr ep sm hg A]
  exact metric_graph Γ h pr e ep sm hg F hF A x f

include ep sm hg hF in
/-- Every original operator-domain value remains in the full domain after symmetry. -/
theorem domain_pull (x : Lp ℝ 2 μ) (hx : x ∈ D) : S x ∈ D :=
  ((operator_graph Γ h pr e ep sm hg F hF A x (T ⟨x,hx⟩)).mpr ⟨hx,rfl⟩).choose

include ep sm hg hF in
/-- Naturality holds on every stronger-domain value, including nonsmooth values. -/
theorem laplace_pull (x : Lp ℝ 2 μ) (hx : x ∈ D) :
    T ⟨S x,domain_pull Γ h pr e ep sm hg F hF A x hx⟩=S (T ⟨x,hx⟩) :=
  ((operator_graph Γ h pr e ep sm hg F hF A x (T ⟨x,hx⟩)).mpr ⟨hx,rfl⟩).choose_spec

include ep sm hg hF in
/-- Domain invariance in both directions, using actual L2 surjectivity. -/
theorem domain_iff (x : Lp ℝ 2 μ) : S x ∈ D ↔ x ∈ D := by
  constructor
  · intro hx
    let L := scalarEquiv Γ h pr e ep sm hg F hF
    let y : Lp ℝ 2 μ := (scalarEquiv Γ h pr e ep sm hg F hF).symm (T ⟨S x,hx⟩)
    have hy : S y=T ⟨S x,hx⟩ := by
      exact (scalarEquiv_apply Γ h pr e ep sm hg F hF y).symm.trans
        (L.apply_symm_apply (T ⟨S x,hx⟩))
    exact ((operator_graph Γ h pr e ep sm hg F hF A x y).mp ⟨hx,hy.symm⟩).choose
  · exact domain_pull Γ h pr e ep sm hg F hF A x

include ep sm hg hF in
/-- All eigenspaces, with their complete operator-domain conditions, are invariant. -/
theorem eigenspace_iff (lambda : ℝ) (x : Lp ℝ 2 μ) :
    S x ∈ ThinPartSourceOperator.eigenspace Γ h pr e ep sm hg A lambda ↔
      x ∈ ThinPartSourceOperator.eigenspace Γ h pr e ep sm hg A lambda := by
  rw [ThinPartSourceOperator.eigenspace_iff Γ h pr e ep sm hg A,
    ThinPartSourceOperator.eigenspace_iff Γ h pr e ep sm hg A,← map_smul S]
  exact operator_graph Γ h pr e ep sm hg F hF A x (lambda • x)

include ep sm hg hF in
/-- The complementary space to every complete eigenspace is preserved as well. -/
theorem orthogonal_iff (lambda : ℝ) (x : Lp ℝ 2 μ) :
    S x ∈ (ThinPartSourceOperator.eigenspace Γ h pr e ep sm hg A lambda)ᗮ ↔
      x ∈ (ThinPartSourceOperator.eigenspace Γ h pr e ep sm hg A lambda)ᗮ := by
  let E := ThinPartSourceOperator.eigenspace Γ h pr e ep sm hg A lambda
  let L := scalarEquiv Γ h pr e ep sm hg F hF
  have hL (y : Lp ℝ 2 μ) : L y=S y := scalarEquiv_apply Γ h pr e ep sm hg F hF y
  constructor
  · intro hx
    apply (E.mem_orthogonal x).mpr
    intro y hy
    have hh := (E.mem_orthogonal (S x)).mp hx (S y)
      ((eigenspace_iff Γ h pr e ep sm hg F hF A lambda y).mpr hy)
    rw [← hL y,← hL x,L.inner_map_map] at hh
    exact hh
  · intro hx
    apply (E.mem_orthogonal (S x)).mpr
    intro y hy
    obtain ⟨z,rfl⟩ := L.surjective y
    have hz : z ∈ E := (eigenspace_iff Γ h pr e ep sm hg F hF A lambda z).mp (by rwa [← hL z])
    rw [← hL x,L.inner_map_map]
    exact (E.mem_orthogonal x).mp hx z hz

include ep sm hg hF in
/-- The actual full eigenspace projection commutes with the scalar symmetry. -/
theorem projection_pull (lambda : ℝ)
    [ (ThinPartSourceOperator.eigenspace Γ h pr e ep sm hg A lambda).HasOrthogonalProjection ]
    (x : Lp ℝ 2 μ) :
    (ThinPartSourceOperator.eigenspace Γ h pr e ep sm hg A lambda).starProjection (S x)=
      S ((ThinPartSourceOperator.eigenspace Γ h pr e ep sm hg A lambda).starProjection x) := by
  let E := ThinPartSourceOperator.eigenspace Γ h pr e ep sm hg A lambda
  apply E.eq_starProjection_of_mem_orthogonal
  · exact (eigenspace_iff Γ h pr e ep sm hg F hF A lambda _).mpr (E.starProjection_apply_mem x)
  · rw [← map_sub S]
    exact (orthogonal_iff Γ h pr e ep sm hg F hF A lambda _).mpr (E.sub_starProjection_mem_orthogonal x)

include ep sm hg hF in
/-- The entire resolvent commutes, using the derived full-domain graph law. -/
theorem resolvent_pull (f : Lp ℝ 2 μ) :
    ThinPartSourceOperator.resolvent Γ h pr e ep sm hg A (S f)=
      S (ThinPartSourceOperator.resolvent Γ h pr e ep sm hg A f) := by
  let u := ThinPartSourceOperator.shiftedElement Γ h pr e ep sm hg A f
  have hu : (u : Lp ℝ 2 μ)=ThinPartSourceOperator.resolvent Γ h pr e ep sm hg A f := rfl
  have hv := ThinPartSourceOperator.resolvent_shifted Γ h pr e ep sm hg A
    ⟨S (u : Lp ℝ 2 μ),domain_pull Γ h pr e ep sm hg F hF A (u : Lp ℝ 2 μ) u.property⟩
  rw [laplace_pull Γ h pr e ep sm hg F hF A (u : Lp ℝ 2 μ) u.property,← map_add S] at hv
  have hi : T ⟨(u : Lp ℝ 2 μ),u.property⟩+(u : Lp ℝ 2 μ)=f :=
    ThinPartSourceOperator.shifted_inverse Γ h pr e ep sm hg A f
  rw [hi] at hv
  exact hv

/-- Composition-defined full graph symmetry respects literal equality of measures. -/
theorem graph_measure_congr {ν ξ : Measure M} (he : ν=ξ) (f : M → M)
    (hn : MeasurePreserving f ν ν) (hx : MeasurePreserving f ξ ξ) :
    (∀ x y : Lp ℝ 2 ν,ThinPartIntrinsicSpectrum.Represents ν
      (Lp.compMeasurePreserving f hn x) (Lp.compMeasurePreserving f hn y) ↔
        ThinPartIntrinsicSpectrum.Represents ν x y) ↔
    (∀ x y : Lp ℝ 2 ξ,ThinPartIntrinsicSpectrum.Represents ξ
      (Lp.compMeasurePreserving f hx x) (Lp.compMeasurePreserving f hx y) ↔
        ThinPartIntrinsicSpectrum.Represents ξ x y) := by
  subst ξ
  rfl

include ep sm hg hF A in
/-- Full equivariance for the independently defined installed-metric/atlas graph.
The scalar transformation here is literal composition by the actual diffeomorphism. -/
theorem atlas_graph : ∀ (x f : Lp ℝ 2 (ThinPartSourceAtlasVolume.atlasVolume (M := M))),
    ThinPartIntrinsicSpectrum.Represents (ThinPartSourceAtlasVolume.atlasVolume (M := M))
      (Lp.compMeasurePreserving F (ThinPartSourceSymmetry.atlas_measurePreserving Γ h pr e ep sm hg F hF) x)
      (Lp.compMeasurePreserving F (ThinPartSourceSymmetry.atlas_measurePreserving Γ h pr e ep sm hg F hF) f) ↔
    ThinPartIntrinsicSpectrum.Represents (ThinPartSourceAtlasVolume.atlasVolume (M := M)) x f := by
  have hc := graph_measure_congr (ThinPartSourceAtlasVolume.atlasVolume_eq Γ h pr e ep sm hg)
    F (ThinPartSourceSymmetry.atlas_measurePreserving Γ h pr e ep sm hg F hF)
    (ThinPartSourceSymmetry.measurePreserving Γ h pr e ep sm hg F hF)
  exact hc.mpr (metric_graph Γ h pr e ep sm hg F hF A)

include sm hg hF in
/-- A supplied analytic-isometric H-cover gives equivariance of the entire
independent intrinsic operator graph, with no native choices in the conclusion. -/
theorem supplied_atlas_graph (cov : IsCoveringMap pr) (surj : Function.Surjective pr) :
    ∀ (x f : Lp ℝ 2 (ThinPartSourceAtlasVolume.atlasVolume (M := M))),
    ThinPartIntrinsicSpectrum.Represents (ThinPartSourceAtlasVolume.atlasVolume (M := M))
      (Lp.compMeasurePreserving F (ThinPartSourceSymmetry.supplied_atlas_measurePreserving pr sm hg F hF cov surj) x)
      (Lp.compMeasurePreserving F (ThinPartSourceSymmetry.supplied_atlas_measurePreserving pr sm hg F hF cov surj) f) ↔
    ThinPartIntrinsicSpectrum.Represents (ThinPartSourceAtlasVolume.atlasVolume (M := M)) x f := by
  let G := ThinPartAnalyticDeck.nativeGroup pr sm hg
  let hG := ThinPartAnalyticDeck.native_localDisjoint pr sm hg cov surj
  exact atlas_graph G hG pr (ThinPartAnalyticDeck.sourceHomeomorph pr sm hg cov surj)
    (ThinPartAnalyticDeck.sourceHomeomorph_projection pr sm hg cov surj) sm hg F hF
    (ThinPartAmbientL2.canonicalCover G hG)

end Bolza.ThinPartSourceEquivariance
