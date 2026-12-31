/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.Model
public import Bolza.ThinPartAmbientLengthMetric
public import Bolza.ThinPartSmoothSource

@[expose] public section
noncomputable section

namespace Bolza.ThetaFamily.OrbitSurface.SurfaceOfOrbits

open scoped UpperHalfPlane Manifold MatrixGroups
open Set Topology
open PaperSkeleton.Model
open ThinPartFermi (Plane)
open ThinPartEmbeddedCollar
open ThinPartAmbientCharts
open ThinPartIsometryAnalytic (groups_analytic)
open ThinPartUniformizingAction (nativeSL2 compact_quotient)
open ThinPartAmbientLengthMetric (emetric projection_edist)

variable (Γ : Subgroup (ℍ ≃ᵢ ℍ))

/-- A finite distance version of the actual native quotient emetric, with the
original quotient topology. -/
def orbitBaseMetric (h : LocalDisjoint Γ) : MetricSpace (Ambient Γ) := by
  letI := emetric Γ h (groups_analytic Γ)
  apply EMetricSpace.toMetricSpace
  intro q r
  obtain ⟨z, rfl⟩ := Quotient.mk_surjective q
  obtain ⟨w, rfl⟩ := Quotient.mk_surjective r
  change edist (ambientProjection Γ z) (ambientProjection Γ w) ≠ ⊤
  rw [projection_edist Γ h (groups_analytic Γ)]
  exact ((iInf_le (fun g : Γ => edist z ((g : ℍ ≃ᵢ ℍ) w)) 1).trans_lt (edist_lt_top z _)).ne

/-- Package the literal quotient with its canonical positive analytic charts
and the Riemannian metric pulled back from the native upper half-plane. -/
def surfaceOfCompactOrbits (h : LocalDisjoint Γ) [hcompact : CompactSpace (Ambient Γ)]
    (hpos : ∀ g : Γ, ∃ a : SL(2, ℝ), nativeSL2 a = (g : ℍ ≃ᵢ ℍ)) : Surface where
  carrier := Ambient Γ
  baseMetric := orbitBaseMetric Γ h
  charts := chartedSpace Γ h
  analytic := analytic_manifold Γ h (groups_analytic Γ)
  compact := hcompact
  measurable := ThinPartAmbientVolume.measurableSpace Γ
  borelSpace := ThinPartAmbientVolume.borelSpace Γ
  metric := ThinPartAmbientMetric.bundle Γ h (groups_analytic Γ)
  group := Γ
  disjoint := h
  projection := ambientProjection Γ
  quotient := Homeomorph.refl (Ambient Γ)
  projection_eq := fun _ => rfl
  localDiffeo := ThinPartSmoothSource.projection_local_diffeomorph Γ h
  pullback := ThinPartAmbientMetric.installed_projection_inner Γ h (groups_analytic Γ)
  orientation := hpos

/-- A compact set meeting every orbit supplies compactness of the quotient. -/
def surfaceOfOrbits (h : LocalDisjoint Γ) (hpos : ∀ g : Γ, ∃ a : SL(2, ℝ),
    nativeSL2 a = (g : ℍ ≃ᵢ ℍ)) (K : Set ℍ) (hK : IsCompact K)
    (hcover : ∀ z, ∃ g : Γ, ∃ u ∈ K, (g : ℍ ≃ᵢ ℍ) u = z) : Surface := by
  letI := compact_quotient Γ K hK hcover
  exact surfaceOfCompactOrbits Γ h hpos

end Bolza.ThetaFamily.OrbitSurface.SurfaceOfOrbits
