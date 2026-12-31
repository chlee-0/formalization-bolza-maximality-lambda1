/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThinPartAmbientVolume

@[expose] public section

noncomputable section

namespace Bolza.SpectralTrace.EigenRegularityMass

open MeasureTheory Set
open scoped UpperHalfPlane
open ThinPartAmbientCharts (LocalDisjoint AnalyticAction branch)
open ThinPartEmbeddedCollar (Ambient ambientProjection)

/-- Transfer scalar square integrability through a quotient identification on one injective branch. -/
theorem memLp_on_branch {Γ : Subgroup (ℍ ≃ᵢ ℍ)} (h : LocalDisjoint Γ) (ha : AnalyticAction Γ)
    {M : Type*} [MeasurableSpace M] {ν : Measure M} (q : Ambient Γ ≃ᵐ M)
    (hq : MeasurePreserving q (ThinPartAmbientVolume.metricVolume Γ h) ν)
    (p : ℍ → M) (hp : ∀ w, q (ambientProjection Γ w) = p w)
    {v : M → ℝ} (hv : MemLp v 2 ν) (z : ℍ) :
    MemLp (fun w => v (p w)) 2 (volume.restrict (branch Γ h z).target) := by
  have hlocal := (hq.restrict_image_emb q.measurableEmbedding (branch Γ h z).source).comp
    (ThinPartAmbientVolume.projection_branch_measurePreserving Γ h ha z)
  have hvalue : v ∘ (q : Ambient Γ → M) ∘ ambientProjection Γ = fun w => v (p w) :=
    funext fun w => congrArg v (hp w)
  rw [← hvalue]
  exact (hv.restrict (q '' (branch Γ h z).source)).comp_measurePreserving hlocal

end Bolza.SpectralTrace.EigenRegularityMass
