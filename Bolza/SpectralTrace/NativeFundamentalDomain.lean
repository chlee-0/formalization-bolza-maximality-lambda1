/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.ThinPartBisectorMeasure
import Bolza.SpectralTrace.NativeDeckVolume
import Bolza.WPNativeBolzaEvaluation
import Bolza.CurveTopology

/-!
# The native Dirichlet cell is a fundamental domain of the actual deck group

The cell is the closed
nearest-orbit region `ThinPartNativeDirichlet.cell Γ x`. Its translates cover
(`translates_cover`), distinct translates meet in a null set
(`ThinPartBisectorMeasure.cellOverlap_null`), and the action preserves the native
hyperbolic volume (`NativeDeckVolume.measurePreserving`). These are the inputs of
Mathlib `IsFundamentalDomain.mk''`. Countability of the group follows from the
finite bounded orbit sets (`ThinPartNativeMinimum.orbit_finite`).

For a supplied `WPNativeBolzaEvaluation.Geometry`, the quotient homeomorphism and
the compact glued curve give compactness of the ambient quotient, hence a bounded
cell (`ThinPartNativeDirichlet.cell_bound`). No new premise is introduced.
-/

noncomputable section
set_option autoImplicit false

namespace Bolza.SpectralTrace.NativeFundamentalDomain

open MeasureTheory Set Metric
open scoped UpperHalfPlane Pointwise
open ThinPartAmbientCharts (action LocalDisjoint AnalyticAction)
open ThinPartNativeDirichlet (cell cell_closed translates_cover)

/-- A locally disjoint native deck group is countable: it is the union over `n` of
the finite sets of motions that move `I` at most `n`. -/
theorem countable (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ) : Countable Γ := by
  have hU : (Set.univ : Set Γ) = ⋃ n : ℕ,
      {g : Γ | dist UpperHalfPlane.I ((g : ℍ ≃ᵢ ℍ) UpperHalfPlane.I) ≤ n} := by
    ext g
    simp only [mem_univ, mem_iUnion, mem_setOf_eq, true_iff]
    exact exists_nat_ge _
  have hc : (Set.univ : Set Γ).Countable := by
    rw [hU]
    exact countable_iUnion fun n =>
      (ThinPartNativeMinimum.orbit_finite Γ h UpperHalfPlane.I n).countable
  exact countable_univ_iff.mp hc

/-- Distinct translates of the cell meet exactly in the literal overlap set. -/
theorem smul_inter_eq (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (x : ℍ) (g : Γ) :
    letI := action Γ
    (g • cell Γ x) ∩ cell Γ x = ThinPartBisectorMeasure.cellOverlap Γ x g := by
  letI := action Γ
  rw [Set.inter_comm, ← Set.image_smul]
  rfl

/-- The closed native Dirichlet cell is a fundamental domain of the actual deck
group for the native hyperbolic volume. -/
theorem isFundamentalDomain (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ)
    (ha : AnalyticAction Γ) (x : ℍ) :
    letI := action Γ
    IsFundamentalDomain Γ (cell Γ x) (volume : Measure ℍ) := by
  letI := action Γ
  haveI := countable Γ h
  refine IsFundamentalDomain.mk'' (cell_closed Γ x).measurableSet.nullMeasurableSet
    (Filter.Eventually.of_forall fun z => ?_) (fun g hg => ?_)
    (fun g => (NativeDeckVolume.measurePreserving Γ h ha g).quasiMeasurePreserving)
  · obtain ⟨g, q, hq, hgq⟩ := translates_cover Γ h x z
    have hz : g • q = z := hgq
    refine ⟨g⁻¹, ?_⟩
    rw [← hz, inv_smul_smul]
    exact hq
  · change (volume : Measure ℍ) ((g • cell Γ x) ∩ cell Γ x) = 0
    rw [smul_inter_eq]
    exact ThinPartBisectorMeasure.cellOverlap_null Γ h x g hg

/-- For a supplied native Bolza geometry, the cell centred at any `x` is a
measurable, bounded fundamental domain of `G.group` for the native volume. -/
theorem bolza (G : WPNativeBolzaEvaluation.Geometry) (x : ℍ) :
    MeasurableSet (cell G.group x) ∧
      (letI := action G.group;
        IsFundamentalDomain G.group (cell G.group x) (volume : Measure ℍ)) ∧
      ∃ R > 0, ∀ w ∈ cell G.group x, dist x w ≤ R := by
  haveI := CurveTopology.compact_space
  haveI : CompactSpace (ThinPartEmbeddedCollar.Ambient G.group) :=
    G.quotient.symm.compactSpace
  obtain ⟨R, hR, hsub⟩ := ThinPartNativeDirichlet.cell_bound G.group x
  refine ⟨(cell_closed G.group x).measurableSet,
    isFundamentalDomain G.group G.disjoint G.analytic x, R, hR, fun w hw => ?_⟩
  have hw' : dist w x ≤ R := hsub hw
  rw [dist_comm]
  exact hw'

/-- The supplied Bolza deck group is countable. -/
theorem bolza_countable (G : WPNativeBolzaEvaluation.Geometry) : Countable G.group :=
  countable G.group G.disjoint

end Bolza.SpectralTrace.NativeFundamentalDomain

#print axioms Bolza.SpectralTrace.NativeFundamentalDomain.countable
#print axioms Bolza.SpectralTrace.NativeFundamentalDomain.smul_inter_eq
#print axioms Bolza.SpectralTrace.NativeFundamentalDomain.isFundamentalDomain
#print axioms Bolza.SpectralTrace.NativeFundamentalDomain.bolza
#print axioms Bolza.SpectralTrace.NativeFundamentalDomain.bolza_countable
