/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.MetricPants.SignedSeamBandFeet
public import Bolza.PaperSkeleton.MetricPants.RadialInitialInterval
public import Bolza.PaperSkeleton.MetricPants.CollarBandAvoidance

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.MetricPants.IncidentSeamBand

open Set Topology Model Theta
open MetricPants.ActualCollars MetricPants.EndComparison
open MetricPants.CutArcLift MetricPants.CutCollarLift MetricPants.CutClosedCollar
open MetricPants.TrimmedCollarBands MetricPants.CollarBandAvoidance
open MetricPants.ClosedCollarWidth MetricPants.RadialInitialInterval MetricPants.SignedSeamBandFeet
open MetricPants.SeamLiftData MetricPants.ProjectedSeamDisjoint MetricPants.ProjectedRadialTail
open scoped UpperHalfPlane

variable {X : GenusTwo} {l : Lengths} {D : PantsDecomposition X l}
variable {A : Collars D} {b : Bool} {z : ℍ}
variable {hz : X.val.projection z ∈ D.side b} {q : Adjacent A b}

private theorem compact_remainder_misses_start_cuff (S : SeamLift A b z)
    (hEnd : cuffLabel hz S.endAxis ≠ q) (a : unitInterval) (ha : 0 < (a : ℝ)) :
    Disjoint (signedBoundary hz q) (projectedSegment S '' {t : unitInterval | a.val ≤ t.val}) := by
  apply disjoint_left.mpr
  rintro _ hp ⟨t, ht, rfl⟩
  rcases (projectedSegment_mem_signed_iff (hz := hz) (q := q) S t).mp hp with ⟨rfl, _⟩ | ⟨_, h⟩
  · exact ha.not_ge ht
  · exact hEnd h.symm

/-- On a sufficiently narrow band at a start cuff, the projected
perpendicular meets the band in the single radial ray of its foot. -/
theorem exists_start_band_trace (T : InwardLift hz q) (R : Width) (hR : R.val < A.width)
    (S : SeamLift A b z) (hS : IsEmbedding (projectedSegment S))
    (hStart : cuffLabel hz S.startAxis = q) (hEnd : cuffLabel hz S.endAxis ≠ q) :
    ∃ (δ : Width) (_ : δ.val < R.val) (θ : UnitAddCircle),
      collarFoot T R hR θ = projectedSegment S 0 ∧
      ∀ u : Icc (0 : ℝ) R.val × UnitAddCircle, u.1.val ≤ δ.val →
        (closedCollar T hR u ∈ range (projectedSegment S) ↔ u.2 = θ) := by
  have hdiff : cuffLabel hz S.startAxis ≠ cuffLabel hz S.endAxis :=
    fun h => hEnd (h.symm.trans hStart)
  let ρ₀ : Icc (0 : ℝ) R.val := ⟨0, le_rfl, R.property.le⟩
  obtain ⟨s, hs, hradial⟩ :=
    exists_projected_start_radial_tail T S hStart (axes_ne_of_labels_ne hz hdiff) hR ρ₀ rfl
  let θ : UnitAddCircle := (s : UnitAddCircle)
  let g : C(Icc (0 : ℝ) R.val, Cut A b z) :=
    ⟨fun ρ => closedCollar T hR (ρ, θ),
      (closedCollar_embedding T hR).continuous.comp (continuous_id.prodMk continuous_const)⟩
  have hgi : Function.Injective g := by
    intro r r' h
    change closedCollar T hR (r, θ) = closedCollar T hR (r', θ) at h
    have he : (r, θ) = (r', θ) := (closedCollar_embedding T hR).injective h
    exact congrArg (fun p : Icc (0 : ℝ) R.val × UnitAddCircle => p.1) he
  have hsub : range g ⊆ range (projectedSegment S) := by
    rintro _ ⟨r, rfl⟩
    exact hradial r
  obtain ⟨a, ha, hinitial⟩ :=
    exists_initial_arc_in_radial_range R.property (projectedSegment S) hS g hgi hs hsub
  let K := projectedSegment S '' {t : unitInterval | a.val ≤ t.val}
  have hclosed : IsClosed {t : unitInterval | a.val ≤ t.val} :=
    isClosed_le continuous_const continuous_subtypeVal
  have hK : IsCompact K := hclosed.isCompact.image hS.continuous
  obtain ⟨δ, hδ, havoid⟩ := exists_closedBand_disjoint_compact T R hR K hK
    (compact_remainder_misses_start_cuff S hEnd a ha)
  refine ⟨δ, hδ, θ, hs, fun u hu => ?_⟩
  constructor
  · rintro ⟨x, hx⟩
    have hband : closedCollar T hR u ∈ closedBand T hR δ.val := ⟨u, hu, rfl⟩
    have hlt : x.val < a.val := lt_of_not_ge fun h =>
      disjoint_left.mp havoid hband ⟨x, h, hx⟩
    obtain ⟨r, hr⟩ := hinitial x hlt
    change closedCollar T hR (r, θ) = projectedSegment S x at hr
    have he : (r, θ) = u := (closedCollar_embedding T hR).injective (hr.trans hx)
    exact congrArg (fun p : Icc (0 : ℝ) R.val × UnitAddCircle => p.2) he.symm
  · intro he
    have hcoord : (u.1, θ) = u := Prod.ext rfl he.symm
    exact hcoord ▸ hradial u.1

end Bolza.PaperSkeleton.MetricPants.IncidentSeamBand
