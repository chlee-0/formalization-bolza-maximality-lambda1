/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.G4TorusSidesCollarCoordinates
public import Bolza.G4TorusSidesAnnulusBank
import all Bolza.HyperellipticQuotientG9SeparatorEmbeddedBands
import Mathlib.Topology.Connected.Clopen

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.G4TorusSidesCollarSide

open Set Topology PaperSkeleton.Model
open G4TorusSidesCollarCoordinates G4TorusSidesAnnulusBank
open PaperSkeleton.BersDraft
open PaperSkeleton.BersDraft.CutTopologyCuffCylinder (Radial)
open HyperellipticQuotientG9SeparatorEmbeddedBands (exists_band_radius)

variable {X : Surface}

/-- The core trace of open signed coordinates. -/
def collarCore (F : Radial × UnitAddCircle → X.carrier) : Set X.carrier :=
  range fun θ : UnitAddCircle => F (CutTopologyCuffCylinder.center, θ)

private def halfMap (F : Radial × UnitAddCircle → X.carrier)
    {r : ℝ} (hr : 0 < r) (hr₂ : r < 2) (b : Bool)
    (p : unitInterval × UnitAddCircle) : X.carrier :=
  F (halfRadius hr hr₂ b p.1, p.2)

private theorem halfMap_continuous {F : Radial × UnitAddCircle → X.carrier}
    (hF : IsOpenEmbedding F) {r : ℝ} (hr : 0 < r) (hr₂ : r < 2) (b : Bool) :
    Continuous (halfMap F hr hr₂ b) :=
  hF.continuous.comp (((halfRadius_continuous hr hr₂ b).comp continuous_fst).prodMk continuous_snd)

private theorem halfMap_embedding {F : Radial × UnitAddCircle → X.carrier}
    (hF : IsOpenEmbedding F) {r : ℝ} (hr : 0 < r) (hr₂ : r < 2) (b : Bool) :
    IsEmbedding (halfMap F hr hr₂ b) := by
  letI positiveCirclePeriod : Fact (0 < (1 : ℝ)) := ⟨one_pos⟩
  refine ((halfMap_continuous hF hr hr₂ b).isClosedEmbedding ?_).isEmbedding
  intro p q h
  change F (halfRadius hr hr₂ b p.1, p.2) = F (halfRadius hr hr₂ b q.1, q.2) at h
  have he := hF.injective h
  have hrad := congrArg Prod.fst he
  have hθ := congrArg Prod.snd he
  exact Prod.ext (halfRadius_injective hr hr₂ b hrad) hθ

private theorem zero_trace (F : Radial × UnitAddCircle → X.carrier)
    {r : ℝ} (hr : 0 < r) (hr₂ : r < 2) (b : Bool) (θ : UnitAddCircle) :
    halfMap F hr hr₂ b (0, θ) = F (CutTopologyCuffCylinder.center, θ) := by
  change F (halfRadius hr hr₂ b 0, θ) = F (CutTopologyCuffCylinder.center, θ)
  rw [halfRadius_zero]

private theorem halfMap_off_core {F : Radial × UnitAddCircle → X.carrier}
    (hF : IsOpenEmbedding F) {r : ℝ} (hr : 0 < r) (hr₂ : r < 2) (b : Bool)
    (p : unitInterval × UnitAddCircle) (hp : 0 < p.1) :
    halfMap F hr hr₂ b p ∉ collarCore F := by
  rintro ⟨θ, he⟩
  change F (CutTopologyCuffCylinder.center, θ) =
    F (halfRadius hr hr₂ b p.1, p.2) at he
  have hpair := hF.injective he
  have hrad : CutTopologyCuffCylinder.center = halfRadius hr hr₂ b p.1 := congrArg Prod.fst hpair
  rw [← halfRadius_zero hr hr₂ b] at hrad
  exact hp.ne ((halfRadius_injective hr hr₂ b) hrad)

private theorem exists_point_outside {F : Radial × UnitAddCircle → X.carrier}
    (hF : IsOpenEmbedding F) {A : Set X.carrier} (hfront : collarCore F ⊆ frontier A)
    {r : ℝ} (hr : 0 < r) : ∃ q : Radial × UnitAddCircle, |q.1.val| ≤ r ∧ F q ∉ A := by
  let V : Set (Radial × UnitAddCircle) := {q | |q.1.val| < r}
  have hV : IsOpen V := isOpen_lt (continuous_subtypeVal.comp continuous_fst).abs continuous_const
  have hz : F (CutTopologyCuffCylinder.center, 0) ∈ F '' V := by
    refine ⟨(CutTopologyCuffCylinder.center, 0), ?_, rfl⟩
    change |(0 : ℝ)| < r
    simpa only [abs_zero] using hr
  have hno : ¬ F '' V ⊆ A := fun hs =>
    (hfront (mem_range_self (0 : UnitAddCircle))).2 (interior_maximal hs (hF.isOpenMap _ hV) hz)
  obtain ⟨_, ⟨q, hq, rfl⟩, hout⟩ := Set.not_subset.mp hno
  exact ⟨q, (show |q.1.val| < r from hq).le, hout⟩

private theorem positive_half_outside {F : Radial × UnitAddCircle → X.carrier}
    (hF : IsOpenEmbedding F) {A U : Set X.carrier} (hA : IsClosed A)
    (hfront : frontier A ∩ U ⊆ collarCore F)
    {r : ℝ} (hr : 0 < r) (hr₂ : r < 2) (b : Bool)
    (hin : ∀ q : Radial × UnitAddCircle, |q.1.val| ≤ r → F q ∈ U)
    (p : unitInterval × UnitAddCircle) (hp : 0 < p.1) (hout : halfMap F hr hr₂ b p ∉ A) :
    ∀ q : unitInterval × UnitAddCircle, 0 < q.1 → halfMap F hr hr₂ b q ∉ A := by
  let T := Ioi (0 : unitInterval) ×ˢ (univ : Set UnitAddCircle)
  let g := halfMap F hr hr₂ b
  letI circleConnected : ConnectedSpace UnitAddCircle :=
    (QuotientAddGroup.mk_surjective :
      Function.Surjective (fun t : ℝ => (t : UnitAddCircle))).connectedSpace (AddCircle.continuous_mk' 1)
  have hT : IsPreconnected T := isPreconnected_Ioi.prod isPreconnected_univ
  have hpre : IsPreconnected (g '' T) :=
    hT.image _ (halfMap_continuous hF hr hr₂ b).continuousOn
  have hcover : g '' T ⊆ interior A ∪ Aᶜ := by
    rintro _ ⟨q, hq, rfl⟩
    by_cases h : g q ∈ A
    · refine Or.inl ?_
      by_contra hq'
      have hf : g q ∈ frontier A := by
        rw [hA.frontier_eq]
        exact ⟨h, hq'⟩
      have hu : g q ∈ U := hin _ (halfRadius_abs_le hr hr₂ b q.1)
      exact halfMap_off_core hF hr hr₂ b q hq.1 (hfront ⟨hf, hu⟩)
    · exact Or.inr h
  have hd : Disjoint (interior A) Aᶜ :=
    disjoint_left.mpr fun _ hi ha => ha (interior_subset hi)
  rcases hpre.subset_or_subset isOpen_interior hA.isOpen_compl hd hcover with h | h
  · exact (hout (interior_subset (h ⟨p, ⟨hp, mem_univ _⟩, rfl⟩))).elim
  · exact fun q hq => h ⟨q, ⟨hq, mem_univ _⟩, rfl⟩

/-- The exterior side of a bicollar can be restricted to a closed half collar
inside any specified open neighborhood of the core that avoids other frontier. -/
theorem exists_exterior_half {F : Radial × UnitAddCircle → X.carrier}
    (hF : IsOpenEmbedding F) {A U : Set X.carrier} (hA : IsClosed A) (hU : IsOpen U)
    (hcoreU : collarCore F ⊆ U) (hcoreF : collarCore F ⊆ frontier A)
    (hfront : frontier A ∩ U ⊆ collarCore F) :
    ∃ (R : Set X.carrier) (D : unitInterval × UnitAddCircle ≃ₜ R),
      R ⊆ U ∧ R ∩ A = collarCore F ∧ level D 0 = collarCore F := by
  obtain ⟨r, hr, hr₂, hin⟩ := exists_band_radius hF hU hcoreU
  obtain ⟨q, hq, hout⟩ := exists_point_outside hF hcoreF hr
  obtain ⟨b, t, ht⟩ := exists_halfRadius_eq hr hr₂ q.1 hq
  have hout' : halfMap F hr hr₂ b (t, q.2) ∉ A := by
    change F (halfRadius hr hr₂ b t, q.2) ∉ A
    rwa [ht]
  have hcoreA : collarCore F ⊆ A := hcoreF.trans (frontier_subset_closure.trans hA.closure_eq.subset)
  have ht' : 0 < t := by
    apply lt_of_le_of_ne (show (0 : unitInterval) ≤ t from t.property.1)
    intro he
    apply hout'
    rw [← he, zero_trace]
    exact hcoreA (mem_range_self _)
  have hpos := positive_half_outside hF hA hfront hr hr₂ b hin (t, q.2) ht' hout'
  let D := (halfMap_embedding hF hr hr₂ b).toHomeomorph
  refine ⟨range (halfMap F hr hr₂ b), D, ?_, ?_, ?_⟩
  · rintro _ ⟨p, rfl⟩
    exact hin _ (halfRadius_abs_le hr hr₂ b p.1)
  · apply Subset.antisymm
    · rintro _ ⟨⟨⟨s, θ⟩, rfl⟩, hA'⟩
      by_cases hs : s = 0
      · subst s
        rw [zero_trace]
        exact mem_range_self _
      · exact (hpos (s, θ) (lt_of_le_of_ne (show (0 : unitInterval) ≤ s from s.property.1)
          (Ne.symm hs)) hA').elim
    · rintro _ ⟨θ, rfl⟩
      exact ⟨⟨(0, θ), zero_trace F hr hr₂ b θ⟩, hcoreA (mem_range_self _)⟩
  · change range (fun θ : UnitAddCircle => halfMap F hr hr₂ b (0, θ)) = collarCore F
    exact congrArg range (funext (zero_trace F hr hr₂ b))

end Bolza.G4TorusSidesCollarSide
