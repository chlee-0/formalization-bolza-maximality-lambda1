/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.MetricPants.LorentzCuffLine
public import Bolza.HyperbolicPolygons.Hexagon

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.MetricPants.LiftedPieceConvex

open Set Topology Model Theta HyperbolicPolygons.Lines HyperbolicPolygons.Hexagon
open MetricPants.ActualCollars MetricPants.BoundaryOrbits MetricPants.LiftedSides
open MetricPants.LorentzCuffLine Straightening.Carriers ThinPartNativeHalfspaces
open scoped UpperHalfPlane

variable {X : GenusTwo} {l : Lengths} {D : PantsDecomposition X l}
variable {A : Collars D} {b : Bool} {z : ℍ}

private abbrev score (L : GeodesicLine) (w : ℍ) := affineScore L (coordinates w)

private theorem score_zero_iff (L : GeodesicLine) (w : ℍ) :
    score L w = 0 ↔ w ∈ L.carrier := (carrier_iff_equation L w).symm

private theorem aligned_continuous (L : GeodesicLine) (z : ℍ) :
    Continuous (fun w => score L z * score L w) := by
  have h : Continuous (affineScore L) :=
    ((continuous_const.mul continuous_fst).add (continuous_const.mul continuous_snd)).sub
      continuous_const
  exact continuous_const.mul (h.comp coordinates_continuous)

private theorem aligned_interp (L : GeodesicLine) (z p q : ℍ) (t : unitInterval) :
    score L z * score L (pathPoint p q t) =
      (1 - (t : ℝ)) * (score L z * score L p) + (t : ℝ) * (score L z * score L q) := by
  change score L z * affineScore L (coordinates (pathPoint p q t)) = _
  rw [coordinates_pathPoint, score_affine_two]
  ring

private theorem score_nz_of_mem (U : BoundaryLift A b z) (L : GeodesicLine)
    (hL : L.carrier = U.axis) {w : ℍ} (hw : w ∈ piece X.val (D.side b) z) :
    score L w ≠ 0 := by
  intro he
  have hu : w ∈ U.axis := hL ▸ (score_zero_iff L w).mp he
  exact (U.incident hu).2 ((piece_open (D.openSide b)).interior_eq.symm ▸ hw)

private theorem aligned_of_mem (hz : X.val.projection z ∈ D.side b)
    (U : BoundaryLift A b z) (L : GeodesicLine) (hL : L.carrier = U.axis)
    {w : ℍ} (hw : w ∈ piece X.val (D.side b) z) : 0 < score L z * score L w := by
  let f : ℍ → ℝ := fun p => score L z * score L p
  have hf : Continuous f := aligned_continuous L z
  have hzC : z ∈ piece X.val (D.side b) z := mem_connectedComponentIn hz
  have hzpos : 0 < f z := mul_self_pos.mpr (score_nz_of_mem U L hL hzC)
  have hne (p : ℍ) (hp : p ∈ piece X.val (D.side b) z) : f p ≠ 0 :=
    mul_ne_zero (score_nz_of_mem U L hL hzC) (score_nz_of_mem U L hL hp)
  rcases isPreconnected_connectedComponentIn.mapsTo_Ioi_or_Iio hf.continuousOn hne with hp | hn
  · exact hp hw
  · exact False.elim ((not_lt_of_ge hzpos.le) (hn hzC))

private theorem aligned_of_closure (hz : X.val.projection z ∈ D.side b)
    (U : BoundaryLift A b z) (L : GeodesicLine) (hL : L.carrier = U.axis) {w : ℍ}
    (hw : w ∈ closure (piece X.val (D.side b) z)) : 0 ≤ score L z * score L w := by
  have h : IsClosed {u : ℍ | 0 ≤ score L z * score L u} :=
    isClosed_le continuous_const (aligned_continuous L z)
  exact closure_minimal (fun _ hp => (aligned_of_mem hz U L hL hp).le) h hw

private theorem piece_of_aligned (A : Collars D) (b : Bool) (z : ℍ)
    (hz : X.val.projection z ∈ D.side b) (w : ℍ)
    (hw : ∀ (U : BoundaryLift A b z) (L : GeodesicLine), L.carrier = U.axis →
      0 < score L z * score L w) : w ∈ piece X.val (D.side b) z := by
  let C := piece X.val (D.side b) z
  let p : unitInterval → ℍ := pathPoint z w
  have hzC : z ∈ C := mem_connectedComponentIn hz
  have hCopen : IsOpen C := piece_open (D.openSide b)
  have hcover : (frontier C)ᶜ = C ∪ (closure C)ᶜ := by
    rw [compl_frontier_eq_union_interior, interior_compl, hCopen.interior_eq]
  have hp : range p ⊆ C ∪ (closure C)ᶜ := by
    rw [← hcover]
    rintro _ ⟨t, rfl⟩ ht
    change p t ∈ frontier (piece X.val (D.side b) z) at ht
    rw [frontier_covered A b z] at ht
    obtain ⟨U, hU⟩ := mem_iUnion.mp ht
    obtain ⟨L, hL⟩ := incident_axis_lorentz_line U
    have htzero : score L (p t) = 0 := (score_zero_iff L _).mpr (hL.symm ▸ hU)
    have he := aligned_interp L z z w t
    change score L z * score L (p t) = _ at he
    rw [htzero, mul_zero] at he
    have h₀ := aligned_of_mem hz U L hL hzC
    have h₁ := hw U L hL
    have ht0 := t.property.1
    have ht1 := t.property.2
    by_cases h : (t : ℝ) = 0
    · simp only [h, sub_zero, one_mul, zero_mul, add_zero] at he
      exact h₀.ne' he.symm
    · have htpos := lt_of_le_of_ne ht0 (Ne.symm h)
      exact (add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht1) h₀.le)
        (mul_pos htpos h₁)).ne' he.symm
  have hc : IsPreconnected (range p) := isPreconnected_range (pathPoint_continuous z w)
  have hd : Disjoint C (closure C)ᶜ := disjoint_left.mpr fun _ hx hy => hy (subset_closure hx)
  have hstart : p 0 = z := pathPoint_start z w
  have hend : p 1 = w := pathPoint_end z w
  exact hc.subset_left_of_subset_union hCopen isClosed_closure.isOpen_compl
    hd hp ⟨z, ⟨0, hstart⟩, hzC⟩ ⟨1, hend⟩

/-- The interior of the lifted pant contains the affine segment between any
two of its points in native geodesic coordinates. -/
theorem pathPoint_mem_piece (A : Collars D) (b : Bool) (z : ℍ)
    (hz : X.val.projection z ∈ D.side b) {p q : ℍ}
    (hp : p ∈ piece X.val (D.side b) z) (hq : q ∈ piece X.val (D.side b) z)
    (t : unitInterval) : pathPoint p q t ∈ piece X.val (D.side b) z := by
  apply piece_of_aligned A b z hz
  intro U L hL
  rw [aligned_interp]
  have h₀ := aligned_of_mem hz U L hL hp
  have h₁ := aligned_of_mem hz U L hL hq
  by_cases ht : (t : ℝ) = 0
  · simpa only [ht, sub_zero, one_mul, zero_mul, add_zero] using h₀
  · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr t.property.2) h₀.le)
      (mul_pos (lt_of_le_of_ne t.property.1 (Ne.symm ht)) h₁)

private theorem axes_eq_of_point (U V : BoundaryLift A b z) {x : ℍ}
    (hx : x ∈ U.axis) (hy : x ∈ V.axis) : U.axis = V.axis := by
  obtain ⟨k, hk⟩ := U.lifted
  obtain ⟨j, hj⟩ := V.lifted
  have h₀ := (carrier_conj k (A.deck.element U.label)).trans hk
  have h₁ := (carrier_conj j (A.deck.element V.label)).trans hj
  by_contra hn
  have hne : carrier (k * A.deck.element U.label * k⁻¹) ≠
      carrier (j * A.deck.element V.label * j⁻¹) := fun h => hn (h₀.symm.trans (h.trans h₁))
  have hs := A.separated U.label V.label k j hne
    x (h₀.symm ▸ hx) x (h₁.symm ▸ hy)
  rw [dist_self] at hs
  exact (not_le_of_gt (mul_pos (by norm_num : (0 : ℝ) < 2) A.positive)) hs

/-- Between two distinct frontier axes, the open segment lies strictly inside
the chosen lifted pant. Its endpoints can be any points of those axes. -/
theorem open_segment_of_distinct_axes (U V : BoundaryLift A b z)
    (hz : X.val.projection z ∈ D.side b) (hUV : U.axis ≠ V.axis) {p q : ℍ}
    (hp : p ∈ U.axis) (hq : q ∈ V.axis) (t : unitInterval) (h₀ : 0 < (t : ℝ))
    (h₁ : (t : ℝ) < 1) : pathPoint p q t ∈ piece X.val (D.side b) z := by
  apply piece_of_aligned A b z hz
  intro W L hL
  rw [aligned_interp]
  have hpC := (U.incident hp).1
  have hqC := (V.incident hq).1
  have hs := aligned_of_closure hz W L hL hpC
  have ht := aligned_of_closure hz W L hL hqC
  have hzC : z ∈ piece X.val (D.side b) z := mem_connectedComponentIn hz
  have hzn := score_nz_of_mem W L hL hzC
  by_cases hpW : p ∈ W.axis
  · have hqW : q ∉ W.axis := by
      intro hqW
      exact hUV ((axes_eq_of_point U W hp hpW).trans (axes_eq_of_point W V hqW hq))
    have hn : score L q ≠ 0 := fun he => hqW (hL ▸ (score_zero_iff L q).mp he)
    exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr h₁.le) hs)
      (mul_pos h₀ (lt_of_le_of_ne ht (Ne.symm (mul_ne_zero hzn hn))))
  · have hn : score L p ≠ 0 := fun he => hpW (hL ▸ (score_zero_iff L p).mp he)
    exact add_pos_of_pos_of_nonneg
      (mul_pos (sub_pos.mpr h₁) (lt_of_le_of_ne hs (Ne.symm (mul_ne_zero hzn hn))))
      (mul_nonneg h₀.le ht)

end Bolza.PaperSkeleton.MetricPants.LiftedPieceConvex
