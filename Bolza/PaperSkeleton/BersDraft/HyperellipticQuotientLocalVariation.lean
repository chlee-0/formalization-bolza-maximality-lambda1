/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThinPartAmbientLengthMetric
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Tactic.Choose
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientLocalVariation

open Metric Set
open scoped ENNReal

private theorem affine_variation (L : ℝ) (hL : 0 < L) :
    eVariationOn (fun t : unitInterval => L * (t : ℝ)) univ = ENNReal.ofReal L := by
  let φ (t : unitInterval) : ℝ := L * (t : ℝ)
  have hm : MonotoneOn φ univ :=
    fun _ _ _ _ hst => mul_le_mul_of_nonneg_left hst hL.le
  have hφ : φ '' univ = Icc 0 L := by
    ext x
    constructor
    · rintro ⟨t, _, rfl⟩
      exact ⟨mul_nonneg hL.le t.property.1, by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left t.property.2 hL.le⟩
    · intro hx
      let t : unitInterval :=
        ⟨x / L, div_nonneg hx.1 hL.le, (div_le_iff₀ hL).2 (by simpa only [one_mul] using hx.2)⟩
      refine ⟨t, mem_univ t, ?_⟩
      change L * (x / L) = x
      field_simp [hL.ne'] <;> ring
  have hv := eVariationOn.comp_eq_of_monotoneOn (id : ℝ → ℝ) φ hm
  rw [Function.id_comp, hφ, eVariationOn_id_Icc, sub_zero] at hv
  exact hv

/-- A local distance formula of positive constant speed on the full
parameter interval determines total metric variation. -/
theorem variation_eq_of_local_speed {Y : Type*} [MetricSpace Y]
    (f : unitInterval → Y) (L : ℝ) (hL : 0 < L)
    (hloc : ∀ t : unitInterval, ∃ r > 0, ∀ s ∈ ball t r, ∀ u ∈ ball t r,
      dist (f s) (f u) = L * dist s u) :
    eVariationOn f univ = ENNReal.ofReal L := by
  choose r hr hd using hloc
  have hcov : (univ : Set unitInterval) ⊆ ⋃ t, ball t (r t) :=
    fun t _ => mem_iUnion.mpr ⟨t, mem_ball_self (hr t)⟩
  obtain ⟨δ, hδ, hnum⟩ := lebesgue_number_lemma_of_metric isCompact_univ
    (fun t => (isOpen_ball : IsOpen (ball t (r t)))) hcov
  let φ (t : unitInterval) : ℝ := L * (t : ℝ)
  have he : ∀ s u : unitInterval, dist s u < δ → edist (f s) (f u) = edist (φ s) (φ u) := by
    intro s u hsu
    obtain ⟨t, ht⟩ := hnum u (mem_univ u)
    have hpair := hd t s (ht (mem_ball.mpr hsu)) u (ht (mem_ball_self hδ))
    rw [edist_dist, edist_dist, hpair]
    change ENNReal.ofReal (L * dist (s : ℝ) (u : ℝ)) =
      ENNReal.ofReal (dist (L * (s : ℝ)) (L * (u : ℝ)))
    rw [Real.dist_eq, Real.dist_eq, ← mul_sub, abs_mul, abs_of_pos hL]
  exact (ThinPartAmbientLengthMetric.variation_eq_of_uniform_short f φ δ hδ he).trans
    (affine_variation L hL)

end Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientLocalVariation
