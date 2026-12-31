/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.ThetaFamily.Dumbbell.DistortionDouble
import Bolza.ThetaFamily.Double
import Bolza.ThetaFamily.DoubleCuffCoverage
import Bolza.PaperSkeleton.SurfaceTheta.DoubleTrial.NextStep.TransferCuffRescale
import Mathlib.Topology.Homeomorph.Quotient

/-! The length map on each hexagon doubles over the seams and sews at fixed
twist ratios on the theta double. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.IntegratedChart.LengthMapSewing

open scoped unitInterval
open HyperbolicPolygons.Hexagon HyperbolicPolygons.Coordinates
open HyperbolicPolygons.Perpendicular (perpendicular_intersection_unique)
open HyperbolicPants.Gluing HyperbolicPants.CuffPath
open ThetaFamily.CuffCircle ThetaFamily.Double
open ThetaFamily.DoubleCuffCoverage (half_surj_side)
open ThetaFamily.Dumbbell.DistortionDouble
open SurfaceTheta.DoubleTrial.NextStep.TransferCuffRescale (rescale rescale_coe rescale_fold)

variable {H J : RightAngledHexagon}

/-- The labelled sides fix the starting foot, so the distance ratio
on the cuff preserves its normalized arclength. -/
theorem half_apply (E : Piece H ≃ₜ Piece J)
    (hSide : ∀ m z, (E z).val ∈ J.side m ↔ z.val ∈ H.side m)
    (hDist : ∀ i z w, z.val ∈ H.side (cuffIndex i) → w.val ∈ H.side (cuffIndex i) →
      dist (E z) (E w) = J.length (cuffIndex i) / H.length (cuffIndex i) * dist z w)
    (i : Fin 3) (s : unitInterval) : E (half H i s) = half J i s := by
  have hs : (start H i).val ∈ H.side (cuffIndex i) := vertex_mem_side_start H (cuffIndex i)
  have hStart : E (start H i) = start J i := by
    have hIndex : seamIndex (i - 1) + 1 = cuffIndex i := by
      fin_cases i <;> decide +kernel
    have hPerp : (J.line (seamIndex (i - 1))).Perpendicular (J.line (cuffIndex i)) := by
      rw [← hIndex]
      exact J.right_angle _
    apply Subtype.ext
    exact perpendicular_intersection_unique _ _ hPerp
      (J.side_subset_line _ (start_mem_preceding J i))
      (J.start_mem (cuffIndex i))
      (J.side_subset_line _ ((hSide _ _).mpr (start_mem_preceding H i)))
      (J.side_subset_line _ ((hSide _ _).mpr hs))
  obtain ⟨u, hu⟩ := half_surj_side J i (E (half H i s))
    ((hSide _ _).mpr (half_mem_side H i s))
  have distStart (K : RightAngledHexagon) (v : unitInterval) :
      dist (half K i v) (start K i) = K.length (cuffIndex i) * (v : ℝ) := by
    calc
      _ = dist (half K i v) (half K i 0) :=
        congrArg (dist (half K i v)) (half K i).source.symm
      _ = _ := by
        rw [half_dist]
        change K.length (cuffIndex i) * |(v : ℝ) - 0| = _
        rw [sub_zero, abs_of_nonneg v.property.1]
  have h := hDist i (half H i s) (start H i) (half_mem_side H i s) hs
  rw [hStart, ← hu] at h
  simp only [distStart] at h
  rw [← mul_assoc, div_mul_cancel₀ _ (H.length_pos (cuffIndex i)).ne'] at h
  have eq : u = s := Subtype.ext (mul_left_cancel₀ (J.length_pos (cuffIndex i)).ne' h)
  exact hu.symm.trans (congrArg (half J i) eq)

/-- Doubling the same piece map on each copy gives a homeomorphism of the
sewn theta quotients when the twist is rescaled with cuff arclength. -/
theorem exists_sewn_homeomorph (E : Piece H ≃ₜ Piece J)
    (hSeam : ∀ p, E p ∈ seamSet J ↔ p ∈ seamSet H)
    (hHalf : ∀ i s, E (half H i s) = half J i s) (t : Fin 3 → ℝ) :
    let t' := fun i => (period J i / period H i) * t i
    ∃ F : Double H t ≃ₜ Double J t',
      ∀ b p, F (incl H t b p) = incl J t' b (doubleHomeomorph E hSeam p) := by
  let t' := fun i => (period J i / period H i) * t i
  let P := doubleHomeomorph E hSeam
  let R (i : Fin 3) := rescale (period_pos H i) (period_pos J i)
  have hCuff (i : Fin 3) (s : AddCircle (period H i)) :
      P (cuffParam H i s) = cuffParam J i (R i s) := by
    obtain ⟨r, rfl⟩ := QuotientAddGroup.mk_surjective s
    have hr : r * ((period H i)⁻¹ * period J i) = period J i / period H i * r := by
      rw [div_eq_mul_inv]
      ring
    change _ = cuffParam J i
      (rescale (period_pos H i) (period_pos J i) (r : AddCircle (period H i)))
    rw [rescale_coe, ← hr]
    exact doubleHomeomorph_cuffParam E hSeam hHalf i r
  have hPaired (i : Fin 3) (s : AddCircle (period H i)) :
      P (paired H t i s) = paired J t' i (R i s) := by
    unfold paired
    rw [hCuff, rescale_fold]
  have hCross (p q : Pants H) : Cross H t p q ↔ Cross J t' (P p) (P q) := by
    constructor
    · rintro ⟨i, s, rfl, rfl⟩
      exact ⟨i, R i s, hCuff i s, hPaired i s⟩
    · rintro ⟨i, u, hp, hq⟩
      obtain ⟨s, rfl⟩ := (R i).surjective u
      exact ⟨i, s, P.injective (hp.trans (hCuff i s).symm),
        P.injective (hq.trans (hPaired i s).symm)⟩
  let Q := (Homeomorph.refl Bool).prodCongr P
  have incl_rel (K : RightAngledHexagon) (v : Fin 3 → ℝ)
      (x y : Bool × Pants K) :
      (doubleSetoid K v).r x y ↔ incl K v x.1 x.2 = incl K v y.1 y.2 :=
    ⟨Quotient.sound, Quotient.exact⟩
  have hRel (x y : Bool × Pants H) :
      (doubleSetoid H t).r x y ↔ (doubleSetoid J t').r (Q x) (Q y) := by
    obtain ⟨b, p⟩ := x
    obtain ⟨c, q⟩ := y
    rw [incl_rel, incl_rel]
    change incl H t b p = incl H t c q ↔ incl J t' b (P p) = incl J t' c (P q)
    rw [incl_eq_iff, incl_eq_iff, hCross, P.injective.eq_iff]
  exact ⟨Homeomorph.Quotient.congr Q hRel, fun _ _ => rfl⟩

end Bolza.PaperSkeleton.IntegratedChart.LengthMapSewing

#print axioms Bolza.PaperSkeleton.IntegratedChart.LengthMapSewing.half_apply
#print axioms Bolza.PaperSkeleton.IntegratedChart.LengthMapSewing.exists_sewn_homeomorph
