/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThetaFamily.DoubleTwist

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.ThetaFamily.DoubleCollar
open Set
open scoped Classical
open HyperbolicPolygons.Hexagon HyperbolicPants.Gluing
open ThetaFamily.CuffCircle ThetaFamily.Double ThetaFamily.DoublePeriod ThetaFamily.DoubleTwist

/-- A closed collar of the marked cuff, with zero at the cuff and one at
the end where the collar meets the rest of the pants. -/
structure CuffCollar (H : RightAngledHexagon) (i : Fin 3) where
  band : Set (Pants H)
  closed_band : IsClosed band
  chart : (AddCircle (period H i) × unitInterval) ≃ₜ band
  at_cuff : ∀ x, (chart (x, 0)).val = cuffParam H i x
  at_frontier : ∀ (p : band), p.val ∈ frontier band → (chart.symm p).2 = 1
  other_outside : ∀ (j : Fin 3), j ≠ i → ∀ x, cuffParam H j x ∉ band

private def cylinderRotate (L s : ℝ) (x : AddCircle L × unitInterval) :
    AddCircle L × unitInterval :=
  ((((1 - (x.2 : ℝ)) * s : ℝ) : AddCircle L) + x.1, x.2)

private theorem cylinderRotate_jointContinuous (L : ℝ) :
    Continuous (fun x : ℝ × (AddCircle L × unitInterval) => cylinderRotate L x.1 x.2) := by
  have hρ : Continuous (fun x : ℝ × (AddCircle L × unitInterval) => (x.2.2 : ℝ)) :=
    continuous_subtypeVal.comp continuous_snd.snd
  have hc : Continuous (fun x : ℝ × (AddCircle L × unitInterval) =>
      (((1 - (x.2.2 : ℝ)) * x.1 : ℝ) : AddCircle L)) :=
    (AddCircle.continuous_mk' L).comp ((continuous_const.sub hρ).mul continuous_fst)
  exact (hc.add continuous_snd.fst).prodMk continuous_snd.snd

private theorem cylinderRotate_inverse (L s : ℝ) (x : AddCircle L × unitInterval) :
    cylinderRotate L (-s) (cylinderRotate L s x) = x := by
  apply Prod.ext
  · change ((((1 - (x.2 : ℝ)) * -s : ℝ) : AddCircle L) +
      ((((1 - (x.2 : ℝ)) * s : ℝ) : AddCircle L) + x.1)) = x.1
    rw [mul_neg, AddCircle.coe_neg, ← add_assoc, neg_add_cancel, zero_add]
  · rfl

private def rotateBand {H : RightAngledHexagon} {i : Fin 3} (c : CuffCollar H i)
    (s : ℝ) (p : c.band) : c.band :=
  c.chart (cylinderRotate (period H i) s (c.chart.symm p))

private def rotate {H : RightAngledHexagon} {i : Fin 3} (c : CuffCollar H i)
    (s : ℝ) (p : Pants H) : Pants H :=
  if hp : p ∈ c.band then (rotateBand c s ⟨p, hp⟩).val else p

private theorem rotate_band {H : RightAngledHexagon} {i : Fin 3} (c : CuffCollar H i)
    (s : ℝ) (p : c.band) : rotate c s p.val = (rotateBand c s p).val := by
  simp [rotate, p.property]

private theorem rotate_eq_of_mem_closure_compl {H : RightAngledHexagon} {i : Fin 3}
    (c : CuffCollar H i) (s : ℝ) (p : Pants H) (hp : p ∈ closure c.bandᶜ) :
    rotate c s p = p := by
  by_cases hb : p ∈ c.band
  · have hfront : p ∈ frontier c.band := by
      rw [frontier_eq_closure_inter_closure]
      exact ⟨subset_closure hb, hp⟩
    have hf := c.at_frontier ⟨p, hb⟩ hfront
    have he : cylinderRotate (period H i) s (c.chart.symm ⟨p, hb⟩) =
        c.chart.symm ⟨p, hb⟩ := by
      apply Prod.ext
      · change ((((1 - ((c.chart.symm ⟨p, hb⟩).2 : ℝ)) * s : ℝ) :
          AddCircle (period H i)) + (c.chart.symm ⟨p, hb⟩).1) = _
        rw [hf]
        simp
      · rfl
    rw [rotate_band c s ⟨p, hb⟩]
    simp [rotateBand, he]
  · simp [rotate, hb]

private theorem rotate_jointContinuous {H : RightAngledHexagon} {i : Fin 3} (c : CuffCollar H i) :
    Continuous (fun x : ℝ × Pants H => rotate c x.1 x.2) := by
  let K : Set (ℝ × Pants H) := Prod.snd ⁻¹' c.band
  let U : Set (ℝ × Pants H) := Prod.snd ⁻¹' closure c.bandᶜ
  have hK : IsClosed K := c.closed_band.preimage continuous_snd
  have hU : IsClosed U := isClosed_closure.preimage continuous_snd
  have hc : ContinuousOn (fun x : ℝ × Pants H => rotate c x.1 x.2) K := by
    rw [continuousOn_iff_continuous_restrict]
    have hv : Continuous (fun x : K => x.val) := continuous_subtypeVal
    have hb : Continuous (fun x : K => (⟨x.val.2, x.property⟩ : c.band)) :=
      hv.snd.subtype_mk _
    have ha := (cylinderRotate_jointContinuous (period H i)).comp
      (hv.fst.prodMk (c.chart.symm.continuous.comp hb))
    have hg : Continuous (fun x : K => (rotateBand c x.val.1 ⟨x.val.2, x.property⟩).val) :=
      continuous_subtypeVal.comp (c.chart.continuous.comp ha)
    exact hg.congr (fun x => (rotate_band c x.val.1 ⟨x.val.2, x.property⟩).symm)
  have hd : ContinuousOn (fun x : ℝ × Pants H => rotate c x.1 x.2) U := by
    apply continuous_snd.continuousOn.congr
    intro x hx
    exact rotate_eq_of_mem_closure_compl c x.1 x.2 hx
  have he : K ∪ U = univ := by
    refine eq_univ_of_forall ?_
    intro x
    by_cases hx : x.2 ∈ c.band
    · exact Or.inl hx
    · exact Or.inr (subset_closure hx)
  rw [← continuousOn_univ, ← he]
  exact hc.union_of_isClosed hd hK hU

private theorem rotate_continuous {H : RightAngledHexagon} {i : Fin 3} (c : CuffCollar H i)
    (s : ℝ) : Continuous (rotate c s) :=
  (rotate_jointContinuous c).comp (continuous_const.prodMk continuous_id)

private theorem rotate_inverse {H : RightAngledHexagon} {i : Fin 3} (c : CuffCollar H i)
    (s : ℝ) : Function.LeftInverse (rotate c (-s)) (rotate c s) := by
  intro p
  by_cases hp : p ∈ c.band
  · rw [rotate_band c s ⟨p, hp⟩, rotate_band]
    simp only [rotateBand, c.chart.symm_apply_apply, cylinderRotate_inverse, c.chart.apply_symm_apply]
  · simp [rotate, hp]

/-- Rotate the marked end of the collar and extend by the identity. -/
@[no_expose] def collarRotation {H : RightAngledHexagon} {i : Fin 3} (c : CuffCollar H i)
    (s : ℝ) : Pants H ≃ₜ Pants H where
  toEquiv := ⟨rotate c s, rotate c (-s), rotate_inverse c s, by
    intro p
    have h := rotate_inverse c (-s) p
    rwa [neg_neg] at h⟩
  continuous_toFun := rotate_continuous c s
  continuous_invFun := rotate_continuous c (-s)

/-- The rotation is continuous jointly in displacement and the pants point. -/
theorem collarRotation_jointContinuous {H : RightAngledHexagon} {i : Fin 3}
    (c : CuffCollar H i) : Continuous (fun x : ℝ × Pants H => collarRotation c x.1 x.2) := by
  unfold collarRotation
  exact rotate_jointContinuous c

theorem collarRotation_rotatesCuff {H : RightAngledHexagon} {i : Fin 3}
    (c : CuffCollar H i) (s : ℝ) : RotatesCuff i s (collarRotation c s) := by
  intro j x
  by_cases hj : j = i
  · subst j
    change rotate c s (cuffParam H i x) =
      cuffParam H i (((if i = i then s else 0 : ℝ) : AddCircle (period H i)) + x)
    simp only [if_pos rfl]
    calc
      rotate c s (cuffParam H i x) = rotate c s (c.chart (x, 0)).val :=
        congrArg (rotate c s) (c.at_cuff x).symm
      _ = (c.chart (((s : AddCircle (period H i)) + x), 0)).val := by
        rw [rotate_band]
        simp [rotateBand, cylinderRotate]
      _ = _ := c.at_cuff _
  · change rotate c s (cuffParam H j x) = _
    simp [rotate, c.other_outside j hj, hj, AddCircle.coe_zero]

/-- The topological twist comparison supplied by a marked collar. -/
def shiftWithCollar {H : RightAngledHexagon} (t : Fin 3 → ℝ) {i : Fin 3}
    (c : CuffCollar H i) (s : ℝ) :
    Double H t ≃ₜ Double H (shift t i s) :=
  shiftOfRotation t (collarRotation c s) (collarRotation_rotatesCuff c s)

end Bolza.ThetaFamily.DoubleCollar
