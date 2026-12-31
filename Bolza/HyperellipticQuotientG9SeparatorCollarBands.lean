/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.HyperellipticQuotientG9SeparatorCenteredCylinder
public import Bolza.HyperellipticQuotientG9SeparatorEmbeddedBands
import all Bolza.HyperellipticQuotientG9SeparatorEmbeddedBands
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.HyperellipticQuotientG9SeparatorCollarBands

open Set Topology Bolza.PaperSkeleton.Model Bolza.PaperSkeleton.Geodesics
open Bolza.PaperSkeleton.BersDraft.CutTopologyCuffCylinder
open HyperellipticQuotientG9SeparatorCenteredCylinder
open HyperellipticQuotientG9SeparatorEmbeddedBands (exists_band_radius)
open ThinPartUniformizingAction
open scoped UpperHalfPlane

variable {X : Surface} {c : SimpleGeodesic X} {z : ℍ}

/-- The closed band inside a specified collar, indexed by physical radius. -/
def band (C : CenteredCylinder c z) (r : ℝ) : Set X.carrier :=
  C.map '' {p | |(C.width / 2) * p.1.val| ≤ r}

theorem band_mono (C : CenteredCylinder c z) {r s : ℝ} (h : r ≤ s) :
    band C r ⊆ band C s :=
  Set.image_mono (fun _ hx => le_trans hx h)

theorem exists_band_inside (C : CenteredCylinder c z) {U : Set X.carrier}
    (hU : IsOpen U) (hc : range c.path ⊆ U) :
    ∃ r, 0 < r ∧ r < C.width ∧ band C r ⊆ U := by
  obtain ⟨s, hs, hs₂, h⟩ := exists_band_radius C.embedded hU (C.core.subset.trans hc)
  have hs' : (C.width / 2) * s < C.width := by
    have hlt := mul_lt_mul_of_pos_left hs₂ (half_pos C.positive)
    linarith only [hlt]
  refine ⟨(C.width / 2) * s, mul_pos (half_pos C.positive) hs, hs', ?_⟩
  rintro _ ⟨p, hp, rfl⟩
  apply h p
  change |(C.width / 2) * p.1.val| ≤ (C.width / 2) * s at hp
  rw [abs_mul, abs_of_pos (half_pos C.positive)] at hp
  exact le_of_mul_le_mul_left hp (half_pos C.positive)

/-- Parametrize the same physical band by a closed interval and the
unchanged circle coordinate of its cylinder. -/
theorem exists_band_parametrization (C : CenteredCylinder c z) {r : ℝ}
    (hr : r < C.width) :
    ∃ E : (Icc (-r) r × UnitAddCircle) ≃ₜ band C r,
      ∀ p : Icc (-r) r × UnitAddCircle, ∃ q : Radial × UnitAddCircle,
        (C.width / 2) * q.1.val = p.1.val ∧ q.2 = p.2 ∧ (E p).val = C.map q := by
  let D := Icc (-r) r
  let l := C.width / 2
  have hl : 0 < l := half_pos C.positive
  let i : D → Radial := fun p => ⟨p.val / l, by
    apply abs_lt.mp
    rw [abs_div, abs_of_pos hl, div_lt_iff₀ hl]
    have hp := abs_le.mpr p.property
    dsimp only [l]
    linarith only [hp, hr]⟩
  let f : D × UnitAddCircle → X.carrier := fun p => C.map (i p.1, p.2)
  have hi : Continuous i := (continuous_subtypeVal.div_const l).subtype_mk _
  have hfc : Continuous f := C.embedded.continuous.comp
    ((hi.comp continuous_fst).prodMk continuous_snd)
  have hfi : Function.Injective f := by
    intro p q h
    have he := C.embedded.injective h
    apply Prod.ext
    · apply Subtype.ext
      have hrad := congrArg (fun v : Radial × UnitAddCircle => v.1.val) he
      change p.1.val / l = q.1.val / l at hrad
      exact (div_left_inj' hl.ne').mp hrad
    · exact congrArg (fun v : Radial × UnitAddCircle => v.2) he
  have hs (p : D) : l * (i p).val = p.val := by
    change l * (p.val / l) = p.val
    rw [mul_div_cancel₀ _ hl.ne']
  have hf : range f = band C r := by
    apply Subset.antisymm
    · rintro _ ⟨p, rfl⟩
      refine ⟨(i p.1, p.2), ?_, rfl⟩
      change |l * (i p.1).val| ≤ r
      rw [hs]
      exact abs_le.mpr p.1.property
    · rintro _ ⟨q, hq, rfl⟩
      have hq' : |l * q.1.val| ≤ r := hq
      let p : D := ⟨l * q.1.val, abs_le.mp hq'⟩
      refine ⟨(p, q.2), congrArg C.map (Prod.ext (Subtype.ext ?_) rfl)⟩
      change l * q.1.val / l = q.1.val
      rw [mul_comm l, mul_div_cancel_right₀ _ hl.ne']
  letI positivePeriod : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  letI compactRadial : CompactSpace D := isCompact_iff_compactSpace.mp isCompact_Icc
  let E := (hfc.isClosedEmbedding hfi).isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hf)
  refine ⟨E, fun p => ⟨(i p.1, p.2), hs p.1, rfl, ?_⟩⟩
  rfl

theorem mem_band_iff (C : CenteredCylinder c z) (r : ℝ) (w : ℍ)
    (h : |ThinPartFermi.radius ((nativeSL2 C.frame).symm w)| < C.width) :
    X.projection w ∈ band C r ↔ |ThinPartFermi.radius ((nativeSL2 C.frame).symm w)| ≤ r := by
  obtain ⟨p, hp, hrad⟩ := C.lift w h
  rw [← hp, ← hrad]
  constructor
  · rintro ⟨q, hq, he⟩
    rwa [C.embedded.injective he] at hq
  · intro hp'
    exact ⟨p, hp', rfl⟩

theorem radial_eq (C : CenteredCylinder c z) (w : ℍ)
    (h : |ThinPartFermi.radius ((nativeSL2 C.frame).symm w)| < C.width)
    (q : Radial × UnitAddCircle) (hq : C.map q = X.projection w) :
    (C.width / 2) * q.1.val = ThinPartFermi.radius ((nativeSL2 C.frame).symm w) := by
  obtain ⟨p, hp, hr⟩ := C.lift w h
  exact (congrArg (fun u : Radial × UnitAddCircle => (C.width / 2) * u.1.val)
    (C.embedded.injective (hq.trans hp.symm))).trans hr

end Bolza.HyperellipticQuotientG9SeparatorCollarBands
