/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.KYGlobal.SystoleRay
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.WithDensity

/-! The area formula `polar` of `SystoleRay.quotient_le` from facts on normal segments.
`F (s, r)` is the point at distance `r` along the normal at the foot `s`. -/

set_option autoImplicit false
open MeasureTheory Set Real
open scoped ENNReal

namespace Bolza.PaperSkeleton.KYGlobal.SystolePolar

open Bolza.PaperSkeleton.SurfaceTheta.DoubleTrial.Integrals.Quotient (centeredMass)

/-- The radial measure `cosh r dr`. -/
noncomputable def radial : Measure ℝ := volume.withDensity fun r => ENNReal.ofReal (cosh r)

instance : SFinite radial := by unfold radial; infer_instance

/-- The facts on the normals of one closed geodesic. `Y` is the surface, `d` the distance to the geodesic. -/
structure Normals {Y Φ : Type*} [MeasurableSpace Y] [MeasurableSpace Φ] (ν : Measure Y) (μ : Measure Φ)
    (d : Y → ℝ) (F : Φ × ℝ → Y) : Prop where
  measurable_d : Measurable d
  measurable_F : Measurable F
  nonneg : ∀ y, 0 ≤ d y
  bounded : ∃ D, ∀ y, d y ≤ D
  /-- triangle inequality along one normal, and the foot is on the geodesic -/
  step : ∀ s r r', 0 ≤ r' → r' ≤ r → d (F (s, r)) ≤ d (F (s, r')) + (r - r')
  le_radius : ∀ s r, 0 ≤ r → d (F (s, r)) ≤ r
  /-- an embedded collar -/
  near : ∀ s, ∃ r, 0 < r ∧ d (F (s, r)) = r
  /-- a nearest point is the foot of a normal -/
  cover : ∀ y, ∃ s r, 0 ≤ r ∧ F (s, r) = y ∧ d y = r
  /-- after a point with two feet a normal does not minimize -/
  two_feet : ∀ s s' r, 0 < r → s ≠ s' → F (s, r) = F (s', r) → d (F (s, r)) = r → ∀ r', r < r' → d (F (s, r')) < r'
  /-- change of variables on an injective part -/
  area : ∀ Q : Set (Φ × ℝ), MeasurableSet Q → (∀ p ∈ Q, 0 < p.2) → InjOn F Q → ν (F '' Q) = (μ.prod radial) Q
  /-- the normal map preserves null sets -/
  null : ∀ Q : Set (Φ × ℝ), MeasurableSet Q → (∀ p ∈ Q, 0 < p.2) → (μ.prod radial) Q = 0 → ν (F '' Q) = 0
  null_curve : ν {y | d y = 0} = 0

variable {Y Φ : Type*} [MeasurableSpace Y] [MeasurableSpace Φ] {ν : Measure Y} {μ : Measure Φ}
  {d : Y → ℝ} {F : Φ × ℝ → Y}

/-- The cut radius of a normal. -/
noncomputable def cut (d : Y → ℝ) (F : Φ × ℝ → Y) (s : Φ) : ℝ := sSup {r | 0 ≤ r ∧ d (F (s, r)) = r}

namespace Normals

theorem bdd (N : Normals ν μ d F) (s : Φ) : BddAbove {r | 0 ≤ r ∧ d (F (s, r)) = r} := by
  obtain ⟨D, hD⟩ := N.bounded
  exact ⟨D, fun r hr => hr.2 ▸ hD _⟩

theorem star (N : Normals ν μ d F) {s : Φ} {r r' : ℝ} (h0 : 0 ≤ r') (h : r' ≤ r) (hr : d (F (s, r)) = r) :
    d (F (s, r')) = r' :=
  le_antisymm (N.le_radius s r' h0) (by linarith [N.step s r r' h0 h])

theorem of_lt (N : Normals ν μ d F) {s : Φ} {r : ℝ} (h0 : 0 ≤ r) (h : r < cut d F s) : d (F (s, r)) = r := by
  obtain ⟨q, hq, hq'⟩ := N.near s
  have hne : {r | 0 ≤ r ∧ d (F (s, r)) = r}.Nonempty := ⟨q, hq.le, hq'⟩
  obtain ⟨p, hp, hrp⟩ := exists_lt_of_lt_csSup hne h
  exact N.star h0 hrp.le hp.2

theorem le_cut (N : Normals ν μ d F) {s : Φ} {r : ℝ} (h0 : 0 ≤ r) (h : d (F (s, r)) = r) : r ≤ cut d F s :=
  le_csSup (N.bdd s) ⟨h0, h⟩

theorem cut_pos (N : Normals ν μ d F) (s : Φ) : 0 < cut d F s := by
  obtain ⟨r, hr, h⟩ := N.near s
  exact hr.trans_le (N.le_cut hr.le h)

theorem measurable_cut (N : Normals ν μ d F) : Measurable (cut d F) := by
  refine measurable_of_Ioi fun q => ?_
  have he : cut d F ⁻¹' Ioi q = ⋃ p : ℚ, {s | q < (p : ℝ) ∧ 0 ≤ (p : ℝ) ∧ d (F (s, (p : ℝ))) = p} := by
    ext s
    simp only [mem_preimage, mem_Ioi, mem_iUnion, mem_ofPred_eq]
    constructor
    · intro h
      obtain ⟨p, hp, hp'⟩ := exists_rat_btwn (max_lt h (N.cut_pos s))
      exact ⟨p, (le_max_left _ _).trans_lt hp, ((le_max_right _ _).trans_lt hp).le,
        N.of_lt ((le_max_right _ _).trans_lt hp).le hp'⟩
    · rintro ⟨p, hp, h0, h⟩
      exact hp.trans_le (N.le_cut h0 h)
  rw [he]
  refine MeasurableSet.iUnion fun p => ?_
  have hm : Measurable fun s : Φ => d (F (s, (p : ℝ))) :=
    N.measurable_d.comp (N.measurable_F.comp (measurable_id.prodMk measurable_const))
  exact (MeasurableSet.const _).inter ((MeasurableSet.const _).inter (hm (measurableSet_singleton _)))

/-- The open normal domain. -/
def domain (d : Y → ℝ) (F : Φ × ℝ → Y) : Set (Φ × ℝ) := {p | 0 < p.2 ∧ p.2 < cut d F p.1}

theorem measurable_domain (N : Normals ν μ d F) : MeasurableSet (domain d F) := by
  change MeasurableSet ({p : Φ × ℝ | 0 < p.2} ∩ {p | p.2 < cut d F p.1})
  have h0 : Measurable (fun _ : Φ × ℝ => (0 : ℝ)) := measurable_const
  exact (measurableSet_lt h0 measurable_snd).inter
    (measurableSet_lt measurable_snd (N.measurable_cut.comp measurable_fst))

theorem injOn (N : Normals ν μ d F) : InjOn F (domain d F) := by
  rintro ⟨s, r⟩ ⟨h0, h⟩ ⟨s', r'⟩ ⟨h0', h'⟩ he
  change 0 < r at h0; change 0 < r' at h0'; change r < cut d F s at h; change r' < cut d F s' at h'
  have hr := N.of_lt h0.le h
  have hr' := N.of_lt h0'.le h'
  have e : r = r' := by rw [← hr, ← hr', he]
  subst e
  by_contra hne
  have hs : s ≠ s' := fun e => hne (by rw [e])
  obtain ⟨q, hq, hq'⟩ := exists_between h
  exact (N.two_feet s s' r h0 hs he hr q hq).ne (N.of_lt (h0.trans hq).le hq')

theorem graph_null [SFinite μ] (N : Normals ν μ d F) :
    (μ.prod radial) {p : Φ × ℝ | p.2 = cut d F p.1} = 0 := by
  have hm : MeasurableSet {p : Φ × ℝ | p.2 = cut d F p.1} :=
    measurableSet_eq_fun measurable_snd (N.measurable_cut.comp measurable_fst)
  apply Measure.measure_prod_null_of_ae_null hm
  refine ae_of_all _ fun s => ?_
  have : Prod.mk s ⁻¹' {p : Φ × ℝ | p.2 = cut d F p.1} = {cut d F s} := by ext r; simp
  change radial (Prod.mk s ⁻¹' {p : Φ × ℝ | p.2 = cut d F p.1}) = 0
  rw [this]
  exact (withDensity_absolutelyContinuous _ _) (measure_singleton _)

theorem ae_mem [SFinite μ] (N : Normals ν μ d F) : ∀ᵐ y ∂ν, y ∈ F '' domain d F := by
  have hm : MeasurableSet {p : Φ × ℝ | 0 < p.2 ∧ p.2 = cut d F p.1} := by
    change MeasurableSet ({p : Φ × ℝ | 0 < p.2} ∩ {p | p.2 = cut d F p.1})
    have h0 : Measurable (fun _ : Φ × ℝ => (0 : ℝ)) := measurable_const
    exact (measurableSet_lt h0 measurable_snd).inter
      (measurableSet_eq_fun measurable_snd (N.measurable_cut.comp measurable_fst))
  have hg := N.null _ hm (fun p hp => hp.1) (measure_mono_null (fun p hp => hp.2) N.graph_null)
  refine measure_mono_null (fun y hy => ?_) (measure_union_null N.null_curve hg)
  obtain ⟨s, r, h0, he, hd⟩ := N.cover y
  rcases h0.eq_or_lt with h | h
  · exact Or.inl (hd.trans h.symm)
  · right
    have hle : r ≤ cut d F s := N.le_cut h0 (by rw [he, hd])
    rcases hle.eq_or_lt with h' | h'
    · exact ⟨(s, r), ⟨h, h'⟩, he⟩
    · exact absurd ⟨(s, r), ⟨h, h'⟩, he⟩ hy

/-- The surface measure is the image of the normal measure on the domain. -/
theorem map_eq [SFinite μ] (N : Normals ν μ d F) : Measure.map F ((μ.prod radial).restrict (domain d F)) = ν := by
  ext B hB
  have hP := N.measurable_F hB
  rw [Measure.map_apply N.measurable_F hB, Measure.restrict_apply hP,
    ← N.area _ (hP.inter N.measurable_domain) (fun p hp => hp.2.1) (N.injOn.mono inter_subset_right),
    image_preimage_inter]
  refine measure_congr ?_
  filter_upwards [N.ae_mem] with y hy
  exact ⟨fun h => h.1, fun h => ⟨h, hy⟩⟩

theorem radial_integral {c : ℝ} (hc : 0 ≤ c) (h : ℝ → ℝ) :
    ∫ r in Ioo 0 c, h r ∂radial = ∫ r in (0 : ℝ)..c, h r * cosh r := by
  rw [intervalIntegral.integral_of_le hc, integral_Ioc_eq_integral_Ioo, radial,
    setIntegral_withDensity_eq_setIntegral_toReal_smul₀ (by fun_prop) (ae_of_all _ fun _ => ENNReal.ofReal_lt_top) _ measurableSet_Ioo]
  refine integral_congr_ae (ae_of_all _ fun r => ?_)
  change (ENNReal.ofReal (cosh r)).toReal • h r = h r * cosh r
  rw [ENNReal.toReal_ofReal (cosh_pos r).le, smul_eq_mul, mul_comm]

/-- **The area formula.** -/
theorem polar [SFinite μ] [IsFiniteMeasure ν] (N : Normals ν μ d F) (h : ℝ → ℝ) (hh : Continuous h)
    (hb : ∃ B, ∀ r, 0 ≤ r → |h r| ≤ B) :
    ∫ y, h (d y) ∂ν = ∫ s, (∫ r in (0 : ℝ)..cut d F s, h r * cosh r) ∂μ := by
  obtain ⟨B, hB⟩ := hb
  set W := μ.prod radial
  have hm := N.measurable_domain
  have hfin : IsFiniteMeasure (W.restrict (domain d F)) := by
    refine ⟨?_⟩
    rw [Measure.restrict_apply_univ, ← N.area _ hm (fun p hp => hp.1) N.injOn]
    exact measure_lt_top _ _
  have hint : IntegrableOn (fun p : Φ × ℝ => h p.2) (domain d F) W := by
    refine Integrable.of_bound (hh.measurable.comp measurable_snd).aestronglyMeasurable B ?_
    filter_upwards [ae_restrict_mem hm] with p hp using hB _ hp.1.le
  calc ∫ y, h (d y) ∂ν = ∫ y, h (d y) ∂(Measure.map F (W.restrict (domain d F))) := by rw [N.map_eq]
    _ = ∫ p in domain d F, h (d (F p)) ∂W :=
      integral_map N.measurable_F.aemeasurable (hh.measurable.comp N.measurable_d).aestronglyMeasurable
    _ = ∫ p in domain d F, h p.2 ∂W :=
      setIntegral_congr_fun hm fun p hp => congrArg h (N.of_lt hp.1.le hp.2)
    _ = ∫ p, (domain d F).indicator (fun p => h p.2) p ∂W := (integral_indicator hm).symm
    _ = ∫ s, ∫ r, (domain d F).indicator (fun p => h p.2) (s, r) ∂radial ∂μ :=
      integral_prod _ ((integrable_indicator_iff hm).mpr hint)
    _ = _ := by
      refine integral_congr_ae (ae_of_all _ fun s => ?_)
      change ∫ r, (domain d F).indicator (fun p => h p.2) (s, r) ∂radial = ∫ r in (0 : ℝ)..cut d F s, h r * cosh r
      rw [← radial_integral (N.cut_pos s).le, ← integral_indicator measurableSet_Ioo]
      rfl

/-- **The systole step from the facts on normals.** -/
theorem quotient_le [IsFiniteMeasure ν] [IsFiniteMeasure μ] (N : Normals ν μ d F) {ell : ℝ} (hell : 0 < ell)
    (hle : ell ≤ 273 / 100) (hν : ν.real univ = 4 * π) (hμ : μ.real univ = 2 * ell) :
    0 < centeredMass ν (fun y => SystoleRay.G (ell / (2 * π)) (d y)) ∧
      (∫ y, SystoleRay.H (ell / (2 * π)) (d y) ∂ν) /
        centeredMass ν (fun y => SystoleRay.G (ell / (2 * π)) (d y)) ≤ 383 / 100 :=
  SystoleRay.quotient_le ν μ hell hle hν hμ N.measurable_d N.nonneg N.measurable_cut N.cut_pos (N.polar)

end Normals
end Bolza.PaperSkeleton.KYGlobal.SystolePolar

#print axioms Bolza.PaperSkeleton.KYGlobal.SystolePolar.Normals.polar
#print axioms Bolza.PaperSkeleton.KYGlobal.SystolePolar.Normals.quotient_le
