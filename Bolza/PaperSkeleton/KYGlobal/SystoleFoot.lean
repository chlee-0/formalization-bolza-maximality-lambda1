/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.KYGlobal.SystolePolar
import Bolza.ThinBalancedCut.RadialGeometry
import Bolza.ThinPartFermiVolume

/-! Transport the native Fermi chart to the signed normal coordinates. -/

set_option autoImplicit false
open MeasureTheory Set Real
open scoped ENNReal UpperHalfPlane

namespace Bolza.PaperSkeleton.KYGlobal.SystoleFoot

open ThinPartFermi (lift)
open ThinBalancedCut.RadialGeometry (radial_dist)
open SurfaceTheta.DoubleTrial.Integrals.Quotient (centeredMass)

/-- The distance from `p` to a point of one normal. -/
theorem cosh_dist_lift (ell r t : ℝ) (p : ℍ) :
    cosh (dist (lift ell (r, t)) p) =
      (p.re ^ 2 + p.im ^ 2 + exp (ell * t) ^ 2) / (2 * p.im * exp (ell * t)) * cosh r - p.re / p.im * sinh r := by
  have hy : p.im ≠ 0 := p.im_pos.ne'
  have hk : exp (ell * t) ≠ 0 := (exp_pos _).ne'
  have hc : cosh r ≠ 0 := (cosh_pos r).ne'
  rw [UpperHalfPlane.cosh_dist', ThinPartFermi.lift_re, ThinPartFermi.lift_im]
  dsimp only [ThinPartFermi.x, ThinPartFermi.y, ThinPartFermi.scale]
  simp only [tanh_eq_sinh_div_cosh]
  field_simp
  linear_combination (-(exp (ell * t)) ^ 2) * cosh_sq_sub_sinh_sq r

/-- **The strict triangle inequality on a normal.** A point at distance `r` from the point at radius `r`, and at
distance `r'` from the point at a larger radius `r'`, is the foot. `σ = ±1` is the side. -/
theorem foot_of_two (ell t : ℝ) {σ r r' : ℝ} (hσ : σ = 1 ∨ σ = -1) (hr : 0 < r) (h : r < r') (p : ℍ)
    (h1 : dist (lift ell (σ * r, t)) p ≤ r) (h2 : r' ≤ dist (lift ell (σ * r', t)) p) : p = lift ell (0, t) := by
  have hy := p.im_pos
  have hk := exp_pos (ell * t)
  have e1 : cosh (dist (lift ell (σ * r, t)) p) ≤ cosh r := by
    rw [cosh_le_cosh, abs_of_nonneg dist_nonneg, abs_of_pos hr]; exact h1
  have e2 : cosh r' ≤ cosh (dist (lift ell (σ * r', t)) p) := by
    rw [cosh_le_cosh, abs_of_nonneg dist_nonneg, abs_of_pos (hr.trans h)]; exact h2
  rw [cosh_dist_lift] at e1 e2
  set P := (p.re ^ 2 + p.im ^ 2 + exp (ell * t) ^ 2) / (2 * p.im * exp (ell * t)) with hP
  set q := p.re / p.im with hq
  have hP0 : 0 < P := by rw [hP]; positivity
  have hPq : 1 + q ^ 2 ≤ P ^ 2 := by
    have : P ^ 2 - q ^ 2 - 1 = ((p.re ^ 2 + p.im ^ 2 - exp (ell * t) ^ 2) / (2 * p.im * exp (ell * t))) ^ 2 := by
      rw [hP, hq]; field_simp; ring
    nlinarith [sq_nonneg ((p.re ^ 2 + p.im ^ 2 - exp (ell * t) ^ 2) / (2 * p.im * exp (ell * t)))]
  have hcs : ∀ a, cosh (σ * a) = cosh a ∧ sinh (σ * a) = σ * sinh a := by
    intro a; rcases hσ with e | e <;> simp [e]
  rw [(hcs r).1, (hcs r).2] at e1
  rw [(hcs r').1, (hcs r').2] at e2
  have hs : 0 < sinh (r' - r) := sinh_pos_iff.mpr (sub_pos.mpr h)
  rw [sinh_sub] at hs
  have hc := cosh_pos r
  have hc' := cosh_pos r'
  have k1 := mul_le_mul_of_nonneg_right e1 hc'.le
  have k2 := mul_le_mul_of_nonneg_right e2 hc.le
  have k3 : (q * σ) * (sinh r' * cosh r - cosh r' * sinh r) ≤ 0 := by nlinarith
  have k4 : q * σ ≤ 0 := by
    by_contra hn
    exact absurd (mul_pos (not_le.mp hn) hs) (not_lt.mpr k3)
  have k5 : P * cosh r ≤ 1 * cosh r := by
    have : (q * σ) * sinh r ≤ 0 := mul_nonpos_of_nonpos_of_nonneg k4 (sinh_pos_iff.mpr hr).le
    nlinarith
  have k6 : P ≤ 1 := le_of_mul_le_mul_right k5 hc
  have hq0 : q = 0 := by
    have : q ^ 2 ≤ 0 := by nlinarith
    exact pow_eq_zero_iff (two_ne_zero) |>.mp (le_antisymm this (sq_nonneg q))
  have hP1 : P = 1 := by
    refine le_antisymm k6 ?_
    nlinarith [sq_nonneg q]
  have hx : p.re = 0 := by
    rw [hq, div_eq_zero_iff] at hq0
    exact hq0.resolve_right hy.ne'
  have hi : p.im = exp (ell * t) := by
    rw [hP, div_eq_one_iff_eq (by positivity), hx] at hP1
    have : (p.im - exp (ell * t)) ^ 2 = 0 := by linarith
    exact sub_eq_zero.mp (pow_eq_zero_iff (two_ne_zero) |>.mp this)
  refine UpperHalfPlane.ext_re_im ?_ ?_
  · simp [ThinPartFermi.lift_re, ThinPartFermi.x, hx]
  · simp [ThinPartFermi.lift_im, ThinPartFermi.y, ThinPartFermi.scale, hi]

/-- Feet: a side and an angular coordinate in one period. -/
abbrev Feet := Bool × Ico (0 : ℝ) 1

def side (b : Bool) : ℝ := if b then 1 else -1

theorem side_cases (b : Bool) : side b = 1 ∨ side b = -1 := by cases b <;> simp [side]

theorem side_abs (b : Bool) (r : ℝ) : |side b * r| = |r| := by cases b <;> simp [side]

/-- The signed coordinates of the point at radius `r` on the normal at a foot. -/
def signed (p : Feet × ℝ) : ℝ × ℝ := (side p.1.1 * p.2, p.1.2)

/-- Lebesgue measure on one period. -/
noncomputable def angle : Measure (Ico (0 : ℝ) 1) := Measure.comap Subtype.val volume

theorem angle_univ : angle univ = 1 := by
  rw [angle, Measure.comap_apply _ Subtype.val_injective (fun s hs => measurableSet_Ico.subtype_image hs) _
    MeasurableSet.univ, image_univ, Subtype.range_coe]
  simp

instance : IsFiniteMeasure angle := ⟨by rw [angle_univ]; exact ENNReal.one_lt_top⟩

/-- The measure `ell dt` on both sides. -/
noncomputable def feet (ell : ℝ) : Measure Feet :=
  ENNReal.ofReal ell • (Measure.count : Measure Bool).prod angle

theorem measurable_side : Measurable side := measurable_of_countable _

theorem measurable_signed : Measurable signed :=
  ((measurable_side.comp (measurable_fst.comp measurable_fst)).mul measurable_snd).prodMk
    (measurable_subtype_coe.comp (measurable_snd.comp measurable_fst))

theorem signed_injOn : InjOn signed {p | 0 < p.2} := by
  rintro ⟨⟨b, t⟩, r⟩ h ⟨⟨b', t'⟩, r'⟩ h' he
  change 0 < r at h; change 0 < r' at h'
  have h1 : side b * r = side b' * r' := congrArg Prod.fst he
  have h2 : t = t' := Subtype.ext (congrArg Prod.snd he)
  subst h2
  cases b <;> cases b' <;> simp [side] at h1 ⊢ <;> linarith

theorem lintegral_line (h : ℝ → ℝ≥0∞) :
    ∫⁻ r, h r = (∫⁻ r in Ioi 0, h r) + ∫⁻ r in Ioi 0, h (-r) := by
  rw [← lintegral_add_compl h (measurableSet_Ioi (a := (0 : ℝ))), compl_Ioi]
  congr 1
  rw [setLIntegral_congr Iio_ae_eq_Iic.symm]
  have := (Measure.measurePreserving_neg (volume : Measure ℝ)).setLIntegral_comp_preimage_emb
    (MeasurableEquiv.neg ℝ).measurableEmbedding h (Iio 0)
  rw [← this]
  simp

/-- The Fermi area in the coordinates (foot, radius). -/
theorem area_signed {ell : ℝ} (hell : 0 < ell) {S : Set (ℝ × ℝ)} (hS : MeasurableSet S)
    (hS1 : ∀ p ∈ S, p.2 ∈ Ico (0 : ℝ) 1) :
    ((feet ell).prod SystolePolar.radial) {p | 0 < p.2 ∧ signed p ∈ S} = ThinPartFermiVolume.area ell S := by
  set f : ℝ × ℝ → ℝ≥0∞ := S.indicator fun p => ENNReal.ofReal (cosh p.1) with hf
  have hfm : Measurable f := (by fun_prop : Measurable fun p : ℝ × ℝ => ENNReal.ofReal (cosh p.1)).indicator hS
  let G : Bool → ℝ → ℝ≥0∞ := fun b t => ∫⁻ r in Ioi 0, f (side b * r, t)
  have hG : ∀ b, Measurable (G b) := by
    intro b
    have : Measurable (Function.uncurry fun (t r : ℝ) => f (side b * r, t)) :=
      hfm.comp ((measurable_const.mul measurable_snd).prodMk measurable_fst)
    exact this.lintegral_prod_right
  have hG0 : ∀ b t, t ∉ Ico (0 : ℝ) 1 → G b t = 0 := by
    intro b t ht
    have : ∀ r, f (side b * r, t) = 0 := fun r => indicator_of_notMem (fun h => ht (hS1 _ h)) _
    simp [G, this]
  have hR : ThinPartFermiVolume.area ell S = ENNReal.ofReal ell * ∫⁻ t, (G true t + G false t) := by
    have e1 : ThinPartFermiVolume.area ell S = ∫⁻ p, ENNReal.ofReal ell * f p := by
      rw [ThinPartFermiVolume.area, withDensity_apply _ hS, ← lintegral_indicator hS]
      refine lintegral_congr fun p => ?_
      by_cases hp : p ∈ S <;> simp [hf, hp, ENNReal.ofReal_mul hell.le]
    rw [e1, lintegral_const_mul _ hfm, Measure.volume_eq_prod, lintegral_prod_symm _ hfm.aemeasurable]
    congr 1
    refine lintegral_congr fun t => ?_
    rw [lintegral_line]
    simp [G, side]
  have hm : MeasurableSet {p : Feet × ℝ | 0 < p.2 ∧ signed p ∈ S} := by
    change MeasurableSet ({p : Feet × ℝ | 0 < p.2} ∩ signed ⁻¹' S)
    have h0 : Measurable (fun _ : Feet × ℝ => (0 : ℝ)) := measurable_const
    exact (measurableSet_lt h0 measurable_snd).inter (measurable_signed hS)
  have hrad : ∀ s : Feet, SystolePolar.radial (Prod.mk s ⁻¹' {p | 0 < p.2 ∧ signed p ∈ S}) = G s.1 s.2 := by
    intro s
    have hms := measurable_prodMk_left (x := s) hm
    change _ = ∫⁻ r in Ioi 0, f (side s.1 * r, (s.2 : ℝ))
    rw [SystolePolar.radial, withDensity_apply _ hms, ← lintegral_indicator hms,
      ← lintegral_indicator measurableSet_Ioi]
    refine lintegral_congr fun r => ?_
    have hc : cosh (side s.1 * r) = cosh r := by rcases side_cases s.1 with e | e <;> simp [e]
    by_cases h0 : 0 < r <;> by_cases h1 : (side s.1 * r, (s.2 : ℝ)) ∈ S <;>
      simp [hf, signed, h0, h1, hc, indicator]
  rw [Measure.prod_apply hm, hR, feet, lintegral_smul_measure, smul_eq_mul]
  congr 1
  simp_rw [hrad]
  have hGm : Measurable fun s : Feet => G s.1 s.2 :=
    measurable_from_prod_countable_right fun b => (hG b).comp measurable_subtype_coe
  rw [lintegral_prod _ hGm.aemeasurable, lintegral_count, tsum_bool, lintegral_add_left (hG true), add_comm]
  have hsub : ∀ b, ∫⁻ t : Ico (0 : ℝ) 1, G b t ∂angle = ∫⁻ t, G b t := by
    intro b
    rw [angle, lintegral_subtype_comap measurableSet_Ico, ← lintegral_indicator measurableSet_Ico]
    refine lintegral_congr fun t => ?_
    by_cases ht : t ∈ Ico (0 : ℝ) 1
    · rw [indicator_of_mem ht]
    · rw [indicator_of_notMem ht, hG0 b t ht]
  rw [hsub, hsub]

instance (ell : ℝ) : IsFiniteMeasure (feet ell) := by
  refine ⟨?_⟩
  rw [feet, Measure.smul_apply, smul_eq_mul, ← univ_prod_univ, Measure.prod_prod]
  refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.mul_lt_top ?_ ?_)
  · exact measure_lt_top _ _
  · exact measure_lt_top _ _

theorem feet_total {ell : ℝ} (hell : 0 < ell) : (feet ell).real univ = 2 * ell := by
  have h2 : (Measure.count : Measure Bool) univ = 2 := by
    rw [← lintegral_one, lintegral_count, tsum_bool, one_add_one_eq_two]
  rw [Measure.real, feet, Measure.smul_apply, smul_eq_mul, ← univ_prod_univ, Measure.prod_prod, angle_univ, h2]
  simp [ENNReal.toReal_ofReal hell.le, mul_comm]

/-- **The energy of `G ∘ D` at one point of a Fermi chart.** `D` is the distance in the chart, with slope at most 1 for
the metric `v₁² + c² v₂²`, and `V` is the gradient of `G ∘ D`. Main has the case of a constant bound
(`LipschitzNativeH1.ChartEnergy.chart_energy_ae`). -/
theorem chart_energy {D : ℝ × ℝ → ℝ} {G : ℝ → ℝ} {g c : ℝ} {p V : ℝ × ℝ} (hD : DifferentiableAt ℝ D p)
    (hG : HasDerivAt G g (D p)) (hle : ∀ v : ℝ × ℝ, |fderiv ℝ D p v| ≤ √(v.1 * v.1 + c ^ 2 * v.2 * v.2))
    (hV : ∀ v : ℝ × ℝ, V.1 * v.1 + c ^ 2 * V.2 * v.2 = fderiv ℝ (G ∘ D) p v) :
    V.1 * V.1 + c ^ 2 * V.2 * V.2 ≤ g ^ 2 := by
  have he : 0 ≤ V.1 * V.1 + c ^ 2 * V.2 * V.2 := by
    have : V.1 * V.1 + c ^ 2 * V.2 * V.2 = V.1 ^ 2 + (c * V.2) ^ 2 := by ring
    rw [this]; positivity
  have h1 : fderiv ℝ (G ∘ D) p V = g * fderiv ℝ D p V := by
    have h := hG.comp_hasFDerivAt p hD.hasFDerivAt
    rw [h.fderiv]; rfl
  have h2 := hV V
  rw [h1] at h2
  have h3 : (fderiv ℝ D p V) ^ 2 ≤ V.1 * V.1 + c ^ 2 * V.2 * V.2 := by
    have := pow_le_pow_left₀ (abs_nonneg _) (hle V) 2
    rwa [sq_abs, sq_sqrt he] at this
  set E := V.1 * V.1 + c ^ 2 * V.2 * V.2
  rcases he.eq_or_lt with h0 | h0
  · rw [← h0]; exact sq_nonneg g
  · have h4 : E * E ≤ g ^ 2 * E := by
      calc E * E = g ^ 2 * (fderiv ℝ D p V) ^ 2 := by rw [h2]; ring
        _ ≤ g ^ 2 * E := mul_le_mul_of_nonneg_left h3 (sq_nonneg g)
    exact le_of_mul_le_mul_right h4 h0

/-- The facts on one lifted axis. `pr` is the projection, `e` places the axis, `A` is the geodesic. -/
structure Axis {Y : Type*} [MeasurableSpace Y] (ν : Measure Y) (d : Y → ℝ) (A : Set Y) (pr : ℍ → Y)
    (e : ℍ ≃ᵢ ℍ) (ell : ℝ) : Prop where
  pos : 0 < ell
  measurable_d : Measurable d
  measurable_map : Measurable fun p => pr (e (lift ell p))
  nonneg : ∀ y, 0 ≤ d y
  bounded : ∃ D, ∀ y, d y ≤ D
  on_axis : ∀ t, pr (e (lift ell (0, t))) ∈ A
  le_lift : ∀ z w, pr w ∈ A → d (pr z) ≤ dist z w
  nearest : ∀ z, ∃ w, pr w ∈ A ∧ d (pr z) = dist z w
  deck : ∀ z w, pr z = pr w → ∃ g : ℍ ≃ᵢ ℍ, g z = w ∧ (∀ v, pr (g v) = pr v) ∧ ∀ v, g v = v → ∀ u, g u = u
  /-- the geodesic is simple -/
  simple : InjOn (fun t => pr (e (lift ell (0, t)))) (Ico 0 1)
  cover : ∀ y, ∃ r, ∃ t ∈ Ico (0 : ℝ) 1, pr (e (lift ell (r, t))) = y ∧ d y = |r|
  /-- an embedded collar -/
  collar : ∃ ρ > 0, ∀ u v : ℝ × ℝ, |u.1| < ρ → |v.1| < ρ → pr (e (lift ell u)) = pr (e (lift ell v)) → u.1 = v.1
  area : ∀ Q : Set (ℝ × ℝ), MeasurableSet Q → InjOn (fun p => pr (e (lift ell p))) Q →
    ν ((fun p => pr (e (lift ell p))) '' Q) = ThinPartFermiVolume.area ell Q
  /-- countably many injective pieces -/
  patches : ∃ B : ℕ → Set (ℝ × ℝ), (∀ n, MeasurableSet (B n)) ∧ (⋃ n, B n) = univ ∧
    ∀ n, InjOn (fun p => pr (e (lift ell p))) (B n)

namespace Axis
variable {Y : Type*} [MeasurableSpace Y] {ν : Measure Y} {d : Y → ℝ} {A : Set Y} {pr : ℍ → Y} {e : ℍ ≃ᵢ ℍ} {ell : ℝ}

theorem null (N : Axis ν d A pr e ell) (Q : Set (ℝ × ℝ)) (hQ : MeasurableSet Q) (h : ThinPartFermiVolume.area ell Q = 0) :
    ν ((fun p => pr (e (lift ell p))) '' Q) = 0 := by
  obtain ⟨B, hB, hU, hi⟩ := N.patches
  have hc : Q = ⋃ n, Q ∩ B n := by rw [← inter_iUnion, hU, inter_univ]
  rw [hc, image_iUnion]
  refine measure_iUnion_null fun n => ?_
  rw [N.area _ (hQ.inter (hB n)) ((hi n).mono inter_subset_right)]
  exact measure_mono_null inter_subset_left h

/-- The point at radius `r` on the normal at a foot. -/
noncomputable def F (pr : ℍ → Y) (e : ℍ ≃ᵢ ℍ) (ell : ℝ) (p : Feet × ℝ) : Y := pr (e (lift ell (signed p)))

theorem le_abs (N : Axis ν d A pr e ell) (r t : ℝ) : d (pr (e (lift ell (r, t)))) ≤ |r| := by
  have := N.le_lift (e (lift ell (r, t))) _ (N.on_axis t)
  rwa [e.dist_eq, radial_dist, sub_zero] at this

theorem two_feet (N : Axis ν d A pr e ell) (s s' : Feet) (r : ℝ) (hr : 0 < r) (hs : s ≠ s')
    (he : F pr e ell (s, r) = F pr e ell (s', r)) (r' : ℝ) (h : r < r') : d (F pr e ell (s, r')) < r' := by
  by_contra hn
  obtain ⟨g, hg, hpr, hfix⟩ := N.deck _ _ he.symm
  set p := g (e (lift ell (0, (s'.2 : ℝ)))) with hp
  have hpA : pr p ∈ A := by rw [hp, hpr]; exact N.on_axis _
  have h1 : dist (e (lift ell (side s.1 * r, (s.2 : ℝ)))) p = r := by
    have : g (e (lift ell (side s'.1 * r, (s'.2 : ℝ)))) = e (lift ell (side s.1 * r, (s.2 : ℝ))) := hg
    rw [← this, hp, g.dist_eq, e.dist_eq, radial_dist, sub_zero, side_abs, abs_of_pos hr]
  have h2 : r' ≤ dist (e (lift ell (side s.1 * r', (s.2 : ℝ)))) p :=
    (not_lt.mp hn).trans (N.le_lift _ _ hpA)
  have hback : ∀ z, dist (e z) p = dist z (e.symm p) := fun z => by
    rw [← e.dist_eq z, e.apply_symm_apply]
  rw [hback] at h1 h2
  have hf := foot_of_two ell s.2 (side_cases s.1) hr h _ h1.le h2
  have hf' : p = e (lift ell (0, (s.2 : ℝ))) := by rw [← hf, e.apply_symm_apply]
  have ht : s'.2 = s.2 := Subtype.ext <| N.simple s'.2.2 s.2.2 <| by
    change pr _ = pr _
    rw [← hf', hp, hpr]
  have hid := hfix (e (lift ell (0, (s'.2 : ℝ)))) (by rw [← hp, hf', ht])
  have hz : e (lift ell (side s'.1 * r, (s'.2 : ℝ))) = e (lift ell (side s.1 * r, (s.2 : ℝ))) :=
    (hid _).symm.trans hg
  have hd := radial_dist ell (side s'.1 * r) (side s.1 * r) s.2
  rw [ht] at hz
  rw [e.injective hz, dist_self] at hd
  have hd' : side s'.1 * r = side s.1 * r := sub_eq_zero.mp (abs_eq_zero.mp hd.symm)
  have hS : signed (s, r) = signed (s', r) := Prod.ext hd'.symm (congrArg Subtype.val ht.symm)
  exact hs (congrArg Prod.fst (signed_injOn (show (s, r) ∈ {p : Feet × ℝ | 0 < p.2} from hr)
    (show (s', r) ∈ {p : Feet × ℝ | 0 < p.2} from hr) hS))

/-- **The structure `Normals` from one lifted axis.** -/
theorem normals (N : Axis ν d A pr e ell) : SystolePolar.Normals ν (feet ell) d (F pr e ell) where
  measurable_d := N.measurable_d
  measurable_F := N.measurable_map.comp measurable_signed
  nonneg := N.nonneg
  bounded := N.bounded
  step := by
    intro s r r' _ h
    obtain ⟨w, hw, hd⟩ := N.nearest (e (lift ell (signed (s, r'))))
    have h1 := N.le_lift (e (lift ell (signed (s, r)))) w hw
    have h2 := dist_triangle (e (lift ell (signed (s, r)))) (e (lift ell (signed (s, r')))) w
    have h3 : dist (e (lift ell (signed (s, r)))) (e (lift ell (signed (s, r')))) = r - r' := by
      rw [e.dist_eq]
      change dist (lift ell (side s.1 * r, (s.2 : ℝ))) (lift ell (side s.1 * r', (s.2 : ℝ))) = _
      rw [radial_dist, ← mul_sub, side_abs, abs_of_nonneg (sub_nonneg.mpr h)]
    change d (pr _) ≤ d (pr _) + _
    rw [hd]
    linarith
  le_radius := by
    intro s r h
    have := N.le_abs (side s.1 * r) s.2
    rwa [side_abs, abs_of_nonneg h] at this
  near := by
    intro s
    obtain ⟨ρ, hρ, hc⟩ := N.collar
    refine ⟨ρ / 2, half_pos hρ, ?_⟩
    obtain ⟨r, t, _, hy, hd⟩ := N.cover (F pr e ell (s, ρ / 2))
    have h1 : |side s.1 * (ρ / 2)| = ρ / 2 := by rw [side_abs, abs_of_pos (half_pos hρ)]
    have h2 : |r| ≤ ρ / 2 := by
      have := N.le_abs (side s.1 * (ρ / 2)) s.2
      rw [h1] at this
      rw [← hd]
      exact this
    have h3 : r = side s.1 * (ρ / 2) :=
      hc (r, t) (side s.1 * (ρ / 2), s.2) (by change |r| < ρ; linarith)
        (by change |side s.1 * (ρ / 2)| < ρ; rw [h1]; linarith) hy
    rw [hd, h3, h1]
  cover := by
    intro y
    obtain ⟨r, t, ht, hy, hd⟩ := N.cover y
    rcases le_total 0 r with h | h
    · exact ⟨(true, ⟨t, ht⟩), r, h, by simpa [F, signed, side] using hy, by rw [hd, abs_of_nonneg h]⟩
    · exact ⟨(false, ⟨t, ht⟩), -r, by linarith, by simpa [F, signed, side] using hy, by rw [hd, abs_of_nonpos h]⟩
  two_feet := fun s s' r hr hs he _ r' h => N.two_feet s s' r hr hs he r' h
  area := by
    intro Q hQ h0 hi
    have : StandardBorelSpace (Ico (0 : ℝ) 1) := measurableSet_Ico.standardBorel
    have hS : MeasurableSet (signed '' Q) := hQ.image_of_measurable_injOn measurable_signed (signed_injOn.mono fun p hp => h0 p hp)
    have hj : InjOn (fun p => pr (e (lift ell p))) (signed '' Q) := by
      rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ h
      rw [hi hp hq h]
    have hQ' : {p : Feet × ℝ | 0 < p.2 ∧ signed p ∈ signed '' Q} = Q := by
      ext p
      constructor
      · rintro ⟨h, q, hq, hqp⟩
        rwa [← signed_injOn (h0 q hq) h hqp]
      · exact fun h => ⟨h0 p h, mem_image_of_mem _ h⟩
    have := area_signed N.pos hS (by rintro _ ⟨p, _, rfl⟩; exact p.1.2.2)
    rw [hQ'] at this
    rw [this, ← N.area _ hS hj, image_image]
    rfl
  null := by
    intro Q hQ h0 hz
    have : StandardBorelSpace (Ico (0 : ℝ) 1) := measurableSet_Ico.standardBorel
    have hS : MeasurableSet (signed '' Q) := hQ.image_of_measurable_injOn measurable_signed (signed_injOn.mono fun p hp => h0 p hp)
    have hQ' : {p : Feet × ℝ | 0 < p.2 ∧ signed p ∈ signed '' Q} = Q := by
      ext p
      constructor
      · rintro ⟨h, q, hq, hqp⟩
        rwa [← signed_injOn (h0 q hq) h hqp]
      · exact fun h => ⟨h0 p h, mem_image_of_mem _ h⟩
    have := area_signed N.pos hS (by rintro _ ⟨p, _, rfl⟩; exact p.1.2.2)
    rw [hQ', hz] at this
    have h := N.null _ hS this.symm
    rwa [image_image] at h
  null_curve := by
    have hm : MeasurableSet (({0} : Set ℝ) ×ˢ (univ : Set ℝ)) := (measurableSet_singleton 0).prod MeasurableSet.univ
    have h0 : ThinPartFermiVolume.area ell (({0} : Set ℝ) ×ˢ (univ : Set ℝ)) = 0 := by
      refine (withDensity_absolutelyContinuous _ _) ?_
      rw [Measure.volume_eq_prod, Measure.prod_prod]
      simp
    refine measure_mono_null ?_ (N.null _ hm h0)
    intro y hy
    obtain ⟨r, t, _, hpr, hd⟩ := N.cover y
    have : r = 0 := abs_eq_zero.mp (hd.symm.trans hy)
    exact ⟨(r, t), ⟨this, mem_univ _⟩, hpr⟩

/-- **The systole step for one lifted axis of length at most 2.73 on a surface of area `4π`.** -/
theorem quotient_le [IsFiniteMeasure ν] (N : Axis ν d A pr e ell) (hle : ell ≤ 273 / 100)
    (hν : ν.real univ = 4 * Real.pi) :
    0 < centeredMass ν (fun y => SystoleRay.G (ell / (2 * Real.pi)) (d y)) ∧
      (∫ y, SystoleRay.H (ell / (2 * Real.pi)) (d y) ∂ν) /
        centeredMass ν (fun y => SystoleRay.G (ell / (2 * Real.pi)) (d y)) ≤ 383 / 100 :=
  N.normals.quotient_le N.pos hle hν (feet_total N.pos)

end Axis
end Bolza.PaperSkeleton.KYGlobal.SystoleFoot

#print axioms Bolza.PaperSkeleton.KYGlobal.SystoleFoot.foot_of_two
#print axioms Bolza.PaperSkeleton.KYGlobal.SystoleFoot.area_signed
#print axioms Bolza.PaperSkeleton.KYGlobal.SystoleFoot.chart_energy
#print axioms Bolza.PaperSkeleton.KYGlobal.SystoleFoot.Axis.normals
#print axioms Bolza.PaperSkeleton.KYGlobal.SystoleFoot.Axis.quotient_le
