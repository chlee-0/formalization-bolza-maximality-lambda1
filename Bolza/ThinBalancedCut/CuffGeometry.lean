/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.ClosedGeodesicsLoops
public import Bolza.PaperSkeleton.ClosedGeodesicsStraight
public import Bolza.ThinBalancedCut.SurfaceArea
public import Mathlib.Algebra.Field.Periodic
public import Mathlib.Algebra.Order.ToIntervalMod

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.ThinBalancedCut.CuffGeometry

open PaperSkeleton.Model PaperSkeleton.Geodesics PaperSkeleton.ClosedGeodesicsLoops
open PaperSkeleton.ClosedGeodesicsStraight PaperSkeleton.ClosedGeodesicsVertical
open ThinPartFermi ThinPartFermiQuotient ThinPartUniformizingAction
open ThinPartEmbeddedCollar ThinPartNativeClassification ThinPartIsometryAnalytic
open SurfaceArea Set Filter Metric Topology
open scoped ENNReal UpperHalfPlane MatrixGroups

private theorem periodicExtension_continuous {X : Surface} (c : SimpleGeodesic X) :
    Continuous c.periodicExtension := by
  apply continuous_iff_continuousAt.mpr
  intro s
  apply (@EMetric.continuousAt_iff' (α := X.carrier) (β := ℝ)
    (intrinsicPseudoMetric X) inferInstance c.periodicExtension s).mpr
  intro ε hε
  obtain ⟨r, hr, hd⟩ := c.locallyGeodesic s
  have hc : Continuous (fun t : ℝ => ENNReal.ofReal (c.length * |t - s|)) :=
    ENNReal.continuous_ofReal.comp
      (continuous_const.mul ((continuous_id.sub continuous_const).abs))
  have hlim : ENNReal.ofReal (c.length * |s - s|) < ε := by simpa using hε
  have he := hc.continuousAt.eventually (Iio_mem_nhds hlim)
  have hb : ∀ᶠ t : ℝ in 𝓝 s, |t - s| < r := by
    filter_upwards [Metric.ball_mem_nhds s hr] with t ht
    simpa only [Metric.mem_ball, Real.dist_eq] using ht
  filter_upwards [he, hb] with t ht htr
  change ENNReal.ofReal (c.length * |t - s|) < ε at ht
  exact (hd t s htr (by simpa using hr)).trans_lt ht

private theorem lift_locally_straight {X : Surface} (c : SimpleGeodesic X)
    (G : C(ℝ, ℍ)) (hG : X.projection ∘ G = c.periodicExtension) (s : ℝ) :
    ∃ r > 0, ∀ t ∈ ball s r, ∀ u ∈ ball s r, dist (G t) (G u) = c.length * |t - u| := by
  obtain ⟨R, hR, hlocal⟩ := projection_local_distance X (G s)
  obtain ⟨r, hr, hc⟩ := c.locallyGeodesic s
  have hn := G.continuous.continuousAt.preimage_mem_nhds (ball_mem_nhds (G s) hR)
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hn
  refine ⟨min r δ, lt_min hr hδ, fun t ht u hu => ?_⟩
  have ht' := lt_min_iff.mp (mem_ball.mp ht)
  have hu' := lt_min_iff.mp (mem_ball.mp hu)
  let d := @edist X.carrier (intrinsicPseudoMetric X).toEDist
  have he : ENNReal.ofReal (dist (G t) (G u)) = ENNReal.ofReal (c.length * |t - u|) := calc
    _ = edist (G t) (G u) := (edist_dist _ _).symm
    _ = d (X.projection (G t)) (X.projection (G u)) :=
      (hlocal (G t) (hball ht'.2) (G u) (hball hu'.2)).symm
    _ = d (c.periodicExtension t) (c.periodicExtension u) :=
      congrArg₂ d (congrFun hG t) (congrFun hG u)
    _ = _ := hc t u (by simpa only [Real.dist_eq] using ht'.1)
      (by simpa only [Real.dist_eq] using hu'.1)
  simpa only [ENNReal.toReal_ofReal dist_nonneg,
    ENNReal.toReal_ofReal (mul_nonneg c.positive.le (abs_nonneg _))] using
      congrArg ENNReal.toReal he

private theorem reflect_axis (ell t : ℝ) : reflect (lift ell (0, t)) = lift ell (0, t) := by
  apply UpperHalfPlane.ext_re_im
  · rw [(reflect_coordinates _).1, (vertical_coordinates ell t).1, neg_zero]
  · exact (reflect_coordinates _).2

/-- A lift of the actual periodic parametrization is a native image of the
vertical axis, with the original speed and phase. -/
theorem exists_cuff_axis {X : Surface} (c : SimpleGeodesic X) :
    ∃ m : SL(2, ℝ), ∀ t : ℝ, normalMap X c.length m (0, t) = c.periodicExtension t := by
  let F : C(ℝ, X.carrier) := ⟨c.periodicExtension, periodicExtension_continuous c⟩
  obtain ⟨z, hz⟩ := projection_surjective X (F 0)
  obtain ⟨G, ⟨_, hG⟩, _⟩ := (projection_covering X).existsUnique_continuousMap_lifts F 0 z hz
  obtain ⟨e, he⟩ := straight_line c.length c.positive G (lift_locally_straight c G hG)
  obtain ⟨m, hm | hm⟩ := classification e
  · exact ⟨m, fun t => (congrArg X.projection ((hm _).symm.trans (he t).symm)).trans
      (congrFun hG t)⟩
  · exact ⟨m, fun t => (congrArg X.projection
      ((congrArg (nativeSL2 m) (reflect_axis c.length t)).symm.trans
        ((hm _).symm.trans (he t).symm))).trans (congrFun hG t)⟩

/-- Two projected points differ by an actual deck transformation upstairs. -/
theorem exists_deck_of_projection_eq (X : Surface) (z w : ℍ)
    (h : X.projection z = X.projection w) :
    ∃ g : X.group, (g : ℍ ≃ᵢ ℍ) z = w := by
  apply (ambientProjection_eq_iff X.group z w).mp
  apply X.quotient.injective
  simpa only [X.projection_eq] using h

private theorem native_eq_one_of_fixes_axis (ell : ℝ) (hell : 0 < ell)
    (a : SL(2, ℝ)) (ha : ∀ t : ℝ, nativeSL2 a (lift ell (0, t)) = lift ell (0, t)) :
    nativeSL2 a = 1 := by
  have hI : nativeSL2 a UpperHalfPlane.I = UpperHalfPlane.I := by
    simpa only [vertical_zero] using ha 0
  have haxis : lift ell (0, Real.log 2 / ell) = highAnchor := by
    apply UpperHalfPlane.ext_re_im
    · exact (vertical_coordinates _ _).1
    · change (lift ell (0, Real.log 2 / ell)).im = 2
      rw [(vertical_coordinates _ _).2,
        show ell * (Real.log 2 / ell) = Real.log 2 by field_simp [hell.ne'],
        Real.exp_log (by norm_num : (0 : ℝ) < 2)]
  have hH : nativeSL2 a highAnchor = highAnchor := by
    simpa only [haxis] using ha (Real.log 2 / ell)
  rcases two_anchor_rigidity (nativeSL2 a) hI hH with hi | hr
  · exact IsometryEquiv.ext (fun z => hi z)
  · have hf : fermiMap (nativeSL2 a) =
        fun p => inverse 1 (nativeSL2 (1 : SL(2, ℝ)) (reflect (lift 1 p))) := by
      funext p
      change inverse 1 (nativeSL2 a (lift 1 p)) =
        inverse 1 (nativeSL2 (1 : SL(2, ℝ)) (reflect (lift 1 p)))
      rw [hr, map_one] <;> rfl
    have hp := nativeSL2_jacobian_pos a (0, 0)
    rw [hf] at hp
    exact False.elim (not_lt_of_ge (reflected_jacobian_neg (1 : SL(2, ℝ)) (0, 0)).le hp)

private theorem native_deck_shift_of_axis {X : Surface} (g : X.group)
    (ell : ℝ) (hell : 0 < ell) (m : SL(2, ℝ))
    (hshift : ∀ t : ℝ,
      normalLift ell m (0, t + 1) = (g : ℍ ≃ᵢ ℍ) (normalLift ell m (0, t))) :
    ∀ r t : ℝ, normalLift ell m (r, t + 1) = (g : ℍ ≃ᵢ ℍ) (normalLift ell m (r, t)) := by
  obtain ⟨a, ha⟩ := X.orientation g
  let d := nativeSL2 (periodMatrix ell)
  let e := nativeSL2 m
  letI cuffLengthNeZero : NeZero ell := ⟨hell.ne'⟩
  have hstep (r t : ℝ) : lift ell (r, t + 1) = d (lift ell (r, t)) := by
    change _ = nativeSL2 (periodMatrix ell) _
    rw [periodMatrix_native]
    exact lift_add ell r t 1
  have hfix (t : ℝ) :
      nativeSL2 ((periodMatrix ell)⁻¹ * m⁻¹ * a * m) (lift ell (0, t)) =
        lift ell (0, t) := by
    simp only [map_mul, map_inv, ha]
    change d.symm (e.symm ((g : ℍ ≃ᵢ ℍ) (normalLift ell m (0, t)))) = lift ell (0, t)
    rw [← hshift t]
    change d.symm (e.symm (e (lift ell (0, t + 1)))) = _
    rw [e.symm_apply_apply, hstep, d.symm_apply_apply]
  have hgroup : d⁻¹ * e⁻¹ * (g : ℍ ≃ᵢ ℍ) * e = 1 := by
    simpa only [map_mul, map_inv, ha] using
      native_eq_one_of_fixes_axis ell hell _ hfix
  have hcomm : e * d = (g : ℍ ≃ᵢ ℍ) * e := by
    calc
      _ = e * d * (d⁻¹ * e⁻¹ * (g : ℍ ≃ᵢ ℍ) * e) := by rw [hgroup, mul_one]
      _ = _ := by group
  intro r t
  change e (lift ell (r, t + 1)) = (g : ℍ ≃ᵢ ℍ) (e (lift ell (r, t)))
  rw [hstep]
  exact congrArg (fun f : ℍ ≃ᵢ ℍ => f (lift ell (r, t))) hcomm

private theorem cuff_deck_shift {X : Surface} (c : SimpleGeodesic X) (m : SL(2, ℝ))
    (hm : ∀ t : ℝ, normalMap X c.length m (0, t) = c.periodicExtension t) :
    ∃ g : X.group, ∀ r t : ℝ,
      normalLift c.length m (r, t + 1) = (g : ℍ ≃ᵢ ℍ) (normalLift c.length m (r, t)) := by
  let A := fun t : ℝ => normalLift c.length m (0, t)
  have hA : Continuous A :=
    (nativeSL2 m).continuous.comp
      ((lift_continuous c.length).comp (continuous_const.prodMk continuous_id))
  obtain ⟨g, hg⟩ := exists_deck_of_projection_eq X (A 0) (A (0 + 1))
    ((hm 0).trans ((c.periodic 0).symm.trans (hm (0 + 1)).symm))
  have hshift : (fun t : ℝ => A (t + 1)) = fun t => (g : ℍ ≃ᵢ ℍ) (A t) := by
    refine (projection_covering X).eq_of_comp_eq
      (hA.comp (continuous_id.add continuous_const))
      ((g : ℍ ≃ᵢ ℍ).continuous.comp hA) ?_ 0 hg.symm
    funext t
    exact (hm (t + 1)).trans ((c.periodic t).trans
      ((hm t).symm.trans (projection_invariant X g (A t)).symm))
  exact ⟨g, native_deck_shift_of_axis g c.length c.positive m (congrFun hshift)⟩

/-- Deck translation along the actual cuff gives a unit angular period at
every signed radius in the chosen coordinates. -/
theorem cuff_angular_periodic {X : Surface} (c : SimpleGeodesic X) (m : SL(2, ℝ))
    (hm : ∀ t : ℝ, normalMap X c.length m (0, t) = c.periodicExtension t) (r : ℝ) :
    Function.Periodic (fun t => normalMap X c.length m (r, t)) 1 := by
  obtain ⟨g, hg⟩ := cuff_deck_shift c m hm
  intro t
  change X.projection (normalLift c.length m (r, t + 1)) =
    X.projection (normalLift c.length m (r, t))
  rw [hg, projection_invariant]

/-- Simplicity identifies the entire period relation on the actual cuff. -/
theorem cuff_eq_iff_integer {X : Surface} (c : SimpleGeodesic X) (t u : ℝ) :
    c.periodicExtension t = c.periodicExtension u ↔ ∃ k : ℤ, u = t + (k : ℝ) := by
  have h₀ : (0 : ℝ) < 1 := zero_lt_one
  constructor
  · intro he
    let a := toIcoMod h₀ 0 t
    let b := toIcoMod h₀ 0 u
    have ha : a ∈ Ico (0 : ℝ) 1 := toIcoMod_mem_Ico' h₀ t
    have hb : b ∈ Ico (0 : ℝ) 1 := toIcoMod_mem_Ico' h₀ u
    have ht := toIcoMod_add_toIcoDiv_zsmul h₀ (0 : ℝ) t
    have hu := toIcoMod_add_toIcoDiv_zsmul h₀ (0 : ℝ) u
    change a + toIcoDiv h₀ 0 t • (1 : ℝ) = t at ht
    change b + toIcoDiv h₀ 0 u • (1 : ℝ) = u at hu
    have hpa : c.periodicExtension a = c.periodicExtension t :=
      ((c.periodic.zsmul (toIcoDiv h₀ 0 t)) a).symm.trans
        (congrArg c.periodicExtension ht)
    have hpb : c.periodicExtension b = c.periodicExtension u :=
      ((c.periodic.zsmul (toIcoDiv h₀ 0 u)) b).symm.trans
        (congrArg c.periodicExtension hu)
    let av : unitInterval := ⟨a, ha.1, ha.2.le⟩
    let bv : unitInterval := ⟨b, hb.1, hb.2.le⟩
    have hav : av ∈ {v : unitInterval | (v : ℝ) < 1} := ha.2
    have hbv : bv ∈ {v : unitInterval | (v : ℝ) < 1} := hb.2
    have hab : a = b := congrArg (fun v : unitInterval => (v : ℝ))
      (c.simple hav hbv ((c.agrees av).symm.trans
        (hpa.trans (he.trans (hpb.symm.trans (c.agrees bv))))))
    refine ⟨toIcoDiv h₀ 0 u - toIcoDiv h₀ 0 t, ?_⟩
    simp only [zsmul_eq_mul, mul_one] at ht hu
    push_cast
    linarith
  · rintro ⟨k, rfl⟩
    simpa only [zsmul_eq_mul, mul_one] using ((c.periodic.zsmul k) t).symm

/-- The projected axis has exactly the range of the original closed path. -/
theorem cuff_axis_range {X : Surface} (c : SimpleGeodesic X) (m : SL(2, ℝ))
    (hm : ∀ t : ℝ, normalMap X c.length m (0, t) = c.periodicExtension t) :
    range (fun t : ℝ => normalMap X c.length m (0, t)) = range c.path := by
  ext y
  constructor
  · rintro ⟨t, rfl⟩
    obtain ⟨u, hu, he⟩ := c.periodic.exists_mem_Ico₀ (zero_lt_one : (0 : ℝ) < 1) t
    let v : unitInterval := ⟨u, hu.1, hu.2.le⟩
    exact ⟨v, (c.agrees v).symm.trans (he.symm.trans (hm t).symm)⟩
  · rintro ⟨t, rfl⟩
    exact ⟨(t : ℝ), (hm t).trans (c.agrees t)⟩

end Bolza.ThinBalancedCut.CuffGeometry
