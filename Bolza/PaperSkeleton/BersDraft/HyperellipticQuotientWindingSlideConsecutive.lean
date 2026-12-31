/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientWindingSlideAxis
public import Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientWindingSlideRay
public import Bolza.PaperSkeleton.MetricPants.LorentzLineMotion
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientWindingSlideConsecutive

open Set Model Geodesics ClosedGeodesics ClosedGeodesicsLoops Straightening.Carriers
open Straightening.SimpleGeodesics Straightening.Simplicity
open HyperbolicPolygons.Lines MetricPants.LorentzLineMotion
open HyperellipticQuotientCuffAxis HyperellipticQuotientWindingSlideCrossings
open HyperellipticQuotientWindingSlideAxis HyperellipticQuotientWindingSlideRay
open Bolza.ThinBalancedCut.CuffGeometry
open scoped Topology UpperHalfPlane

variable {X : GenusTwo}

private theorem carrier_vertical_image {g : X.val.group} (A : AxisData X.val g) :
    (ThinPartUniformizingAction.nativeSL2 A.matrix).symm '' carrier g = {z : ℍ | z.re = 0} := by
  let e := ThinPartUniformizingAction.nativeSL2 A.matrix
  ext z
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact (mem_axisCarrier_iff A w).mp ((axisCarrier_eq_carrier A).symm ▸ hw)
  · intro hz
    refine ⟨e z, ?_, e.symm_apply_apply z⟩
    rw [← axisCarrier_eq_carrier A, mem_axisCarrier_iff A]
    change (e.symm (e z)).re = 0
    rw [e.symm_apply_apply]
    exact hz

/-- Distinct deck axes can meet in at most one point. -/
theorem carrier_intersection_subsingleton {g c : X.val.group}
    (G : AxisData X.val g) (C : AxisData X.val c)
    (hne : carrier g ≠ carrier c) : (carrier g ∩ carrier c).Subsingleton := by
  obtain ⟨L, hL⟩ := axis_is_lorentz_line G
  let e := (ThinPartUniformizingAction.nativeSL2 C.matrix).symm
  let K := transportLine e L
  have hK : K.carrier = e '' carrier g := by
    rw [transportLine_carrier, hL]
  have hC : e '' carrier c = {z : ℍ | z.re = 0} := carrier_vertical_image C
  intro x hx y hy
  have hxC : (e x).re = 0 := by
    change e x ∈ {z : ℍ | z.re = 0}
    rw [← hC]
    exact mem_image_of_mem e hx.2
  have hyC : (e y).re = 0 := by
    change e y ∈ {z : ℍ | z.re = 0}
    rw [← hC]
    exact mem_image_of_mem e hy.2
  have hxK : e x ∈ K.carrier := hK.symm ▸ mem_image_of_mem e hx.1
  have hyK : e y ∈ K.carrier := hK.symm ▸ mem_image_of_mem e hy.1
  rcases carrier_vertical_or_circle K with ⟨a, ha⟩ | ⟨a, r, _, ha⟩
  · rw [ha] at hxK
    change (e x).re = a at hxK
    have ha₀ : a = 0 := hxK.symm.trans hxC
    have hKa : K.carrier = {z : ℍ | z.re = 0} := by simpa only [ha₀] using ha
    exact (hne ((Set.image_injective.mpr e.injective) (hK.symm.trans (hKa.trans hC.symm)))).elim
  · rw [ha] at hxK hyK
    change ((e x).re - a)^2 + (e x).im^2 = r^2 at hxK
    change ((e y).re - a)^2 + (e y).im^2 = r^2 at hyK
    rw [hxC] at hxK
    rw [hyC] at hyK
    have heq : (e x).im^2 = (e y).im^2 := by linarith only [hxK, hyK]
    exact e.injective (UpperHalfPlane.ext_re_im (hxC.trans hyC.symm)
      ((sq_eq_sq₀ (e x).im_pos.le (e y).im_pos.le).mp heq))

private theorem cuff_preimage (ξ : SimpleGeodesic X.val) {c : X.val.group}
    (C : AxisData X.val c) (hrep : Represents X.val c ξ.path)
    (hlen : ξ.length = translationLength X.val c) (z : ℍ) :
    X.val.projection z ∈ range ξ.path ↔ ∃ k : X.val.group, z ∈ carrier (k * c * k⁻¹) := by
  rw [← range_periodic_cuff ξ, simpleGeodesic_range_eq_projected_carrier ξ C hrep hlen]
  constructor
  · rintro ⟨w, hw, he⟩
    obtain ⟨k, hk⟩ := (projection_eq_iff_deck X.val w z).mp he
    exact ⟨k, (carrier_conj k c).symm ▸ ⟨w, hw, hk⟩⟩
  · rintro ⟨k, hk⟩
    rw [carrier_conj] at hk
    obtain ⟨w, hw, rfl⟩ := hk
    exact ⟨w, hw, (projection_invariant X.val k w).symm⟩

/-- The actual lifted crossing points determine three consecutive cuff
walls. The final wall is the oriented period translate of the first. -/
theorem exists_consecutive_cuff_lifts (ξ γ : SimpleGeodesic X.val)
    (htwo : (range γ.path ∩ range ξ.path).ncard = 2) :
    ∃ (g c : X.val.group) (F : C(ℝ, ℍ)) (s t : ℝ) (i j : X.val.group),
      Represents X.val g γ.path ∧ Represents X.val c ξ.path ∧
      ξ.length = translationLength X.val c ∧
      (∀ u, X.val.projection (F u) = γ.periodicExtension u) ∧
      (∀ u, F u ∈ carrier g) ∧ s < t ∧ t < s + 1 ∧
      F s ∈ carrier (i * c * i⁻¹) ∧ F t ∈ carrier (j * c * j⁻¹) ∧
      F (s + 1) ∈ carrier ((g * i) * c * (g * i)⁻¹) ∧
      carrier (i * c * i⁻¹) ≠ carrier (j * c * j⁻¹) ∧
      carrier (j * c * j⁻¹) ≠ carrier ((g * i) * c * (g * i)⁻¹) ∧
      (∀ u ∈ Ioo s t ∪ Ioo t (s + 1), X.val.projection (F u) ∉ range ξ.path) := by
  obtain ⟨s, t, hs, hst, ht, hphase⟩ := exists_ordered_crossing_parameters ξ γ htwo
  have hts : t < s + 1 := by linarith only [ht, hs]
  obtain ⟨g, F, hg, hF, hper, hcar⟩ := exists_periodic_carrier_development γ
  obtain ⟨c, hc, _, hcRep, hcLen⟩ := simpleGeodesic_class X.val ξ
  have hgne := Straightening.CrosscutLift.nonidentity_of_represents γ.path γ.essential hg
  obtain ⟨G⟩ := axisData_nonempty X.val g hgne
  obtain ⟨C⟩ := axisData_nonempty X.val c hc.1
  have hpre := cuff_preimage ξ C hcRep hcLen
  have hsC : X.val.projection (F s) ∈ range ξ.path := by
    rw [hF, hphase]
    exact Or.inl ⟨0, by simp⟩
  have htC : X.val.projection (F t) ∈ range ξ.path := by
    rw [hF, hphase]
    exact Or.inr ⟨0, by simp⟩
  obtain ⟨i, hi⟩ := (hpre (F s)).mp hsC
  obtain ⟨j, hj⟩ := (hpre (F t)).mp htC
  have hnext : F (s + 1) ∈ carrier ((g * i) * c * (g * i)⁻¹) := by
    rw [hper, show (g * i) * c * (g * i)⁻¹ = g * (i * c * i⁻¹) * g⁻¹ by group,
      carrier_conj]
    exact mem_image_of_mem _ hi
  have hav (u : ℝ) (hu : u ∈ Ioo s t ∪ Ioo t (s + 1)) :
      X.val.projection (F u) ∉ range ξ.path := by
    rw [hF]
    exact crossing_arcs_avoid_separator ξ γ hst hts hphase u hu
  have hneq (k : X.val.group) : carrier g ≠ carrier (k * c * k⁻¹) := by
    intro he
    have hu : (s + t) / 2 ∈ Ioo s t ∪ Ioo t (s + 1) :=
      Or.inl ⟨by linarith only [hst], by linarith only [hst]⟩
    exact (hav _ hu) ((hpre _).mpr ⟨k, he ▸ hcar _⟩)
  have hJne : j * c * j⁻¹ ≠ 1 := by
    intro he
    apply hc.1
    calc
      c = j⁻¹ * (j * c * j⁻¹) * j := by group
      _ = 1 := by rw [he]; simp
  obtain ⟨J⟩ := axisData_nonempty X.val _ hJne
  have hsingle := carrier_intersection_subsingleton G J (hneq j)
  have hphase_ne {u v : ℝ} (h₁ : u < v) (h₂ : v < u + 1) : F u ≠ F v := by
    intro he
    have hproj := congrArg X.val.projection he
    rw [hF, hF] at hproj
    obtain ⟨n, hn⟩ := (cuff_eq_iff_integer γ u v).mp hproj
    have hpos : (0 : ℝ) < (n : ℝ) := by linarith only [h₁, hn]
    have hlt : (n : ℝ) < 1 := by linarith only [h₂, hn]
    have hpos' : 0 < n := by exact_mod_cast hpos
    have hlt' : n < 1 := by exact_mod_cast hlt
    omega
  refine ⟨g, c, F, s, t, i, j, hg, hcRep, hcLen, hF, hcar, hst, hts, hi, hj, hnext, ?_, ?_, hav⟩
  · intro he
    exact hphase_ne hst hts (hsingle ⟨hcar s, he ▸ hi⟩ ⟨hcar t, hj⟩)
  · intro he
    exact hphase_ne hts (show s + 1 < t + 1 by linarith only [hst])
      (hsingle ⟨hcar t, hj⟩ ⟨hcar (s + 1), he.symm ▸ hnext⟩)

end Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientWindingSlideConsecutive
