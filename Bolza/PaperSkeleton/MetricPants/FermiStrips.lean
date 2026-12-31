/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.MetricPants.CuffLifts
public import Bolza.PaperSkeleton.MetricPants.AxisSeparation
public import Bolza.ThinPartHyperbolicDistance
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.MetricPants.FermiStrips

open Topology Set Model Theta ClosedGeodesics ClosedGeodesicsAxis
open Straightening.Carriers Straightening.AxisTranslations Straightening.Simplicity
open ClosedGeodesicsLoops MetricPants.CuffLifts MetricPants.AxisSeparation
open ThinPartUniformizingAction ThinPartFermiQuotient
open scoped UpperHalfPlane

variable {X : Surface} {g : X.group}

/-- Fermi coordinates in the supplied cover, with angular period one. -/
def chart (a : AxisData X g) : ThinPartFermi.Plane ≃ₜ ℍ :=
  (ThinPartFermi.homeomorph _ a.positive.ne').trans (nativeSL2 a.matrix).toHomeomorph

theorem chart_axis (a : AxisData X g) (t : ℝ) : chart a (0, t) = axisLift a t := rfl

theorem chart_carrier (a : AxisData X g) (q : ThinPartFermi.Plane) :
    chart a q ∈ carrier g ↔ q.1 = 0 := by
  rw [← axisCarrier_eq_carrier a]
  constructor
  · rintro ⟨t, ht⟩
    exact (congrArg Prod.fst ((chart a).injective ((chart_axis a t).trans ht))).symm
  · intro h
    exact ⟨q.2, (chart_axis a q.2).symm.trans (congrArg (chart a) (Prod.ext h.symm rfl))⟩

private theorem chart_add_one (a : AxisData X g) (r t : ℝ) :
    chart a (r, t + 1) = (g : ℍ ≃ᵢ ℍ) (chart a (r, t)) := by
  letI : NeZero (translationLength X g) := ⟨a.positive.ne'⟩
  let e := nativeSL2 a.matrix
  have he : e * nativeSL2 (periodMatrix (translationLength X g)) = (g : ℍ ≃ᵢ ℍ) * e := by
    calc
      _ = e * (e⁻¹ * (g : ℍ ≃ᵢ ℍ) * e) := congrArg (fun f => e * f) a.conjugacy.symm
      _ = _ := by group
  have hf := congrArg (fun f : ℍ ≃ᵢ ℍ => f (ThinPartFermi.lift (translationLength X g) (r, t))) he
  change e (nativeSL2 (periodMatrix (translationLength X g))
    (ThinPartFermi.lift (translationLength X g) (r, t))) = (g : ℍ ≃ᵢ ℍ) (chart a (r, t)) at hf
  rw [periodMatrix_native] at hf
  exact (congrArg e (lift_add (translationLength X g) r t 1)).trans hf

theorem chart_add_int (a : AxisData X g) (r t : ℝ) (n : ℤ) :
    chart a (r, t + (n : ℝ)) = ((g ^ n : X.group) : ℍ ≃ᵢ ℍ) (chart a (r, t)) := by
  induction n using Int.induction_on with
  | zero => simp
  | succ n ih =>
      have he : g ^ ((n : ℤ) + 1) = g * g ^ (n : ℤ) := by
        rw [add_comm (n : ℤ) 1, zpow_add, zpow_one]
      rw [Int.cast_add, Int.cast_one, ← add_assoc, chart_add_one, ih, he]
      rfl
  | pred n ih =>
      apply (g : ℍ ≃ᵢ ℍ).injective
      have he : g ^ (-(n : ℤ) - 1) = g⁻¹ * g ^ (-(n : ℤ)) := by
        rw [sub_eq_add_neg, add_comm (-(n : ℤ)) (-1), zpow_add, zpow_neg_one]
      rw [Int.cast_sub, Int.cast_one, ← add_sub_assoc, ← chart_add_one, sub_add_cancel, ih, he]
      change _ = ((g * (g⁻¹ * g ^ (-(n : ℤ))) : X.group) : ℍ ≃ᵢ ℍ) (chart a (r, t))
      rw [← mul_assoc, mul_inv_cancel, one_mul]

theorem radial_distance (a : AxisData X g) (r t : ℝ) :
    dist (chart a (r, t)) (chart a (0, t)) = |r| := by
  let e := nativeSL2 a.matrix
  change dist (e (ThinPartFermi.lift (translationLength X g) (r, t)))
    (e (ThinPartFermi.lift (translationLength X g) (0, t))) = _
  have h (s : ℝ) :
      ThinPartFermi.lift (translationLength X g) (s, t) =
        ThinPartFermi.lift 1 (s, translationLength X g * t) := by
    apply UpperHalfPlane.ext_re_im
    · simp only [ThinPartFermi.lift_re, ThinPartFermi.x, ThinPartFermi.scale, one_mul]
    · simp only [ThinPartFermi.lift_im, ThinPartFermi.y, ThinPartFermi.scale, one_mul]
  rw [e.dist_eq, h r, h 0, ThinPartHyperbolicDistance.radial_dist, sub_zero]

variable {Y : GenusTwo} {l : Lengths} {D : PantsDecomposition Y l}

/-- A width valid for every lift of the specified cuff system. -/
theorem common_separation (G : Generators D) (a : ∀ i, AxisData Y.val (G.element i)) :
    ∃ ε > 0, ∀ i j (k m : Y.val.group),
      carrier (k * G.element i * k⁻¹) ≠ carrier (m * G.element j * m⁻¹) →
      ∀ z ∈ carrier (k * G.element i * k⁻¹),
        ∀ w ∈ carrier (m * G.element j * m⁻¹), ε ≤ dist z w := by
  classical
  choose R hR hsep using fun (i j : Fin 3) =>
    @separated_translates Y.val (G.element i) (G.element j) (a i)
  let ε := Finset.univ.inf' (Finset.univ_nonempty (α := Fin 3 × Fin 3))
    (fun ij => R ij.1 ij.2)
  have hε : 0 < ε := (Finset.lt_inf'_iff _).mpr fun ij _ => hR ij.1 ij.2
  refine ⟨ε, hε, ?_⟩
  intro i j k m hne z hz w hw
  let n := k⁻¹ * m
  have hleft : k⁻¹ * (k * G.element i * k⁻¹) * (k⁻¹)⁻¹ = G.element i := by group
  have hright : k⁻¹ * (m * G.element j * m⁻¹) * (k⁻¹)⁻¹ = n * G.element j * n⁻¹ := by
    dsimp [n]
    group
  let f : ℍ ≃ᵢ ℍ := (k⁻¹ : Y.val.group)
  have hL : f '' carrier (k * G.element i * k⁻¹) = carrier (G.element i) :=
    (carrier_conj _ _).symm.trans (congrArg carrier hleft)
  have hR' : f '' carrier (m * G.element j * m⁻¹) = carrier (n * G.element j * n⁻¹) :=
    (carrier_conj _ _).symm.trans (congrArg carrier hright)
  have hd := (Set.disjoint_image_iff f.injective).mpr (disjoint_lifts G i j k m hne)
  rw [hL, hR'] at hd
  have hz' : f z ∈ carrier (G.element i) := hL ▸ mem_image_of_mem f hz
  have hw' : f w ∈ carrier (n * G.element j * n⁻¹) := hR' ▸ mem_image_of_mem f hw
  have hh := hsep i j n hd _ hz' _ hw'
  rw [f.dist_eq] at hh
  exact (Finset.inf'_le _ (Finset.mem_univ (i, j))).trans hh

/-- Pairing an open Fermi half-strip with its ambient cuff label. -/
def half (a : AxisData X g) (r : ℝ) (s : Bool) : Set ℍ :=
  chart a '' ((if s then Ioo 0 r else Ioo (-r) 0) ×ˢ (univ : Set ℝ))

theorem half_open (a : AxisData X g) (r : ℝ) (s : Bool) :
    IsOpen (half a r s) := by
  cases s <;> exact (chart a).isOpenMap _ (isOpen_Ioo.prod isOpen_univ)

theorem half_connected (a : AxisData X g) {r : ℝ} (hr : 0 < r) (s : Bool) :
    IsConnected (half a r s) := by
  cases s
  · exact ((isConnected_Ioo (neg_lt_zero.mpr hr)).prod isConnected_univ).image
      (chart a) (chart a).continuous.continuousOn
  · exact ((isConnected_Ioo hr).prod isConnected_univ).image
      (chart a) (chart a).continuous.continuousOn

theorem carrier_subset_closure_half (a : AxisData X g) {r : ℝ} (hr : 0 < r) (s : Bool) :
    carrier g ⊆ closure (half a r s) := by
  rw [← axisCarrier_eq_carrier a]
  rintro _ ⟨t, rfl⟩
  rw [← chart_axis]
  unfold half
  refine image_closure_subset_closure_image (chart a).continuous (mem_image_of_mem _ ?_)
  rw [closure_prod_eq, closure_univ]
  cases s
  · change (0, t) ∈ closure (Ioo (-r) 0) ×ˢ (univ : Set ℝ)
    rw [closure_Ioo (neg_lt_zero.mpr hr).ne]
    exact ⟨⟨(neg_lt_zero.mpr hr).le, le_rfl⟩, mem_univ _⟩
  · change (0, t) ∈ closure (Ioo 0 r) ×ˢ (univ : Set ℝ)
    rw [closure_Ioo hr.ne]
    exact ⟨⟨le_rfl, hr.le⟩, mem_univ _⟩

end Bolza.PaperSkeleton.MetricPants.FermiStrips
