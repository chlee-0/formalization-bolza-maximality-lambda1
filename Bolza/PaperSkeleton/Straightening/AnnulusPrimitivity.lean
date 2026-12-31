/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.Straightening.AnnulusLift
public import Bolza.PaperSkeleton.Straightening.AnnulusCrosscutCycle
public import Mathlib.Algebra.Group.Int.Units

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.Straightening.AnnulusPrimitivity

open Function Set Metric Model ClosedGeodesics ClosedGeodesicsAxis
open Carriers AxisTranslations CrosscutLift Stabilizer
open AnnulusDiskDilation AnnulusLift AnnulusCrosscutCycle
open scoped UpperHalfPlane Topology

variable {X : Surface} {x : X.carrier} {g h : X.group}

private theorem exists_shifted_crosscut {r : ℝ} (hr : |r| < 1) {A : Path (-1 : ℂ) 1}
    (hA : A.IsCrosscut (ball (0 : ℂ) 1)) :
    ∃ B : Path (-1 : ℂ) 1, B.IsCrosscut (ball (0 : ℂ) 1) ∧
      range B = diskShift r '' range A := by
  have hAclosed (t : unitInterval) : A t ∈ closedBall (0 : ℂ) 1 := by
    have h := hA.range_subset_closure (mem_range_self t)
    simpa only [closure_ball (0 : ℂ) one_ne_zero] using h
  have hc := (diskShift_continuousOn hr).comp_continuous A.continuous hAclosed
  let B : Path (-1 : ℂ) 1 :=
    ⟨⟨diskShift r ∘ A, hc⟩, by change diskShift r (A 0) = -1; rw [A.source, diskShift_neg_one hr],
      by change diskShift r (A 1) = 1; rw [A.target, diskShift_one hr]⟩
  have hBs : B.IsCrosscut (ball (0 : ℂ) 1) := by
    apply Path.isCrosscut_def.mpr
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro s t he
      exact hA.injective ((diskShift_bijOn hr).injOn (hAclosed s) (hAclosed t) he)
    · rw [frontier_ball (0 : ℂ) one_ne_zero]
      exact mem_sphere_zero_iff_norm.mpr (by simp)
    · rw [frontier_ball (0 : ℂ) one_ne_zero]
      exact mem_sphere_zero_iff_norm.mpr (by simp)
    · intro t ht
      exact diskShift_open hr (hA.mapsTo_interior ht)
  exact ⟨B, hBs, range_comp (diskShift r) A⟩

private theorem crosscut_range_split (A : Path (-1 : ℂ) 1)
    (hA : A.IsCrosscut (ball (0 : ℂ) 1)) :
    range A = ({-1, 1} : Set ℂ) ∪ (range A ∩ ball 0 1) := by
  apply Subset.antisymm
  · rintro _ ⟨t, rfl⟩
    rcases eq_endpoints_or_mem_Ioo_of_mem_Icc t.property with ht | ht | ht
    · have he : t = 0 := Subtype.ext ht
      exact Or.inl (by rw [he, A.source]; simp)
    · have he : t = 1 := Subtype.ext ht
      exact Or.inl (by rw [he, A.target]; simp)
    · exact Or.inr ⟨mem_range_self t, hA.mapsTo_interior ht⟩
  · rintro z (hz | hz)
    · simp only [mem_insert_iff, mem_singleton_iff] at hz
      rcases hz with rfl | rfl
      · exact ⟨0, A.source⟩
      · exact ⟨1, A.target⟩
    · exact hz.1

private theorem iterate_rootChart (a : AxisData X h) {r : ℝ}
    (he : ∀ w : ℍ, diskShift r (rootChart a w) = rootChart a ((h : ℍ ≃ᵢ ℍ) w))
    (j : ℕ) (z : ℍ) :
    ((diskShift r)^[j]) (rootChart a z) = rootChart a (((h ^ j : X.group) : ℍ ≃ᵢ ℍ) z) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [iterate_succ_apply', ih, he, pow_succ']
    rfl

private theorem open_traces_disjoint (p : Path x x)
    (hp : InjOn p {t : unitInterval | (t : ℝ) < 1}) (a : AxisData X h) (G : C(ℝ, ℍ))
    (hproj : ∀ t : unitInterval, X.projection (G (t : ℝ)) = p t)
    (hG : ∀ t : ℝ, G (t + 1) = (g : ℍ ≃ᵢ ℍ) (G t))
    (hroot : ∀ j : ℤ, h ≠ g ^ j) {r : ℝ} (hr : |r| < 1)
    (he : ∀ w : ℍ, diskShift r (rootChart a w) = rootChart a ((h : ℍ ≃ᵢ ℍ) w))
    {A B : Path (-1 : ℂ) 1} (hA : A.IsCrosscut (ball (0 : ℂ) 1))
    (htrace : range A ∩ ball (0 : ℂ) 1 = range (rootChart a ∘ G))
    (hB : range B = diskShift r '' range A) :
    Disjoint (range A ∩ ball (0 : ℂ) 1) (range B ∩ ball (0 : ℂ) 1) := by
  apply Set.disjoint_left.mpr
  intro z hz hzb
  obtain ⟨t, ht⟩ := htrace ▸ hz
  have hm : z ∈ diskShift r '' range A := by
    rw [← hB]
    exact hzb.1
  obtain ⟨w, hw, hwz⟩ := hm
  have hw' : w ∈ ({-1, 1} : Set ℂ) ∪ range (rootChart a ∘ G) := by
    rw [← htrace, ← crosscut_range_split A hA]
    exact hw
  rcases hw' with hw' | ⟨s, hs⟩
  · simp only [mem_insert_iff, mem_singleton_iff] at hw'
    rcases hw' with rfl | rfl
    · rw [diskShift_neg_one hr] at hwz
      exact (lt_irrefl (1 : ℝ)) (by simpa [← hwz] using mem_ball_zero_iff.mp hzb.2)
    · rw [diskShift_one hr] at hwz
      exact (lt_irrefl (1 : ℝ)) (by simpa [← hwz] using mem_ball_zero_iff.mp hzb.2)
  · change rootChart a (G s) = w at hs
    change rootChart a (G t) = z at ht
    have hl : (h : ℍ ≃ᵢ ℍ) (G s) = G t :=
      (rootChart_injective a) ((he (G s)).symm.trans
        ((congrArg (diskShift r) hs).trans (hwz.trans ht.symm)))
    obtain ⟨j, hj⟩ := deck_eq_zpow_of_lift_eq p hp G hproj hG h hl
    exact hroot j hj

private theorem returned_trace (a : AxisData X h) (G : C(ℝ, ℍ)) {r : ℝ} (hr : |r| < 1)
    (he : ∀ w : ℍ, diskShift r (rootChart a w) = rootChart a ((h : ℍ ≃ᵢ ℍ) w))
    {n : ℕ} (hG : ∀ t, G (t + 1) = ((h ^ n : X.group) : ℍ ≃ᵢ ℍ) (G t))
    {A : Path (-1 : ℂ) 1} (hA : A.IsCrosscut (ball (0 : ℂ) 1))
    (htrace : range A ∩ ball (0 : ℂ) 1 = range (rootChart a ∘ G)) :
    ((diskShift r)^[n]) '' range A = range A := by
  let f := diskShift r
  let F := rootChart a ∘ G
  have hn (t : ℝ) : (f^[n]) (F t) = F (t + 1) := by
    change (f^[n]) (rootChart a (G t)) = rootChart a (G (t + 1))
    rw [hG]
    exact iterate_rootChart a he n (G t)
  have hf : (f^[n]) '' range F = range F := by
    apply Subset.antisymm
    · rintro _ ⟨_, ⟨t, rfl⟩, rfl⟩
      exact ⟨t + 1, (hn t).symm⟩
    · rintro _ ⟨t, rfl⟩
      exact ⟨F (t - 1), mem_range_self _, (hn (t - 1)).trans (congrArg F (sub_add_cancel t 1))⟩
  have he₀ : (f^[n]) (-1) = -1 := iterate_fixed (diskShift_neg_one hr) n
  have he₁ : (f^[n]) 1 = 1 := iterate_fixed (diskShift_one hr) n
  change (f^[n]) '' range A = range A
  rw [crosscut_range_split A hA, htrace, image_union, hf, image_pair, he₀, he₁] <;> rfl

private theorem deck_zpow_injective (a : AxisData X h) :
    Injective (fun j : ℤ => h ^ j) := by
  intro i j hij
  have he := congrArg (fun k : X.group => (k : ℍ ≃ᵢ ℍ) (axisLift a 0)) hij
  rw [← axisLift_add_int a 0 i, ← axisLift_add_int a 0 j, zero_add, zero_add] at he
  exact_mod_cast axisLift_injective a he

private theorem root_not_power {n : ℕ} (hn : 2 ≤ n) (a : AxisData X h)
    (hpow : g = h ^ n) (j : ℤ) : h ≠ g ^ j := by
  intro he
  have hn' : (2 : ℤ) ≤ (n : ℤ) := by exact_mod_cast hn
  have he' : h ^ (1 : ℤ) = h ^ ((n : ℤ) * j) := by
    rw [zpow_one, zpow_mul, zpow_natCast, ← hpow]
    exact he
  rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp (deck_zpow_injective a he').symm with ⟨hc, _⟩ | ⟨hc, _⟩
  · omega
  · omega

/-- An embedded loop cannot represent a proper positive power of a nonidentity
deck element. The proof is the lift form of the annular index bound. -/
theorem not_represents_proper_power (p : Path x x)
    (hp : InjOn p {t : unitInterval | (t : ℝ) < 1}) (hg : g ≠ 1) (hh : h ≠ 1)
    (hrep : Represents X g p) (n : ℕ) (hn : 2 ≤ n) : g ≠ h ^ n := by
  intro hpw
  obtain ⟨a⟩ := axisData_nonempty X h hh
  obtain ⟨G, hproj, hG⟩ := exists_equivariant_lift p hrep
  have hi := injective_equivariant_lift p hp hg G hproj hG
  have hG' (t : ℝ) : G (t + 1) = ((h ^ n : X.group) : ℍ ≃ᵢ ℍ) (G t) := hpw ▸ hG t
  have hn' : 0 < n := by omega
  obtain ⟨A, hA, htrace⟩ := exists_root_crosscut a hn' G hi hG'
  obtain ⟨r, hr, he⟩ := rootChart_shift a
  obtain ⟨B, hB, hBr⟩ := exists_shifted_crosscut hr hA
  exact no_crosscut_cycle hr A B hA hB hBr.symm hn'
    (returned_trace a G hr he hG' hA htrace)
    (open_traces_disjoint p hp a G hproj hG (root_not_power hn a hpw) hr he hA htrace hBr)

/-- Every deck representative of an essential embedded loop generates its
carrier stabilizer. -/
theorem primitive_of_embedded (p : Path x x)
    (he : ¬ p.Homotopic (Path.refl x))
    (hp : InjOn p {t : unitInterval | (t : ℝ) < 1}) (hrep : Represents X g p) :
    Primitive g := by
  have hg := nonidentity_of_represents p he hrep
  obtain ⟨a⟩ := axisData_nonempty X g hg
  obtain ⟨k, hk, ⟨n, hn, heq⟩, _⟩ := stabilizer_cyclic a
  have hn' : n = 1 := by
    by_contra hne
    have hge : 2 ≤ n := by omega
    exact not_represents_proper_power p hp hg hk.1 hrep n hge heq
  rw [hn', pow_one] at heq
  simpa only [heq] using hk

end Bolza.PaperSkeleton.Straightening.AnnulusPrimitivity
