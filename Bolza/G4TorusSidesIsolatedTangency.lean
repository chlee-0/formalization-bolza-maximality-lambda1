/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.G4TorusSidesOneSidedTraceDisk
public import Bolza.G4TorusSidesNativeCrosscut
public import Bolza.G4TorusSidesSupportedContacts
public import Bolza.G4TorusSidesSupportedHomotopy
import Bolza.G4TorusSidesHalfDiskDetour
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.G4TorusSidesIsolatedTangency

open Set Metric Topology TauCeti PaperSkeleton.Model PaperSkeleton.Geodesics
open PaperSkeleton.ClosedGeodesicsHomotopy
open G4TorusSidesCrosscutRim G4TorusSidesNativeCrosscut
open G4TorusSidesOneSidedTraceDisk G4TorusSidesHalfDiskDetour
open G4TorusSidesSupportedContacts G4TorusSidesSupportedHomotopy

/-- In a straight chart of the moving trace, the fixed trace is on a
closed side of its chord. A normal with positive height specifies the
side into which the moving trace can be pushed. -/
def OneSidedContact {X : Surface} (K L : Set X.carrier) (z : X.carrier) : Prop :=
  ∃ (W : Set X.carrier) (f : W → ℂ) (a b : ℂ) (ℓ : ℂ →L[ℝ] ℝ) (c : ℝ) (n : ℂ),
    IsOpen W ∧ z ∈ W ∧ IsOpenEmbedding f ∧ range f ⊆ ball (0 : ℂ) 1 ∧
    a ∈ Rim ∧ b ∈ Rim ∧ a ≠ b ∧ ℓ a = c ∧ ℓ b = c ∧ 0 < ℓ n ∧
    (∀ w : W, w.val ∈ K ↔ f w ∈ range (Path.segment a b)) ∧
    ∀ w : W, w.val ∈ L → ℓ (f w) ≤ c

private theorem exists_positive_disk_point (ℓ : ℂ →L[ℝ] ℝ) {n : ℂ} (hn : 0 < ℓ n) :
    ∃ m ∈ ball (0 : ℂ) 1, 0 < ℓ m := by
  have hden : 0 < ‖n‖ + 1 := add_pos_of_nonneg_of_pos (norm_nonneg _) zero_lt_one
  let r := 1 / (‖n‖ + 1)
  have hr : 0 < r := div_pos zero_lt_one hden
  refine ⟨r • n, ?_, ?_⟩
  · rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hr.le]
    change (1 / (‖n‖ + 1)) * ‖n‖ < 1
    rw [div_mul_eq_mul_div, one_mul, div_lt_one hden]
    exact lt_add_of_pos_right _ zero_lt_one
  · rw [map_smul, smul_eq_mul]
    exact mul_pos hr hn

private theorem rim_point_ne_center {X : Surface} {A : Set X.carrier}
    (D : Disk ≃ₜ A) (w : Disk) (hw : w.val ∈ Rim) :
    (D w).val ≠ (D ⟨0, mem_closedBall_self zero_le_one⟩).val := by
  intro he
  have hz := congrArg (fun y : Disk => y.val) (D.injective (Subtype.ext he))
  change w.val = 0 at hz
  rw [hz, mem_sphere, dist_self] at hw
  exact zero_ne_one hw

/-- A one-sided contact in a finite intersection can be removed by
itself. Only the straight chart for the moving trace is required. -/
theorem exists_remove_one_sided_contact {X : Surface} {x z : X.carrier}
    (p : Path x x) (ξ : SimpleGeodesic X)
    (hp : InjOn p {t : unitInterval | (t : ℝ) < 1})
    (hz : z ∈ range p ∩ range ξ.path)
    (hfinite : (range p ∩ range ξ.path).Finite)
    (htan : OneSidedContact (range p) (range ξ.path) z) :
    ∃ F : X.carrier ≃ₜ X.carrier,
      FreeHomotopic X p (p.map F.continuous) ∧
      InjOn (p.map F.continuous) {t : unitInterval | (t : ℝ) < 1} ∧
      range (p.map F.continuous) ∩ range ξ.path = (range p ∩ range ξ.path) \ {z} := by
  obtain ⟨W, f, a, b, ℓ, c, n, hW, hzW, hf, hfB, ha, hb, hab, h₀, h₁, hn, htrace, hside⟩ := htan
  let O := ((range p ∩ range ξ.path) \ {z})ᶜ
  have hfO : ((range p ∩ range ξ.path) \ {z}).Finite := hfinite.subset sdiff_subset
  have hO : IsOpen O := hfO.isClosed.isOpen_compl
  have hzO : z ∈ O := fun h => h.2 (mem_singleton z)
  obtain ⟨A, D, a', b', u, hu, hAO, _, hDz, htrace', hℓa, hℓb, hL⟩ :=
    exists_one_sided_trace_disk hW hzW hz.1 hO hzO f hf hfB ha hb hab htrace ℓ c h₀ h₁ hside
  have ha'b' : a' ≠ b' :=
    fun he => zero_ne_one (hu.injective (u.source.trans (he.trans u.target.symm)))
  obtain ⟨_, ha', hb', _⟩ := Path.isCrosscut_def.mp hu
  rw [frontier_ball (0 : ℂ) one_ne_zero] at ha' hb'
  obtain ⟨m, hm, hℓm⟩ := exists_positive_disk_point ℓ hn
  obtain ⟨v, hv, hℓv⟩ := exists_crosscut_on_open_side zero_lt_one ha' hb' ha'b' hm ℓ hℓa hℓb hℓm
  obtain ⟨F, hF, hfix⟩ := exists_supported_crosscut_replacement D u v hu hv
  have hzA : z ∈ A := by
    rw [← hDz]
    exact (D ⟨0, mem_closedBall_self zero_le_one⟩).property
  have hcontact (w : X.carrier) (hw : w ∈ range p ∩ range ξ.path) (hwA : w ∈ A) :
      w = z := by
    by_contra hne
    exact hAO hwA ⟨hw, fun he => hne (mem_singleton_iff.mp he)⟩
  have hrim (w : Disk) (hw : w.val ∈ Rim) (hwP : (D w).val ∈ range p) :
      (D w).val ∉ range ξ.path := by
    intro hwL
    exact rim_point_ne_center D w hw
      ((hcontact (D w).val ⟨hwP, hwL⟩ (D w).property).trans hDz.symm)
  have hclear : Disjoint (F '' (range p ∩ A)) (range ξ.path) := by
    apply disjoint_left.mpr
    rintro _ ⟨w, hw, rfl⟩ hwL
    have hwP := hw.1
    rw [htrace'] at hw
    obtain ⟨t, ht⟩ := hw
    let vD : Disk := ⟨v t, cut_subset_disk hv (mem_range_self t)⟩
    let uD : Disk := ⟨u t, cut_subset_disk hu (mem_range_self t)⟩
    have he : F w = (D vD).val := (congrArg F ht).symm.trans (hF t)
    have hvL : (D vD).val ∈ range ξ.path := by
      rw [← he]
      exact hwL
    have hvP (heq : v t = u t) : (D vD).val ∈ range p := by
      have hDuv : vD = uD := Subtype.ext heq
      rw [hDuv, show (D uD).val = w from ht]
      exact hwP
    by_cases ht₀ : t = 0
    · exact hrim vD (by change v t ∈ Rim; rwa [ht₀, v.source])
        (hvP (by rw [ht₀, v.source, u.source])) hvL
    by_cases ht₁ : t = 1
    · exact hrim vD (by change v t ∈ Rim; rwa [ht₁, v.target])
        (hvP (by rw [ht₁, v.target, u.target])) hvL
    have htI : t ∈ Ioo (0 : unitInterval) 1 :=
      ⟨lt_of_le_of_ne t.property.1 (fun h => ht₀ h.symm), lt_of_le_of_ne t.property.2 ht₁⟩
    exact (not_le_of_gt (hℓv t htI)) (hL vD hvL)
  refine ⟨F, freeHomotopic_of_disk_support D F hfix p, ?_, ?_⟩
  · intro s hs t ht he
    change F (p s) = F (p t) at he
    exact hp hs ht (F.injective he)
  · rw [show range (p.map F.continuous) = F '' range p from range_comp F p,
      intersection_after_local_move F hfix hclear]
    ext w
    constructor
    · rintro ⟨hw, hwA⟩
      refine ⟨hw, fun hwz => hwA ?_⟩
      rw [mem_singleton_iff.mp hwz]
      exact hzA
    · rintro ⟨hw, hwz⟩
      exact ⟨hw, fun hwA => hwz (mem_singleton_iff.mpr (hcontact w hw hwA))⟩

end Bolza.G4TorusSidesIsolatedTangency
