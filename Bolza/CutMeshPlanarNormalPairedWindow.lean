/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.CutMeshPlanarNormalWindowExtension
public import Bolza.CutMeshPlanarNormalLevelWindow
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.CutMeshPlanarNormalPairedWindow

open Set Topology
open CutMeshPlanarNormalWindowExtension CutMeshPlanarNormalLevelWindow

private theorem increasing_level_range {r : ℝ} (hr : 0 < r) (u : LevelInterval r → unitInterval)
    (hc : Continuous u) (hm : StrictMono u) :
    let hle : -r ≤ r := (neg_nonpos.mpr hr.le).trans hr.le
    let a := (u ⟨-r, le_rfl, hle⟩).val
    let b := (u ⟨r, hle, le_rfl⟩).val
    ∃ H : LevelInterval r ≃ₜ ↥(Icc a b), StrictMono H ∧ ∀ t, (H t).val = (u t).val := by
  have hle : -r ≤ r := (neg_nonpos.mpr hr.le).trans hr.le
  let x₀ : LevelInterval r := ⟨-r, le_rfl, hle⟩
  let x₁ : LevelInterval r := ⟨r, hle, le_rfl⟩
  let f (x : LevelInterval r) := (u x).val
  let a := f x₀
  let b := f x₁
  have hf : Continuous f := continuous_subtypeVal.comp hc
  have hi : StrictMono f := hm
  let F (t : LevelInterval r) : ↥(Icc a b) :=
    ⟨f t, hi.monotone (show x₀ ≤ t from t.property.1), hi.monotone (show t ≤ x₁ from t.property.2)⟩
  letI levelsConnected : PreconnectedSpace (LevelInterval r) :=
    isPreconnected_iff_preconnectedSpace.mp (isPreconnected_Icc : IsPreconnected (Icc (-r) r))
  letI levelsCompact : CompactSpace (LevelInterval r) := isCompact_iff_compactSpace.mp isCompact_Icc
  have hFs : Function.Surjective F := by
    intro z
    have hz : z.val ∈ range f :=
      (isPreconnected_range hf).ordConnected.out (mem_range_self x₀) (mem_range_self x₁) z.property
    obtain ⟨t, ht⟩ := hz
    exact ⟨t, Subtype.ext ht⟩
  have hFm : StrictMono F := hi
  let H := Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective F ⟨hFm.injective, hFs⟩)
    (hf.subtype_mk _)
  exact ⟨H, hFm, fun _ => rfl⟩

private theorem extend_increasing_window {r : ℝ} (hr : 0 < r)
    (u : LevelInterval r → unitInterval) (huC : Continuous u) (huM : StrictMono u)
    (hu : ∀ t, 0 < (u t).val ∧ (u t).val < 1)
    (e : LevelInterval r ≃ₜ QuarterWindow) (heM : StrictMono e) :
    ∃ g : unitInterval ≃ₜ unitInterval, g 0 = 0 ∧ g 1 = 1 ∧
      ∀ t, (g (u t)).val = (e t).val := by
  have hle : -r ≤ r := (neg_nonpos.mpr hr.le).trans hr.le
  let x₀ : LevelInterval r := ⟨-r, le_rfl, hle⟩
  let x₁ : LevelInterval r := ⟨r, hle, le_rfl⟩
  let a := (u x₀).val
  let b := (u x₁).val
  have hab : a < b := huM (show x₀ < x₁ from (neg_lt_zero.mpr hr).trans hr)
  obtain ⟨H, hHM, hH⟩ := increasing_level_range hr u huC huM
  let f (x : ↥(Icc a b)) : ℝ := (e (H.symm x)).val
  have hf : Continuous f := continuous_subtypeVal.comp (e.continuous.comp H.symm.continuous)
  have hfm : StrictMono f := by
    intro x y hxy
    have huv : H.symm x < H.symm y := by
      by_contra! h
      have hn := hHM.monotone h
      rw [H.apply_symm_apply, H.apply_symm_apply] at hn
      exact hxy.not_ge hn
    exact heM huv
  have hf₀ (x : ↥(Icc a b)) : 0 < f x :=
    (show (0 : ℝ) < 1 / 4 by norm_num).trans_le (e (H.symm x)).property.1
  have hf₁ (x : ↥(Icc a b)) : f x < 1 :=
    (e (H.symm x)).property.2.trans_lt (by norm_num)
  obtain ⟨g, hg₀, hg₁, hg⟩ :=
    exists_unitInterval_extension (hu x₀).1 hab (hu x₁).2 f hf hfm (hf₀ _) (hf₁ _)
  refine ⟨g, hg₀, hg₁, fun t => ?_⟩
  have he : (⟨(H t).val, (hu x₀).1.le.trans (H t).property.1,
      (H t).property.2.trans (hu x₁).2.le⟩ : unitInterval) = u t := Subtype.ext (hH t)
  rw [← he, hg]
  change (e (H.symm (H t))).val = (e t).val
  rw [H.symm_apply_apply]

/-- Match both original slot windows to one transverse parameter and
extend both matches over the full slots with fixed ends. -/
theorem exists_paired_window_extension {r : ℝ} (hr : 0 < r) (u v : LevelInterval r → unitInterval)
    (huC : Continuous u) (hvC : Continuous v)
    (horient : (StrictMono u ∧ StrictMono v) ∨ (StrictAnti u ∧ StrictAnti v))
    (hinside : ∀ t, u t ≠ 0 ∧ u t ≠ 1 ∧ v t ≠ 0 ∧ v t ≠ 1) :
    ∃ e : LevelInterval r ≃ₜ QuarterWindow, (e (levelZero hr)).val = 1 / 2 ∧
      ∃ g h : unitInterval ≃ₜ unitInterval,
        g 0 = 0 ∧ g 1 = 1 ∧ h 0 = 0 ∧ h 1 = 1 ∧
          ∀ t, (g (u t)).val = (e t).val ∧ (h (v t)).val = (e t).val := by
  have hval (z : unitInterval) (hz₀ : z ≠ 0) (hz₁ : z ≠ 1) : 0 < z.val ∧ z.val < 1 :=
    ⟨lt_of_le_of_ne z.property.1 (fun h => hz₀ (Subtype.ext h.symm)),
      lt_of_le_of_ne z.property.2 (fun h => hz₁ (Subtype.ext h))⟩
  have hu (t : LevelInterval r) := hval (u t) (hinside t).1 (hinside t).2.1
  have hv (t : LevelInterval r) := hval (v t) (hinside t).2.2.1 (hinside t).2.2.2
  obtain ⟨e, heM, he₀⟩ := exists_level_window hr
  rcases horient with ⟨huM, hvM⟩ | ⟨huM, hvM⟩
  · obtain ⟨g, hg₀, hg₁, hg⟩ := extend_increasing_window hr u huC huM hu e heM
    obtain ⟨h, hh₀, hh₁, hh⟩ := extend_increasing_window hr v hvC hvM hv e heM
    exact ⟨e, he₀, g, h, hg₀, hg₁, hh₀, hh₁, fun t => ⟨hg t, hh t⟩⟩
  · let R := reflectLevel r
    have huR : StrictMono (u ∘ R) := fun _ _ ht => huM (reflectLevel_strictAnti r ht)
    have hvR : StrictMono (v ∘ R) := fun _ _ ht => hvM (reflectLevel_strictAnti r ht)
    obtain ⟨g, hg₀, hg₁, hg⟩ := extend_increasing_window hr (u ∘ R) (huC.comp R.continuous)
      huR (fun t => hu (R t)) e heM
    obtain ⟨h, hh₀, hh₁, hh⟩ := extend_increasing_window hr (v ∘ R) (hvC.comp R.continuous)
      hvR (fun t => hv (R t)) e heM
    have hzero : ((R.trans e) (levelZero hr)).val = 1 / 2 := by
      change (e (reflectLevel r (levelZero hr))).val = 1 / 2
      rwa [reflectLevel_zero hr]
    refine ⟨R.trans e, hzero, g, h, hg₀, hg₁, hh₀, hh₁, fun t => ?_⟩
    have hgt := hg (R t)
    have hht := hh (R t)
    change (g (u (R (R t)))).val = _ at hgt
    change (h (v (R (R t)))).val = _ at hht
    have hRt : R (R t) = t := reflectLevel_involutive r t
    rw [hRt] at hgt hht
    exact ⟨hgt, hht⟩

end Bolza.CutMeshPlanarNormalPairedWindow
