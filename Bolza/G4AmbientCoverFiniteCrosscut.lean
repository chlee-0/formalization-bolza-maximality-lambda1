/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.G4AmbientCoverCapFiniteLocal
public import Bolza.G4AmbientCoverCapFiniteComponent
public import Bolza.G4TorusSidesCrosscutRim
import all Bolza.G4TorusSidesCrosscutTrim
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.G4AmbientCoverFiniteCrosscut

open Set Metric Topology TauCeti PaperSkeleton.Model
open G4TorusSidesCrosscutRim
open G4TorusSidesCrosscutTrim (subpath_injective)
open G4AmbientCoverCapJoin (exists_simple_join)
open G4AmbientCoverCapFiniteLocal (exists_local_endpoint_connector)
open G4AmbientCoverCapFiniteComponent (exists_finite_contact_cap)

private theorem trim_clear_ends {U : Set unitInterval} (hU : IsOpen U)
    (h₀ : (0 : unitInterval) ∈ U) (h₁ : (1 : unitInterval) ∈ U) :
    ∃ s t : unitInterval, 0 < s ∧ s < t ∧ t < 1 ∧ Icc 0 s ⊆ U ∧ Icc t 1 ⊆ U := by
  obtain ⟨δ₀, hp₀, hb₀⟩ := Metric.isOpen_iff.mp hU 0 h₀
  obtain ⟨δ₁, hp₁, hb₁⟩ := Metric.isOpen_iff.mp hU 1 h₁
  let ε := min (1 / 4 : ℝ) (min (δ₀ / 2) (δ₁ / 2))
  have he : 0 < ε := lt_min (by norm_num) (lt_min (by linarith) (by linarith))
  have he' : ε ≤ 1 / 4 := min_le_left _ _
  have hδ₀ : ε < δ₀ := (min_le_right _ _).trans_lt
    ((min_le_left _ _).trans_lt (by linarith))
  have hδ₁ : ε < δ₁ := (min_le_right _ _).trans_lt
    ((min_le_right _ _).trans_lt (by linarith))
  let s : unitInterval := ⟨ε, he.le, by linarith⟩
  let t : unitInterval := ⟨1 - ε, by linarith, by linarith⟩
  refine ⟨s, t, he, show ε < 1 - ε by linarith, show 1 - ε < 1 by linarith, ?_, ?_⟩
  · intro v hv
    apply hb₀
    apply mem_ball.mpr
    change |v.val - 0| < δ₀
    rw [sub_zero, abs_of_nonneg v.property.1]
    exact (show v.val ≤ ε from hv.2).trans_lt hδ₀
  · intro v hv
    apply hb₁
    apply mem_ball.mpr
    change |v.val - 1| < δ₁
    rw [abs_of_nonpos (sub_nonpos.mpr v.property.2)]
    have h : 1 - ε ≤ v.val := hv.1
    linarith

private theorem crosscut_of_guarded_range {a b : ℂ} (u w : Path a b)
    (hu : u.IsCrosscut (ball (0 : ℂ) 1)) (hwi : Function.Injective w)
    (hw : range w ⊆ range u ∪ ball (0 : ℂ) 1) :
    w.IsCrosscut (ball (0 : ℂ) 1) := by
  obtain ⟨_, ha, hb, _⟩ := Path.isCrosscut_def.mp hu
  refine Path.isCrosscut_def.mpr ⟨hwi, ha, hb, ?_⟩
  intro j hj
  rcases hw (mem_range_self j) with ⟨k, hk⟩ | h
  · rw [← hk]
    apply hu.mapsTo_interior
    refine ⟨lt_of_le_of_ne (show (0 : unitInterval) ≤ k from k.property.1) ?_,
      lt_of_le_of_ne (show k ≤ (1 : unitInterval) from k.property.2) ?_⟩
    · intro h
      exact hj.1.ne (hwi (w.source.trans ((u.source.symm.trans
        (congrArg u h)).trans hk)))
    · intro h
      exact hj.2.ne (hwi (hk.symm.trans ((congrArg u h).trans (u.target.trans w.target.symm))))
  · exact h

/-- Keep the two rim points of the moving crosscut. Its replacement
can be chosen with finite contact with the full fixed trace in the chart. -/
theorem exists_finite_contact_crosscut {X : Surface} {x : X.carrier}
    (p : Path x x) (hp : InjOn p {t : unitInterval | (t : ℝ) < 1})
    {O : Set ℂ} (hO : IsOpen O) (F : O → X.carrier) (hF : IsOpenEmbedding F)
    (hD : Disk ⊆ O) {a b : ℂ} (u : Path a b)
    (hu : u.IsCrosscut (ball (0 : ℂ) 1))
    (ha : F ⟨u 0, hD (cut_subset_disk hu (mem_range_self 0))⟩ ∉ range p)
    (hb : F ⟨u 1, hD (cut_subset_disk hu (mem_range_self 1))⟩ ∉ range p) :
    ∃ w : Path a b, w.IsCrosscut (ball (0 : ℂ) 1) ∧
      (range w ∩ ((Subtype.val : O → ℂ) '' (F ⁻¹' range p))).Finite := by
  let M := (Subtype.val : O → ℂ) '' (F ⁻¹' range p)
  let d (j : unitInterval) : O := ⟨u j, hD (cut_subset_disk hu (mem_range_self j))⟩
  let T := (F ∘ d) ⁻¹' (range p)ᶜ
  have hTc : Continuous (F ∘ d) := hF.continuous.comp (u.continuous.subtype_mk _)
  have hT : IsOpen T := (isCompact_range p.continuous).isClosed.isOpen_compl.preimage hTc
  obtain ⟨s, t, hs, hst, ht, hsT, htT⟩ :=
    trim_clear_ends hT (show (0 : unitInterval) ∈ T from ha) (show (1 : unitInterval) ∈ T from hb)
  have hsB := hu.mapsTo_interior (show s ∈ Ioo (0 : unitInterval) 1 from ⟨hs, hst.trans ht⟩)
  have htB := hu.mapsTo_interior (show t ∈ Ioo (0 : unitInterval) 1 from ⟨hs.trans hst, ht⟩)
  have hneq : u s ≠ u t := fun h => hst.ne (hu.injective h)
  obtain ⟨E, v, hE, hvi, hvB, he⟩ := exists_finite_contact_cap
    (M := M) (convex_ball (0 : ℂ) 1).isPreconnected
    (fun _ hz => exists_local_endpoint_connector p hp hO F hF isOpen_ball
      (ball_subset_closedBall.trans hD) hz) hsB htB hneq
  let l : Path a (u s) := (u.subpath 0 s).cast u.source.symm rfl
  let r : Path (u t) b := (u.subpath t 1).cast rfl u.target.symm
  have hl : range l = u '' Icc 0 s := Path.range_subpath_of_le u 0 s hs.le
  have hr : range r = u '' Icc t 1 := Path.range_subpath_of_le u t 1 ht.le
  have ha' : a ≠ u t := fun h => (hs.trans hst).ne (hu.injective (u.source.trans h))
  have hab : a ≠ b := fun h => zero_ne_one (hu.injective (u.source.trans (h.trans u.target.symm)))
  obtain ⟨m, hmi, hm⟩ := exists_simple_join l v (subpath_injective u hu.injective hs) hvi ha'
  obtain ⟨w, hwi, hw⟩ := exists_simple_join m r hmi (subpath_injective u hu.injective ht) hab
  have huM (j : unitInterval) (hj : j ∈ T) : u j ∉ M := by
    rintro ⟨y, hy, hval⟩
    have hy' : y = d j := Subtype.ext hval
    change F (d j) ∉ range p at hj
    change F y ∈ range p at hy
    rw [hy'] at hy
    exact hj hy
  have hlM : range l ⊆ Mᶜ := by
    rw [hl]
    rintro _ ⟨j, hj, rfl⟩
    exact huM j (hsT hj)
  have hrM : range r ⊆ Mᶜ := by
    rw [hr]
    rintro _ ⟨j, hj, rfl⟩
    exact huM j (htT hj)
  have hlu : range l ⊆ range u := by
    rw [hl]
    exact image_subset_range _ _
  have hru : range r ⊆ range u := by
    rw [hr]
    exact image_subset_range _ _
  have hm' : range m ⊆ range u ∪ ball (0 : ℂ) 1 :=
    hm.trans (union_subset (hlu.trans subset_union_left) (hvB.trans subset_union_right))
  have hw' : range w ⊆ range u ∪ ball (0 : ℂ) 1 :=
    hw.trans (union_subset hm' (hru.trans subset_union_left))
  refine ⟨w, crosscut_of_guarded_range u w hu hwi hw', hE.subset ?_⟩
  intro z hz
  rw [he]
  refine ⟨?_, hz.2⟩
  rcases hw hz.1 with hmz | hrz
  · rcases hm hmz with hlz | hvz
    · exact (hlM hlz hz.2).elim
    · exact hvz
  · exact (hrM hrz hz.2).elim

end Bolza.G4AmbientCoverFiniteCrosscut
