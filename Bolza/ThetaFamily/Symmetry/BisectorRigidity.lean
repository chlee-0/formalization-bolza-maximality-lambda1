/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThinPartNativeHalfspaces
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

namespace Bolza.ThetaFamily.Symmetry.BisectorRigidity

open scoped UpperHalfPlane
open Set Topology Metric
open ThinPartNativeHalfspaces (bisector_vertical bisector_circle)

private theorem open_has_vertical_horizontal {U : Set ℍ} (hU : IsOpen U) {p : ℍ} (hp : p ∈ U) :
    (∃ q ∈ U, q.re = p.re ∧ p.im < q.im) ∧
    (∃ q ∈ U, q.im = p.im ∧ p.re < q.re) := by
  let c : ℍ → ℝ × ℝ := fun z => Complex.equivRealProdCLM (z : ℂ)
  have hc : IsOpenEmbedding c :=
    Complex.equivRealProdCLM.toHomeomorph.isOpenEmbedding.comp UpperHalfPlane.isOpenEmbedding_coe
  obtain ⟨δ, hδ, hsub⟩ := Metric.isOpen_iff.mp (hc.isOpenMap U hU) (c p) ⟨p, hp, rfl⟩
  have hd : 0 < δ / 2 := half_pos hδ
  constructor
  · have hv : (p.re, p.im + δ / 2) ∈ c '' U := hsub (by
      change max (dist p.re p.re) (dist (p.im + δ / 2) p.im) < δ
      rw [dist_self, Real.dist_eq, show p.im + δ / 2 - p.im = δ / 2 by ring,
        abs_of_pos hd, max_eq_right hd.le]
      linarith)
    obtain ⟨q, hq, he⟩ := hv
    have hre : q.re = p.re := congrArg Prod.fst he
    have him : q.im = p.im + δ / 2 := congrArg Prod.snd he
    exact ⟨q, hq, hre, by linarith⟩
  · have hh : (p.re + δ / 2, p.im) ∈ c '' U := hsub (by
      change max (dist (p.re + δ / 2) p.re) (dist p.im p.im) < δ
      rw [dist_self, Real.dist_eq, show p.re + δ / 2 - p.re = δ / 2 by ring,
        abs_of_pos hd, max_eq_left hd.le]
      linarith)
    obtain ⟨q, hq, he⟩ := hh
    have hre : q.re = p.re + δ / 2 := congrArg Prod.fst he
    have him : q.im = p.im := congrArg Prod.snd he
    exact ⟨q, hq, him, by linarith⟩

/-- Distance to every point of a nonempty open set determines an actual
upper-half-plane point. -/
theorem eq_of_dist_eq_on_open {U : Set ℍ} (hU : IsOpen U) (hne : U.Nonempty)
    {x y : ℍ} (hd : ∀ z ∈ U, dist z x = dist z y) : x = y := by
  obtain ⟨p, hp⟩ := hne
  obtain ⟨⟨q, hq, hqre, hqim⟩, ⟨r, hr, _, hrre⟩⟩ := open_has_vertical_horizontal hU hp
  have him : y.im = x.im := by
    by_contra hn
    have h₁ := (bisector_circle p x y hn).mp (hd p hp)
    have h₂ := (bisector_circle q x y hn).mp (hd q hq)
    rw [hqre] at h₂
    nlinarith only [h₁, h₂, mul_pos (sub_pos.mpr hqim) (add_pos q.im_pos p.im_pos)]
  have hre : y.re = x.re := by
    by_contra hn
    have h₁ := (bisector_vertical p x y him hn).mp (hd p hp)
    have h₂ := (bisector_vertical r x y him hn).mp (hd r hr)
    linarith only [h₁, h₂, hrre]
  exact UpperHalfPlane.ext (Complex.ext hre.symm him.symm)

end Bolza.ThetaFamily.Symmetry.BisectorRigidity
