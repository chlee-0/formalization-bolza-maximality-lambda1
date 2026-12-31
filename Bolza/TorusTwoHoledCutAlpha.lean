/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.TorusTwoHoledGeomMinimum
public import Bolza.PaperSkeleton.ClosedGeodesicsHomotopy
import Bolza.TorusOneHoledTrial

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.TorusTwoHoledCutAlpha

open Set
open PaperSkeleton.Model PaperSkeleton.Geodesics
open PaperSkeleton.ClosedGeodesicsHomotopy (FreeHomotopic)
open TorusTwoHoledGeomMinimum

/-- Choose an embedded essential handle loop in the single cut. Essentiality
and nonparallelism here are in the original closed surface.
-/
def SingleCutHandleLoop : Prop :=
  ∀ (S : GenusTwo) (c₀ : SimpleGeodesic S.val),
    IsPreconnected (range c₀.path)ᶜ →
    ∃ (x : S.val.carrier) (p : Path x x),
      (¬ p.Homotopic (Path.refl x)) ∧
      InjOn p {t : unitInterval | (t : ℝ) < 1} ∧
      Disjoint (range p) (range c₀.path) ∧
      ¬ (FreeHomotopic S.val p c₀.path ∨ FreeHomotopic S.val p c₀.path.symm)

theorem alphaFamilyNonempty_of_upstream (hLoop : SingleCutHandleLoop) :
    AlphaFamilyNonempty := by
  intro S c₀ h₀
  obtain ⟨x, p, he, hs, hd, hne⟩ := hLoop S c₀ h₀
  obtain ⟨α, _, hα, _⟩ := TorusOneHoledTrial.straighten_disjoint S.val c₀ p he hs hd hne
  exact ⟨α, hα⟩

end Bolza.TorusTwoHoledCutAlpha
