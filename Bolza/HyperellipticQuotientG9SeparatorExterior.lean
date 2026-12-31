/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.CutTopologyAnnulusHomotopy

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.HyperellipticQuotientG9SeparatorExterior

open Set Topology Bolza.PaperSkeleton.Model Bolza.PaperSkeleton.ClosedGeodesicsHomotopy
open Bolza.PaperSkeleton.BersDraft.CutTopologyAnnulusHomotopy

variable {X : Surface} {A : Set X.carrier} {x : X.carrier}

private def inAnnulus (p : Path x x) (hp : range p ⊆ A) : C(unitInterval, A) :=
  ⟨fun t => ⟨p t, hp (mem_range_self t)⟩, p.continuous.subtype_mk _⟩

private def angle (E : unitInterval × UnitAddCircle ≃ₜ A)
    (p : Path x x) (hp : range p ⊆ A) : C(unitInterval, UnitAddCircle) :=
  ⟨fun t => (E.symm (inAnnulus p hp t)).2,
    (E.symm.continuous.comp (inAnnulus p hp).continuous).snd⟩

private theorem angle_closed (E : unitInterval × UnitAddCircle ≃ₜ A)
    (p : Path x x) (hp : range p ⊆ A) : angle E p hp 1 = angle E p hp 0 := by
  have he : inAnnulus p hp 1 = inAnnulus p hp 0 := Subtype.ext (p.target.trans p.source.symm)
  exact congrArg (fun u => (E.symm u).2) he

private theorem bank_apply (E : unitInterval × UnitAddCircle ≃ₜ A)
    (p : Path x x) (hp : range p ⊆ A) (r : unitInterval)
    (hr : ∀ t, (E.symm (inAnnulus p hp t)).1 = r) (t : unitInterval) :
    (E (r, angle E p hp t)).val = p t := by
  rw [← hr t]
  change (E ((E.symm (inAnnulus p hp t)).1, (E.symm (inAnnulus p hp t)).2)).val = p t
  exact congrArg (fun u : A => u.val) (E.apply_symm_apply (inAnnulus p hp t))

private theorem angle_injective (E : unitInterval × UnitAddCircle ≃ₜ A)
    (p : Path x x) (hp : range p ⊆ A) (r : unitInterval)
    (hr : ∀ t, (E.symm (inAnnulus p hp t)).1 = r)
    (hi : InjOn p {t | (t : ℝ) < 1}) :
    InjOn (angle E p hp) {t | (t : ℝ) < 1} := by
  intro s hs t ht he
  apply hi hs ht
  rw [← bank_apply E p hp r hr s, ← bank_apply E p hp r hr t, he]

/-- Parametrizing the exterior as a closed annulus gives the same
unoriented free class for its two actual boundary loops. -/
theorem annular_boundaries_unoriented {y : X.carrier}
    (E : unitInterval × UnitAddCircle ≃ₜ A) (p : Path x x) (q : Path y y)
    (hp : range p ⊆ A) (hq : range q ⊆ A)
    (h₀ : ∀ t : unitInterval, (E.symm ⟨p t, hp (mem_range_self t)⟩).1 = 0)
    (h₁ : ∀ t : unitInterval, (E.symm ⟨q t, hq (mem_range_self t)⟩).1 = 1)
    (hpi : InjOn p {t | (t : ℝ) < 1}) (hqi : InjOn q {t | (t : ℝ) < 1}) :
    FreeHomotopic X p q ∨ FreeHomotopic X p q.symm := by
  let F : C(unitInterval × UnitAddCircle, X.carrier) :=
    ⟨fun w => (E w).val, continuous_subtypeVal.comp E.continuous⟩
  exact annulus_unoriented p q F (angle E p hp) (angle E q hq)
    (angle_closed E p hp) (angle_closed E q hq)
    (angle_injective E p hp 0 h₀ hpi) (angle_injective E q hq 1 h₁ hqi)
    (bank_apply E p hp 0 h₀) (bank_apply E q hq 1 h₁)

end Bolza.HyperellipticQuotientG9SeparatorExterior
