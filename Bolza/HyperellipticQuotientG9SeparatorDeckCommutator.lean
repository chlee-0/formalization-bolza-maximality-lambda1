/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.Straightening.Stabilizer
public import Bolza.PaperSkeleton.ClosedGeodesicsHomotopy
import all Bolza.PaperSkeleton.BolzaFN.Essential
import Mathlib.Tactic.Group
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.HyperellipticQuotientG9SeparatorDeckCommutator

open Set Bolza.PaperSkeleton
open Model ClosedGeodesics ClosedGeodesicsAxis ClosedGeodesicsLoops ClosedGeodesicsHomotopy
open Straightening.Carriers Straightening.AxisTranslations Straightening.Stabilizer
open scoped UpperHalfPlane

variable {X : Surface} {g k : X.group}

/-- A lift with a prescribed initial point, for concatenation at the
common point of the two geodesics. -/
def BasedLift {x : X.carrier} (p : Path x x) (z : ℍ) (g : X.group) : Prop :=
  ∃ P : Path z ((g : ℍ ≃ᵢ ℍ) z), ∀ t : unitInterval, X.projection (P t) = p t

theorem BasedLift.represents {x : X.carrier} {p : Path x x} {z : ℍ}
    (hp : BasedLift p z g) : Represents X g p := by
  obtain ⟨P, hP⟩ := hp
  exact ⟨P.toContinuousMap, funext hP,
    P.target.trans (congrArg (g : ℍ ≃ᵢ ℍ) P.source.symm)⟩

theorem BasedLift.trans {x : X.carrier} {p q : Path x x} {z : ℍ}
    (hp : BasedLift p z g) (hq : BasedLift q z k) : BasedLift (p.trans q) z (g * k) := by
  obtain ⟨P, hP⟩ := hp
  obtain ⟨Q, hQ⟩ := hq
  let Q' : Path ((g : ℍ ≃ᵢ ℍ) z) ((g : ℍ ≃ᵢ ℍ) ((k : ℍ ≃ᵢ ℍ) z)) :=
    Q.map (g : ℍ ≃ᵢ ℍ).continuous
  have hR (t : unitInterval) : X.projection ((P.trans Q') t) = (p.trans q) t := by
    rw [congrArg X.projection (Path.trans_apply P Q' t), Path.trans_apply p q t]
    split_ifs
    · exact hP _
    · exact (projection_invariant X g (Q _)).trans (hQ _)
  have hend : ((g * k : X.group) : ℍ ≃ᵢ ℍ) z = (g : ℍ ≃ᵢ ℍ) ((k : ℍ ≃ᵢ ℍ) z) := rfl
  exact ⟨(P.trans Q').cast rfl hend, hR⟩

theorem BasedLift.symm {x : X.carrier} {p : Path x x} {z : ℍ}
    (hp : BasedLift p z g) : BasedLift p.symm z g⁻¹ := by
  obtain ⟨P, hP⟩ := hp
  let e : ℍ ≃ᵢ ℍ := g
  let Q := (P.symm.map e.symm.continuous).cast (e.symm_apply_apply z).symm rfl
  refine ⟨Q, fun t => ?_⟩
  change X.projection (((g⁻¹ : X.group) : ℍ ≃ᵢ ℍ) (P (unitInterval.symm t))) =
    p (unitInterval.symm t)
  exact (projection_invariant X g⁻¹ _).trans (hP _)

theorem essential_of_represents {x : X.carrier} (p : Path x x)
    (hg : g ≠ 1) (hp : Represents X g p) : ¬ p.Homotopic (Path.refl x) := by
  intro hn
  obtain ⟨P, hP, h₁⟩ := hp
  have hclose := BolzaFN.closes_of_null (projection_covering X) p P hP hn
  apply hg
  apply deck_eval_injective X (P 0)
  exact h₁.symm.trans hclose

private theorem carrier_subset_of_commute (hk : k ≠ 1) (h : Commute g k) {z : ℍ}
    (hzg : z ∈ carrier g) (hzk : z ∈ carrier k) : carrier k ⊆ carrier g := by
  obtain ⟨a⟩ := axisData_nonempty X k hk
  have himage := stabilizes_of_commutes h
  rw [← axisCarrier_eq_carrier a] at himage hzk
  obtain ⟨s, hs⟩ := shifts_of_image_eq a g himage
  have hd (r : ℝ) :
      dist (axisLift a r) ((g : ℍ ≃ᵢ ℍ) (axisLift a r)) = translationLength X k * |s| := by
    rw [hs r, axisLift_dist, show r - (r + s) = -s by ring, abs_neg]
  obtain ⟨r, hr⟩ := hzk
  have hl : translationLength X k * |s| = translationLength X g := by
    change dist z ((g : ℍ ≃ᵢ ℍ) z) = translationLength X g at hzg
    rw [← hr, hd] at hzg
    exact hzg
  rw [← axisCarrier_eq_carrier a]
  rintro _ ⟨t, rfl⟩
  exact (hd t).trans hl

theorem deck_commutator_ne_one (h : Crosses g k) : g * k * g⁻¹ * k⁻¹ ≠ 1 := by
  intro he
  have hc : Commute g k := by
    change g * k = k * g
    calc
      g * k = (g * k * g⁻¹ * k⁻¹) * (k * g) := by group
      _ = k * g := by rw [he, one_mul]
  obtain ⟨z, hzg, hzk⟩ := h.2.2.2
  exact h.2.2.1 (Subset.antisymm (carrier_subset_of_commute h.1 hc.symm hzk hzg)
    (carrier_subset_of_commute h.2.1 hc hzg hzk))

/-- The based commutator of crossing deck axes remains essential after
taking any freely homotopic representative, including the boundary loop. -/
theorem essential_of_commutator_class {x y : X.carrier} (a b : Path x x) (p : Path y y)
    {z : ℍ} (ha : BasedLift a z g) (hb : BasedLift b z k) (hc : Crosses g k)
    (hp : FreeHomotopic X (((a.trans b).trans a.symm).trans b.symm) p) :
    ¬ p.Homotopic (Path.refl y) := by
  have hrep := (((ha.trans hb).trans ha.symm).trans hb.symm).represents
  exact essential_of_represents p (deck_commutator_ne_one hc)
    (represents_of_freeHomotopic X _ _ p hrep hp)

end Bolza.HyperellipticQuotientG9SeparatorDeckCommutator
