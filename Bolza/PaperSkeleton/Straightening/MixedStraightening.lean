/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.Straightening.AnnulusPrimitivity
public import Bolza.PaperSkeleton.ClosedGeodesicsHomotopy

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.Straightening.MixedStraightening

open Set Model ClosedGeodesics ClosedGeodesicsAxis ClosedGeodesicsLoops ClosedGeodesicsHomotopy
open Carriers AxisTranslations Stabilizer CrosscutLift CrosscutBridge AnnulusPrimitivity
open scoped UpperHalfPlane Topology

variable {X : Surface} {x y : X.carrier} {g h : X.group}

private theorem conjugate_represents (q : Path y y) (hq : Represents X h q) (k : X.group) :
    Represents X (k * h * k⁻¹) q := by
  obtain ⟨Q, hQ, hend⟩ := hq
  let e : ℍ ≃ᵢ ℍ := k
  refine ⟨⟨fun t => e (Q t), e.continuous.comp Q.continuous⟩, ?_, ?_⟩
  · funext t
    change X.projection (e (Q t)) = q t
    exact (projection_invariant X k (Q t)).trans (congrFun hQ t)
  · change e (Q 1) = e ((h : ℍ ≃ᵢ ℍ) (e.symm (e (Q 0))))
    rw [e.symm_apply_apply, hend]

private theorem inverse_represents (q : Path y y) (hq : Represents X h q) :
    Represents X h⁻¹ q.symm := by
  obtain ⟨Q, hQ, hend⟩ := hq
  refine ⟨⟨fun t => Q (unitInterval.symm t), Q.continuous.comp unitInterval.continuous_symm⟩, ?_, ?_⟩
  · funext t
    change X.projection (Q (unitInterval.symm t)) = q (unitInterval.symm t)
    exact congrFun hQ _
  · change Q (unitInterval.symm 1) = (h : ℍ ≃ᵢ ℍ).symm (Q (unitInterval.symm 0))
    rw [unitInterval.symm_one, unitInterval.symm_zero, hend, IsometryEquiv.symm_apply_apply]

private theorem primitive_eq_or_eq_inv_of_carrier_eq (hg : Primitive g) (hh : Primitive h)
    (he : carrier h = carrier g) : h = g ∨ h = g⁻¹ := by
  have hstable : (h : ℍ ≃ᵢ ℍ) '' carrier g = carrier g := by
    rw [← he]
    exact stabilizes_of_commutes (Commute.refl h)
  have gstable : (g : ℍ ≃ᵢ ℍ) '' carrier h = carrier h := by
    rw [he]
    exact stabilizes_of_commutes (Commute.refl g)
  obtain ⟨n, hn⟩ := hg.2 h hstable
  obtain ⟨m, hm⟩ := hh.2 g gstable
  have hp : g ^ (n * m) = g := by rw [zpow_mul, ← hn, ← hm]
  obtain ⟨a⟩ := axisData_nonempty X g hg.1
  have hz := congrArg (fun k : X.group => (k : ℍ ≃ᵢ ℍ) (axisLift a 0)) hp
  rw [← axisLift_add_int a 0 (n * m), zero_add, ← axisLift_add_one a, zero_add] at hz
  have hnm : n * m = 1 := by exact_mod_cast (axisLift_injective a hz)
  rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp hnm with ⟨hn', _⟩ | ⟨hn', _⟩
  · exact Or.inl (by simpa only [hn', zpow_one] using hn)
  · exact Or.inr (by simpa only [hn', zpow_neg_one] using hn)

private theorem mixed_no_crossing (p : Path x x) (q : Path y y)
    (hp : InjOn p {t : unitInterval | (t : ℝ) < 1})
    (hq : InjOn q {t : unitInterval | (t : ℝ) < 1})
    (hdis : Disjoint (range p) (range q))
    (hrep : Represents X g p) (hreq : Represents X h q) (k : X.group) :
    ¬ Crosses g (k * h * k⁻¹) := by
  obtain ⟨G, hGp, hG⟩ := exists_equivariant_lift p hrep
  obtain ⟨K, hKp, hK⟩ := exists_equivariant_lift q (conjugate_represents q hreq k)
  apply not_crosses_of_disjoint_lifts G K hG hK
    (fun hg => injective_equivariant_lift p hp hg G hGp hG)
    (fun hh => injective_equivariant_lift q hq hh K hKp hK)
  simpa only [OneMemClass.coe_one, IsometryEquiv.coe_one, image_id] using
    disjoint_lifts p q hdis G K hGp hKp hG hK (1 : X.group)

private theorem mixed_no_coincidence (p : Path x x) (q : Path y y)
    (hep : ¬ p.Homotopic (Path.refl x)) (heq : ¬ q.Homotopic (Path.refl y))
    (hp : InjOn p {t : unitInterval | (t : ℝ) < 1})
    (hq : InjOn q {t : unitInterval | (t : ℝ) < 1})
    (hne : ¬ (FreeHomotopic X p q ∨ FreeHomotopic X p q.symm))
    (hrep : Represents X g p) (hreq : Represents X h q) (k : X.group) :
    (k : ℍ ≃ᵢ ℍ) '' carrier h ≠ carrier g := by
  intro he
  have hg := primitive_of_embedded p hep hp hrep
  have hq' := conjugate_represents q hreq k
  have hj := primitive_of_embedded q heq hq hq'
  have hcar : carrier (k * h * k⁻¹) = carrier g := (carrier_conj k h).trans he
  rcases primitive_eq_or_eq_inv_of_carrier_eq hg hj hcar with he' | he'
  · have hqg : Represents X g q := by rwa [← he']
    exact hne (Or.inl ((represents_iff_freeHomotopic X g hg.1 p q hrep).mp hqg))
  · have hrev : Represents X g q.symm := by
      have hqinv : Represents X g⁻¹ q := by rwa [← he']
      simpa only [inv_inv] using inverse_represents q hqinv
    exact hne (Or.inr ((represents_iff_freeHomotopic X g hg.1 p q.symm hrep).mp hrev))

/-- The two mixed conditions for straightening disjoint essential embedded
loops in distinct unoriented free homotopy classes. -/
theorem mixed_conditions_of_disjoint_embedded (p : Path x x) (q : Path y y)
    (hep : ¬ p.Homotopic (Path.refl x)) (heq : ¬ q.Homotopic (Path.refl y))
    (hp : InjOn p {t : unitInterval | (t : ℝ) < 1})
    (hq : InjOn q {t : unitInterval | (t : ℝ) < 1})
    (hdis : Disjoint (range p) (range q))
    (hne : ¬ (FreeHomotopic X p q ∨ FreeHomotopic X p q.symm))
    (hrep : Represents X g p) (hreq : Represents X h q) :
    (∀ k : X.group, ¬ Crosses g (k * h * k⁻¹)) ∧
    (∀ k : X.group, (k : ℍ ≃ᵢ ℍ) '' carrier h ≠ carrier g) :=
  ⟨mixed_no_crossing p q hp hq hdis hrep hreq,
    mixed_no_coincidence p q hep heq hp hq hne hrep hreq⟩

end Bolza.PaperSkeleton.Straightening.MixedStraightening
