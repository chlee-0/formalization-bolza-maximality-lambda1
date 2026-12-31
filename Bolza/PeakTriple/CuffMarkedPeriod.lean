/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.HyperellipticQuotientG9SeparatorEmbeddedPeriods
public import Bolza.PaperSkeleton.BersDraft.PeakMarkedClasses

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PeakTriple.CuffMarkedPeriod

open Set
open scoped UpperHalfPlane
open Bolza.PaperSkeleton
open Model Geodesics ClosedGeodesics
open ClosedGeodesicsLoops (projection_invariant)
open Straightening.Carriers Straightening.Simplicity Straightening.SimpleGeodesics
open BersDraft.FiniteTraces.Realization (path_range_eq_periodic_range)
open Bolza.HyperellipticQuotientG9SeparatorDeckCommutator (BasedLift)
open Bolza.HyperellipticQuotientG9SeparatorEmbeddedPeriods (exists_embedded_period)

private theorem represents_conjugate {X : Surface} {x : X.carrier} (p : Path x x)
    {g : X.group} (k : X.group) (hp : Represents X g p) : Represents X (k * g * k⁻¹) p := by
  obtain ⟨G, hG, hend⟩ := hp
  let e : ℍ ≃ᵢ ℍ := k
  let H : C(unitInterval, ℍ) := ⟨e ∘ G, e.continuous.comp G.continuous⟩
  refine ⟨H, ?_, ?_⟩
  · funext t
    exact (projection_invariant X k _).trans (congrFun hG t)
  · change e (G 1) = e ((g : ℍ ≃ᵢ ℍ) (e.symm (e (G 0))))
    rw [e.symm_apply_apply, hend]

/-- Take an embedded forward period of the actual geodesic at the
prescribed lift, retaining the original oriented deck interpretation. -/
theorem cuff_period_at {X : GenusTwo} (c : SimpleGeodesic X.val) (z : ℍ)
    (hz : X.val.projection z ∈ range c.path) :
    ∃ (g : X.val.group) (p : Path (X.val.projection z) (X.val.projection z)),
      Represents X.val g c.path ∧ z ∈ carrier g ∧
      BasedLift p z g ∧ InjOn p {t | (t : ℝ) < 1} ∧ range p = range c.path := by
  obtain ⟨k, hk, _, hrep, hlen⟩ := simpleGeodesic_class X.val c
  obtain ⟨a⟩ := axisData_nonempty X.val k hk.1
  have htrace : range c.path = X.val.projection '' carrier k :=
    (path_range_eq_periodic_range c).trans (simpleGeodesic_range_eq_projected_carrier c a hrep hlen)
  have hz' : X.val.projection z ∈ X.val.projection '' carrier k := by
    rw [← htrace]
    exact hz
  obtain ⟨w, hw, hwz⟩ := hz'
  obtain ⟨j, hj⟩ := (projection_eq_iff_deck X.val w z).mp hwz
  obtain ⟨q, ⟨P, hP⟩, hqi, hqr⟩ := exists_embedded_period a hw
    (simpleGeodesic_axis_injective c a hrep hlen)
  let e : ℍ ≃ᵢ ℍ := j
  let g := j * k * j⁻¹
  let p := q.cast hwz.symm hwz.symm
  have hcenter : e w = z := hj
  have hend : (g : ℍ ≃ᵢ ℍ) z = e ((k : ℍ ≃ᵢ ℍ) w) := by
    change e ((k : ℍ ≃ᵢ ℍ) (e.symm z)) = _
    rw [← hcenter, e.symm_apply_apply]
  have hp : BasedLift p z g := by
    refine ⟨(P.map e.continuous).cast hj.symm hend, fun t => ?_⟩
    change X.val.projection (e (P t)) = q t
    exact (projection_invariant X.val j _).trans (hP t)
  refine ⟨g, p, represents_conjugate c.path j hrep, ?_, hp, hqi, hqr.trans htrace.symm⟩
  rw [show g = j * k * j⁻¹ from rfl, carrier_conj]
  exact ⟨w, hw, hj⟩

end Bolza.PeakTriple.CuffMarkedPeriod
