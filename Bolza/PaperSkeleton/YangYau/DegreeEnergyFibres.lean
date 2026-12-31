/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.YangYau.DegreeEnergyBase
import TauCeti.Analysis.Complex.RiemannSurface.Branch.Values
import TauCeti.MeasureTheory.Covering.DisjointCover

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Bolza.PaperSkeleton.YangYau.DegreeEnergyFibres

open Filter Function Set Topology TauCeti TauCeti.RiemannSurface
open scoped ContDiff Manifold UpperHalfPlane
open Model ThinPartFermi DegreeEnergyBase

variable {X : Surface} [ChartedSpace ℂ X.carrier] [IsManifold 𝓘(ℂ) 1 X.carrier]
  {Y : Type*} [TopologicalSpace Y] [T2Space Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) 1 Y]

/-- The real round-sphere map uses the supplied identification of the holomorphic
target with the sphere. Smoothness and conformality will be checked in the real models. -/
def roundMap (p : FiniteHolomorphicMap X.carrier Y) (e : Y ≃ₜ RoundSphere) :
    X.carrier → RoundSphere := e ∘ p

def branchSet (p : FiniteHolomorphicMap X.carrier Y) (e : Y ≃ₜ RoundSphere) : Set RoundSphere :=
  e '' p.branchValues

theorem branchSet_finite (p : FiniteHolomorphicMap X.carrier Y) (e : Y ≃ₜ RoundSphere) :
    (branchSet p e).Finite :=
  p.finite_branchValues.image e

private theorem preimage_branchSet (p : FiniteHolomorphicMap X.carrier Y)
    (e : Y ≃ₜ RoundSphere) :
    roundMap p e ⁻¹' branchSet p e = p ⁻¹' p.branchValues := by
  change p ⁻¹' (e ⁻¹' e '' p.branchValues) = _
  rw [e.injective.preimage_image]

theorem preimage_branchSet_finite (p : FiniteHolomorphicMap X.carrier Y)
    (e : Y ≃ₜ RoundSphere) : (roundMap p e ⁻¹' branchSet p e).Finite := by
  rw [preimage_branchSet, ← Set.biUnion_preimage_singleton]
  exact p.finite_branchValues.biUnion fun y _ => p.finite_fiber y

/-- The cardinality here is that of the literal fibre of the real sphere map. -/
theorem regular_fibre_encard [PreconnectedSpace Y] (p : FiniteHolomorphicMap X.carrier Y)
    (e : Y ≃ₜ RoundSphere) {y : RoundSphere} (hy : y ∉ branchSet p e) :
    (roundMap p e ⁻¹' {y}).encard = (degree p : ℕ) := by
  have he : roundMap p e ⁻¹' {y} = p ⁻¹' {e.symm y} := by
    ext x
    simp only [mem_preimage, mem_singleton_iff, roundMap, comp_apply]
    constructor
    · intro hx
      rw [← hx, e.symm_apply_apply]
    · intro hx
      rw [hx, e.apply_symm_apply]
  have hr : e.symm y ∉ p.branchValues := fun h =>
    hy ⟨e.symm y, h, e.apply_symm_apply y⟩
  rw [he, (p.finite_fiber (e.symm y)).encard_eq_coe_toFinset_card,
    (p.card_fiber_eq_degree_iff (e.symm y)).mpr hr]

private theorem injective_open_near_regular (p : FiniteHolomorphicMap X.carrier Y)
    (e : Y ≃ₜ RoundSphere) {x : X.carrier} (hx : roundMap p e x ∉ branchSet p e) :
    ∃ U : Set X.carrier, IsOpen U ∧ x ∈ U ∧ InjOn (roundMap p e) U := by
  have hOne : localMultiplicity p x = 1 :=
    (p.notMem_branchValues_iff (p x)).mp (fun h => hx ⟨p x, h, rfl⟩) x rfl
  obtain ⟨U, hU, hinj⟩ := (localMultiplicity_eq_one_iff
    (Eventually.of_forall fun z => p.holomorphic z)).mp hOne
  refine ⟨interior U, isOpen_interior, mem_interior_iff_mem_nhds.mpr hU, ?_⟩
  exact e.injective.comp_injOn (hinj.mono interior_subset)

/-- Countably many disjoint measurable source pieces cover exactly the regular
preimage. Each piece is in one original chart and is mapped injectively. -/
theorem regular_partition (p : FiniteHolomorphicMap X.carrier Y) (e : Y ≃ₜ RoundSphere) :
    ∃ D : ℕ → Set X.carrier, (∀ n, MeasurableSet (D n)) ∧
      Pairwise (Disjoint on D) ∧ (⋃ n, D n) = roundMap p e ⁻¹' (branchSet p e)ᶜ ∧
      ∀ n, ∃ q : X.carrier, D n ⊆ (chartAt Plane q).source ∧ InjOn (roundMap p e) (D n) := by
  classical
  let S := roundMap p e ⁻¹' (branchSet p e)ᶜ
  have hSopen : IsOpen S :=
    (branchSet_finite p e).isClosed.isOpen_compl.preimage
      (e.continuous.comp p.holomorphic.continuous)
  by_cases hS : S.Nonempty
  · have hloc (x : X.carrier) (hx : x ∈ S) :
        ∃ U : Set X.carrier, IsOpen U ∧ x ∈ U ∧
          U ⊆ S ∧ U ⊆ (chartAt Plane x).source ∧ InjOn (roundMap p e) U := by
      obtain ⟨U, ho, hxU, hi⟩ := injective_open_near_regular p e hx
      exact ⟨(U ∩ S) ∩ (chartAt Plane x).source,
        (ho.inter hSopen).inter (chartAt Plane x).open_source,
        ⟨⟨hxU, hx⟩, mem_chart_source Plane x⟩,
        fun _ hz => hz.1.2, inter_subset_right, hi.mono fun _ hz => hz.1.1⟩
    let U (x : X.carrier) : Set X.carrier := if hx : x ∈ S then (hloc x hx).choose else ∅
    have hU (x : X.carrier) (hx : x ∈ S) :
        IsOpen (U x) ∧ x ∈ U x ∧ U x ⊆ S ∧ U x ⊆ (chartAt Plane x).source ∧
          InjOn (roundMap p e) (U x) := by
      simpa only [U, dif_pos hx] using (hloc x hx).choose_spec
    letI : SecondCountableTopology X.carrier := ChartedSpace.secondCountable_of_lindelof Plane X.carrier
    obtain ⟨D, hD, hdisj, hcover, hsub⟩ := exists_disjoint_measurableSet_cover_of_mem_nhds
      hS (HereditarilyLindelofSpace.isLindelof S) U
      (fun x hx => (hU x hx).1.mem_nhds (hU x hx).2.1)
      (fun x hx => (hU x hx).1.measurableSet)
    have hDS : ∀ n, D n ⊆ S := fun n => by
      obtain ⟨x, hx, h⟩ := hsub n
      exact h.trans (hU x hx).2.2.1
    refine ⟨D, hD, hdisj, (iUnion_subset hDS).antisymm hcover, fun n => ?_⟩
    obtain ⟨x, hx, h⟩ := hsub n
    exact ⟨x, h.trans (hU x hx).2.2.2.1, (hU x hx).2.2.2.2.mono h⟩
  · refine ⟨fun _ => ∅, fun _ => MeasurableSet.empty, fun _ _ _ => by simp,
      ?_, fun _ => ⟨X.projection ⟨Complex.I, by simp⟩, empty_subset _, injOn_empty _⟩⟩
    change (⋃ _ : ℕ, (∅ : Set X.carrier)) = S
    rw [not_nonempty_iff_eq_empty.mp hS]
    simp

end Bolza.PaperSkeleton.YangYau.DegreeEnergyFibres
