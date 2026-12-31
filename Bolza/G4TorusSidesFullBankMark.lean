/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.G4TorusSidesReturnRegion
public import Bolza.G4TorusSidesRimContactChart
import Bolza.G4TorusSidesBankGerm

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.G4TorusSidesFullBankMark

open Set Topology TauCeti PaperSkeleton.Model PaperSkeleton.BersDraft
open CutTopologyCuffCylinder (Radial)
open G4TorusSidesReturnRegion G4TorusSidesCollarSide
open G4TorusSidesIsolatedTangency (OneSidedContact)
open G4TorusSidesBankGerm (exists_full_bank_germ)
open G4TorusSidesRimContactChart (one_sided_of_empty_rim_window)

variable {ι κ : Type*} {L : ι → C(ℝ, ℂ)} {M : κ → C(ℝ, ℂ)}

private theorem open_parameter_of_noncorner {a b r : ℝ} (h : r ∈ uIcc a b)
    (ha : r ≠ a) (hb : r ≠ b) : r ∈ Ioo (min a b) (max a b) := by
  rcases le_total a b with hab | hba
  · rw [uIcc_of_le hab] at h
    rw [min_eq_left hab, max_eq_right hab]
    exact ⟨lt_of_le_of_ne h.1 (Ne.symm ha), lt_of_le_of_ne h.2 hb⟩
  · rw [uIcc_comm a b, uIcc_of_le hba] at h
    rw [min_eq_right hba, max_eq_left hba]
    exact ⟨lt_of_le_of_ne h.1 (Ne.symm hb), lt_of_le_of_ne h.2 ha⟩

private theorem closure_interior_region (D : ReturnRegion L M)
    (hiL : ∀ i, Function.Injective (L i)) (hiM : ∀ j, Function.Injective (M j)) :
    closure (interior D.region) = D.region := by
  obtain ⟨hA, hrim, _⟩ := D.region_properties hiL hiM
  have he := hrim
  rw [hA.isClosed.frontier_eq] at he
  have hI : interior D.region = D.region \ D.rim := by
    rw [← he]
    exact (sdiff_sdiff_cancel_left interior_subset).symm
  rw [hI]
  exact (D.jordan hiL hiM).closure_filledHull_sdiff

/-- At an empty return, an extra contact on the first bank would be
one-sided in the first bank's native chart. Its exclusion gives the
full second bank as the exact inverse-image mark on the disk. -/
theorem full_second_bank_of_no_one_sided {X : Surface}
    (D : ReturnRegion L M) (hiL : ∀ i, Function.Injective (L i))
    (hiM : ∀ j, Function.Injective (M j)) {f : ℂ → X.carrier}
    (hf : Continuous f) (ho : IsOpenMap f)
    (hloc : ∀ z : ℂ, ∃ U : Set ℂ, IsOpen U ∧ z ∈ U ∧ InjOn f U)
    {P K : Set X.carrier} (hP : range (f ∘ L D.i) = P)
    (hK : range (f ∘ M D.j) = K)
    (hper : Function.Periodic (f ∘ L D.i) 1)
    (hpi : InjOn (f ∘ L D.i) (Ico (0 : ℝ) 1))
    (hfull : f ⁻¹' (P ∪ K) ∩ D.region = D.rim)
    (C : Radial × UnitAddCircle → X.carrier) (hC : IsOpenEmbedding C)
    (hcore : collarCore C = P)
    (hno : ∀ z ∈ P ∩ K, ¬ OneSidedContact P K z) :
    f ⁻¹' K ∩ D.region = M D.j '' uIcc D.u D.v := by
  obtain ⟨hA, hfront, _⟩ := D.region_properties hiL hiM
  let Q := M D.j '' uIcc D.u D.v
  have hQc : IsClosed Q := (isCompact_uIcc.image (M D.j).continuous).isClosed
  have hmiss (z : ℂ) (hz : z ∈ interior D.region) : f z ∉ K := by
    intro hzK
    have hz' := hfull.subset ⟨Or.inr hzK, interior_subset hz⟩
    exact (hfront.symm.subset hz').2 hz
  apply Subset.antisymm
  · intro z hz
    by_contra hbad
    have hr := hfull.subset (show z ∈ f ⁻¹' (P ∪ K) ∩ D.region from ⟨Or.inr hz.1, hz.2⟩)
    obtain ⟨r, hri, rfl⟩ := hr.resolve_right hbad
    have hP' : f (L D.i r) ∈ P := hP.subset (mem_range_self r)
    have hrs : r ≠ D.s := fun he => hbad ⟨D.u, left_mem_uIcc, D.start.symm.trans (congrArg (L D.i) he).symm⟩
    have hrt : r ≠ D.t := fun he => hbad ⟨D.v, right_mem_uIcc, D.finish.symm.trans (congrArg (L D.i) he).symm⟩
    obtain ⟨U, hU, hrU, hiU⟩ := hloc (L D.i r)
    obtain ⟨V, hV, hrV, hVmark⟩ := exists_full_bank_germ hf (L D.i) hper hpi hU hiU
      (open_parameter_of_noncorner hri hrs hrt) hrU
    let W := (U ∩ V) ∩ Qᶜ
    have hW : IsOpen W := (hU.inter hV).inter hQc.isOpen_compl
    have hrW : L D.i r ∈ W := ⟨⟨hrU, hrV⟩, hbad⟩
    have hbank (w : ℂ) (hw : w ∈ W) : w ∈ frontier D.region ↔ f w ∈ P := by
      rw [hfront, ← hP, hVmark w hw.1.2]
      exact ⟨fun he => he.resolve_right hw.2, Or.inl⟩
    have hrA : L D.i r ∈ closure (interior D.region) := by
      rw [closure_interior_region D hiL hiM]
      exact hz.2
    have hside := one_sided_of_empty_rim_window hf ho hA.isClosed hW
      (hiU.mono (inter_subset_left.trans inter_subset_left : W ⊆ U))
      hrW hrA hP' hbank hmiss C hC hcore
    exact hno (f (L D.i r)) ⟨hP', hz.1⟩ hside
  · rintro _ ⟨r, hr, rfl⟩
    exact ⟨hK.subset (mem_range_self r), subset_filledHull (Or.inr ⟨r, hr, rfl⟩)⟩

end Bolza.G4TorusSidesFullBankMark
