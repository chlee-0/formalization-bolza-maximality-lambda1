/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.HighSystoleGeometryBetaOtherCuffHomotopy
public import Bolza.PaperSkeleton.BersDraft.HighSystoleGeometryBetaWindingPeriod
public import Bolza.PaperSkeleton.BersDraft.HighSystoleGeometryBetaWindingDescent
import all Bolza.PaperSkeleton.BersDraft.CutTopologyAnnulusExclusion
import all Bolza.TorusSideHandleWinding
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.HighSystoleGeometryBetaNonparallel

open Set Model Geodesics ClosedGeodesicsHomotopy
open CutTopologyAnnulusExclusion (reverse_freeHomotopic)
open TorusSideHandleWinding (winding_one_cannot_end_constant)
open TorusTwoHoledGeomMinimum (fourHoledRegion)
open HighSystoleGeometryBetaOtherCuffHomotopy HighSystoleGeometryBetaPartitionReadout
open HighSystoleGeometryBetaPartitionLabels HighSystoleGeometryBetaModelRim
open HighSystoleGeometryBetaModelSides HighSystoleGeometryBetaBankWindingMap
open HighSystoleGeometryBetaWindingPeriod HighSystoleGeometryBetaWindingDescent

private theorem unoriented_homotopy_off_other {X : Surface} (c d : SimpleGeodesic X)
    (hcd : Disjoint (range c.path) (range d.path)) {x : X.carrier} (p : Path x x)
    (hp : ∀ t, p t ∉ range d.path)
    (h : FreeHomotopic X p c.path ∨ FreeHomotopic X p c.path.symm) :
    ∃ H : C(unitInterval × unitInterval, X.carrier),
      (∀ t, H (0, t) = p t) ∧ (∀ t, H (1, t) ∈ range c.path) ∧
      (∀ s, H (s, 1) = H (s, 0)) ∧ ∀ w, H w ∉ range d.path := by
  rcases h with h | h
  · obtain ⟨H, h₀, h₁, hclosed, hoff⟩ := cuff_homotopy_off_other c d hcd p hp h
    refine ⟨H, h₀, fun t => ⟨t, (h₁ t).symm⟩, hclosed, hoff⟩
  · have h' : FreeHomotopic X p.symm c.path := by
      have hh := reverse_freeHomotopic p c.path.symm h
      rwa [Path.symm_symm] at hh
    obtain ⟨K, h₀, h₁, hclosed, hoff⟩ := cuff_homotopy_off_other c d hcd p.symm
      (fun t => hp (unitInterval.symm t)) h'
    let H : C(unitInterval × unitInterval, X.carrier) :=
      ⟨fun w => K (w.1, unitInterval.symm w.2), K.continuous.comp
        (continuous_fst.prodMk (unitInterval.continuous_symm.comp continuous_snd))⟩
    refine ⟨H, ?_, fun t => ⟨unitInterval.symm t, (h₁ _).symm⟩, ?_,
      fun w => hoff (w.1, unitInterval.symm w.2)⟩
    · intro t
      change K (0, unitInterval.symm t) = p t
      rw [h₀]
      change p (unitInterval.symm (unitInterval.symm t)) = p t
      rw [unitInterval.symm_symm]
    · intro s
      change K (s, unitInterval.symm 1) = K (s, unitInterval.symm 0)
      rw [unitInterval.symm_one, unitInterval.symm_zero]
      exact (hclosed s).symm

/-- A rim with one bank of the second cuff on each side cannot have
either oriented class of the first cuff in the ambient surface. -/
theorem rim_not_parallel_first {X : Surface} {c d : SimpleGeodesic X}
    (R : MarkedFourBankReadout c d) (hcd : Disjoint (range c.path) (range d.path))
    (b s : Bool) (hi : insideBank b (R.label (1, s)))
    (hj : ¬ insideBank b (R.label (1, Bool.not s))) {x : fourHoledRegion} (p : Path x x)
    (hp : ∀ t, (p t).val = partitionLoop b t) {y : X.carrier} (q : Path y y)
    (hq : ∀ t, q t = R.project (p t)) :
    ¬ (FreeHomotopic X q c.path ∨ FreeHomotopic X q c.path.symm) := by
  let i := R.label (1, s)
  let j := R.label (1, Bool.not s)
  let F := bankWindingMap i j (inside_bank_is_inner hi)
  have hbank (k : Bool) (y : fourHoledRegion)
      (hy : y ∈ TorusTwoHoledCutModelBoundary.modelBank (R.label (0, k))) : F y = 0 := by
    have hne (k' : Bool) : R.label (0, k) ≠ R.label (1, k') := fun h =>
      (by decide +kernel : (0 : Fin 2) ≠ 1) (congrArg Prod.fst (R.label.injective h))
    exact windingMap_zero_other_bank i j _ (hne s) (hne (Bool.not s)) hy
  obtain ⟨G, hG, hzero⟩ := exists_winding_map_off_other R hcd F hbank
  obtain ⟨Q, hQdegree, hQ⟩ := bank_winding_period b hi hj p hp
  have hp' (t : unitInterval) : R.project (p t) ∉ range d.path := by
    have ht : (p t).val ∈ interior fourHoledRegion := by
      apply partition_rim_interior b
      rw [hp t, ← partitionLoop_range b]
      exact mem_range_self t
    change R.project ⟨(p t).val, interior_subset ht⟩ ∉ range d.path
    rw [R.project_interior ⟨(p t).val, ht⟩]
    exact fun h => (R.interiorEquiv ⟨(p t).val, ht⟩).property (Or.inr h)
  intro hh
  obtain ⟨H, h₀, h₁, hclosed, hoff⟩ :=
    unoriented_homotopy_off_other c d hcd q (fun t => by rw [hq t]; exact hp' t) hh
  let H' : C(unitInterval × unitInterval, ↥((range d.path)ᶜ)) :=
    ⟨fun w => ⟨H w, hoff w⟩, H.continuous.subtype_mk _⟩
  let K : C(unitInterval × unitInterval, UnitAddCircle) :=
    ⟨fun w => -G (H' w), (G.continuous.comp H'.continuous).neg⟩
  let Q' : C(unitInterval, ℝ) := ⟨fun t => -Q t, Q.continuous.neg⟩
  apply winding_one_cannot_end_constant K Q' _ _ _ _
  · intro t
    have he : H' (0, t) = ⟨R.project (p t), hp' t⟩ := Subtype.ext ((h₀ t).trans (hq t))
    have hvalue : (Q t : UnitAddCircle) = F (p t) := hQ t
    change -G (H' (0, t)) = ((-Q t : ℝ) : UnitAddCircle)
    calc
      -G (H' (0, t)) = -F (p t) :=
        congrArg (fun u : UnitAddCircle => -u) ((congrArg G he).trans (hG (p t) (hp' t)))
      _ = -(Q t : UnitAddCircle) := congrArg (fun u : UnitAddCircle => -u) hvalue.symm
      _ = ((-Q t : ℝ) : UnitAddCircle) := (AddCircle.coe_neg (p := (1 : ℝ)) (x := Q t)).symm
  · intro t
    exact congrArg (fun z : ↥((range d.path)ᶜ) => -G z) (Subtype.ext (hclosed t))
  · intro t
    change -G (H' (1, t)) = -G (H' (1, 0))
    rw [hzero _ (h₁ t), hzero _ (h₁ 0)]
  · change -Q 1 = -Q 0 + 1
    linarith only [hQdegree]

/-- Swapping the two cuff labels permits the same test for the second
cuff and leaves the parameterized rim untouched. -/
theorem rim_not_parallel_second {X : Surface} {c d : SimpleGeodesic X}
    (R : MarkedFourBankReadout c d) (hcd : Disjoint (range c.path) (range d.path))
    (b s : Bool) (hi : insideBank b (R.label (0, s)))
    (hj : ¬ insideBank b (R.label (0, Bool.not s))) {x : fourHoledRegion} (p : Path x x)
    (hp : ∀ t, (p t).val = partitionLoop b t) {y : X.carrier} (q : Path y y)
    (hq : ∀ t, q t = R.project (p t)) :
    ¬ (FreeHomotopic X q d.path ∨ FreeHomotopic X q d.path.symm) := by
  let E := (Equiv.swap (0 : Fin 2) 1).prodCongr (Equiv.refl Bool)
  have he₀ (u : Bool) : E (0, u) = (1, u) := by simp [E]
  have he₁ (u : Bool) : E (1, u) = (0, u) := by simp [E]
  have he : (range c.path ∪ range d.path)ᶜ = (range d.path ∪ range c.path)ᶜ := by
    rw [union_comm]
  let R' : MarkedFourBankReadout d c :=
    { project := R.project
      interiorEquiv := R.interiorEquiv.trans (Homeomorph.setCongr he)
      project_interior := R.project_interior
      label := E.trans R.label
      bank_trace := fun i u => by
        change R.project '' TorusTwoHoledCutModelBoundary.modelBank (R.label (E (i, u))) = _
        fin_cases i
        · change R.project '' TorusTwoHoledCutModelBoundary.modelBank (R.label (E (0, u))) =
            range d.path
          rw [he₀]
          exact R.bank_trace 1 u
        · change R.project '' TorusTwoHoledCutModelBoundary.modelBank (R.label (E (1, u))) =
            range c.path
          rw [he₁]
          exact R.bank_trace 0 u }
  have hi' : insideBank b (R'.label (1, s)) := by
    change insideBank b (R.label (E (1, s)))
    rwa [he₁]
  have hj' : ¬ insideBank b (R'.label (1, Bool.not s)) := by
    change ¬ insideBank b (R.label (E (1, Bool.not s)))
    rwa [he₁]
  exact rim_not_parallel_first R' hcd.symm b s hi' hj' p hp q hq

end Bolza.PaperSkeleton.BersDraft.HighSystoleGeometryBetaNonparallel
