/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PeakTriple.CuffPhase
import Bolza.ThetaFamily.Double
import Mathlib.Tactic.Choose
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

noncomputable section
set_option autoImplicit false

namespace Bolza.PeakRegular.FaceThetaCuffFold

open Set PaperSkeleton.Model PaperSkeleton.Theta
open PaperSkeleton.MetricPants.ActualCollars
open PaperSkeleton.MetricPants.CuffLifts (projected_carrier)
open PaperSkeleton.MetricPants.FermiStrips (chart chart_carrier)
open PaperSkeleton.BersDraft.Hyperelliptic
open PaperSkeleton.BersDraft.HyperellipticQuotientBasic
open PaperSkeleton.BersDraft.HyperellipticQuotientThetaMarkedSide
open ThetaFamily.CuffCircle ThetaFamily.Double
open ThetaFamily.Dumbbell.RealizeMarkedCuts (angularSign)
open ThetaFamily.Dumbbell.RealizeNativeCuff (axisValue)
open ThetaFamily.OrbitSurface.ConcreteAtlas (thetaHexagon)
open Bolza.PeakTriple.Placements (cuffPoint cuffPoint_native)
open Bolza.PeakTriple.CuffPhase (cuffPoint_reflect)

variable {X : GenusTwo} {l : Lengths} {P : PantsDecomposition X l}
variable {A : Collars P} {b : Bool}

private theorem axis_range (A : Collars P) (i : Fin 3) :
    range (axisValue A i) = range (P.curves i).path := by
  rw [← projected_carrier A.deck i]
  apply Subset.antisymm
  · rintro _ ⟨s, rfl⟩
    exact ⟨chart (A.axis i) (0, s), (chart_carrier (A.axis i) (0, s)).mpr rfl, rfl⟩
  · rintro _ ⟨z, hz, rfl⟩
    obtain ⟨⟨r, s⟩, rfl⟩ := (chart (A.axis i)).surjective z
    have hr : r = 0 := (chart_carrier (A.axis i) (r, s)).mp hz
    subst r
    exact mem_range_self s

/-- The cuff chart on either closed pant covers exactly the original cuff. -/
theorem marked_cuff_range (M : MarkedSide A b) (i : Fin 3) :
    range (fun s => M.map (cuffParam (thetaHexagon l) i s)) =
      range (P.curves i).path := by
  rw [← axis_range A i]
  apply Subset.antisymm
  · rintro _ ⟨u, rfl⟩
    obtain ⟨s, rfl⟩ := QuotientAddGroup.mk_surjective u
    change cuffPoint M i s ∈ range (axisValue A i)
    rw [cuffPoint_native]
    exact mem_range_self _
  · rintro _ ⟨s, rfl⟩
    let u := angularSign (M.bank i) * (s - M.offset i) * l.val i
    refine ⟨(u : AddCircle (period (thetaHexagon l) i)), ?_⟩
    change cuffPoint M i u = axisValue A i s
    rw [cuffPoint_native]
    apply congrArg (axisValue A i)
    dsimp only [u]
    rw [mul_div_cancel_right₀ _ (l.property i).ne']
    cases M.bank i <;> simp [angularSign] <;> ring

private theorem fold_at_fixed_coordinate (M : MarkedSide A b) (h : Hyperelliptic X)
    (o : Fin 3 → ℝ) (ho : ∀ i, cuffPoint M i (o i) ∈ fixedPoints h)
    (i : Fin 3) (s : AddCircle (period (thetaHexagon l) i)) :
    h.ι (M.map (cuffParam (thetaHexagon l) i s)) =
      M.map (paired (thetaHexagon l) (fun j => 2 * o j) i s) := by
  obtain ⟨u, rfl⟩ := QuotientAddGroup.mk_surjective s
  rw [paired, ThetaFamily.Fold.fold_coe]
  change h.ι (cuffPoint M i u) = cuffPoint M i (2 * o i - u)
  have he := cuffPoint_reflect h M i (o i) (u - o i) (ho i)
  rw [show o i + (u - o i) = u by ring, show o i - (u - o i) = 2 * o i - u by ring] at he
  exact he

/-- In the marked parameters of the closed pant, each native cuff
involution is the theta fold at twice the fixed point coordinate. -/
theorem exists_native_cuff_folds (M : MarkedSide A b) (h : Hyperelliptic X)
    (hf : ∀ i, (fixedPoints h ∩ range (P.curves i).path).Nonempty) :
    ∃ t : Triple, ∀ i (s : AddCircle (period (thetaHexagon l) i)),
      h.ι (M.map (cuffParam (thetaHexagon l) i s)) =
        M.map (paired (thetaHexagon l) t i s) := by
  classical
  have hmark (i : Fin 3) : ∃ r : ℝ, cuffPoint M i r ∈ fixedPoints h := by
    obtain ⟨p, hp, hc⟩ := hf i
    rw [← marked_cuff_range M i] at hc
    obtain ⟨s, rfl⟩ := hc
    obtain ⟨r, rfl⟩ := QuotientAddGroup.mk_surjective s
    exact ⟨r, hp⟩
  choose o ho using hmark
  exact ⟨fun i => 2 * o i, fold_at_fixed_coordinate M h o ho⟩

end Bolza.PeakRegular.FaceThetaCuffFold
