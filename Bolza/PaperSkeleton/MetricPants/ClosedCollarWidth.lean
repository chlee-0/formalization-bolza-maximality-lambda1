/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.MetricPants.ProjectedRadialTail
public import Bolza.PaperSkeleton.MetricPants.EndComparison

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.MetricPants.ClosedCollarWidth

open Set Topology Model Theta
open MetricPants.ActualCollars MetricPants.EndComparison MetricPants.LiftedSides
open MetricPants.CutCollarLift MetricPants.CutClosedCollar MetricPants.ProjectedRadialTail
open scoped UpperHalfPlane

variable {X : GenusTwo} {l : Lengths} {D : PantsDecomposition X l}
variable {A : Collars D} {b : Bool} {z : ℍ}
variable {hz : X.val.projection z ∈ D.side b} {q : Adjacent A b}

def collarFoot (T : InwardLift hz q) (R : Width) (hR : R.val < A.width) (θ : UnitAddCircle) :
    Cut A b z :=
  closedCollar T hR (⟨0, le_rfl, R.property.le⟩, θ)

def widenCoord {r R : ℝ} (hle : r ≤ R) (u : Icc (0 : ℝ) r × UnitAddCircle) :
    Icc (0 : ℝ) R × UnitAddCircle :=
  (⟨u.1.val, u.1.property.1, u.1.property.2.trans hle⟩, u.2)

/-- Enlarging a coordinate's allowed radial interval preserves the
represented point in the actual signed collar. -/
theorem closedCollar_widen (T : InwardLift hz q) {r R : ℝ} (hr : r < A.width) (hR : R < A.width)
    (hle : r ≤ R) (u : Icc (0 : ℝ) r × UnitAddCircle) :
    closedCollar T hR (widenCoord hle u) = closedCollar T hr u := by
  obtain ⟨⟨ρ, t⟩, rfl⟩ := (period_quotient (R := r)).surjective u
  have hp : rawPoint T ρ.val t ∈ closure (piece X.val (D.side b) z) := by
    rcases ρ.property.1.eq_or_lt with hzero | hpos
    · rw [← hzero]
      exact (T.boundary.incident (rawPoint_zero T t)).1
    · exact subset_closure (rawPoint_mem_piece T hpos (ρ.property.2.trans_lt hr) t)
  let w : closure (piece X.val (D.side b) z) := ⟨rawPoint T ρ.val t, hp⟩
  let ρ' : Icc (0 : ℝ) R := ⟨ρ.val, ρ.property.1, ρ.property.2.trans hle⟩
  change closedCollar T hR (ρ', (t : UnitAddCircle)) = closedCollar T hr (ρ, (t : UnitAddCircle))
  exact (closedCollar_eq_cutProject_rawPoint T hR ρ' t w rfl).trans
    (closedCollar_eq_cutProject_rawPoint T hr ρ t w rfl).symm

theorem collarFoot_widen (T : InwardLift hz q) (r R : Width) (hr : r.val < A.width)
    (hR : R.val < A.width) (hle : r.val ≤ R.val) (θ : UnitAddCircle) :
    collarFoot T R hR θ = collarFoot T r hr θ := by
  unfold collarFoot
  exact closedCollar_widen T hr hR hle (⟨0, le_rfl, r.property.le⟩, θ)

end Bolza.PaperSkeleton.MetricPants.ClosedCollarWidth
