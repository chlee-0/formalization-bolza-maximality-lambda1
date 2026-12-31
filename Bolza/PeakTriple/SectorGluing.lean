/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PeakTriple.CutRim
public import Bolza.PeakTriple.SquareRim
import Mathlib.Tactic.Choose

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PeakTriple.SectorGluing

open Set Topology Metric TauCeti Bornology
open Bolza.PaperSkeleton.MetricPants.PlanarCrosscutExhaustion.Domain
open AnnularCut AnnularHull
open ModelSector SectorDisk SectorRim

private def hull (P : Cut) (i s : Bool) : Set ℂ := filledHull (sectorRim P i s)

private def rimPoint (P : Cut) (i s : Bool) (j : Fin 4) (t : unitInterval) : hull P i s :=
  ⟨CutRim.edge P i s j t, subset_filledHull (CutRim.edge_on_rim P i s j t)⟩

private theorem square_closed : IsClosed square :=
  (isClosed_Icc.preimage Complex.continuous_re).inter (isClosed_Icc.preimage Complex.continuous_im)

private def modelPoint (j : Fin 4) (t : unitInterval) : square :=
  ⟨SquareRim.side j t, (frontier_subset_closure.trans square_closed.closure_eq.subset)
    (SquareRim.side_mem j t)⟩

private theorem exists_squares (P : Cut) (i : Bool) (hj : ∀ s, IsJordanCurve (sectorRim P i s)) :
    ∃ G : ∀ s, hull P i s ≃ₜ square, ∀ s j t, G s (rimPoint P i s j t) = modelPoint j t := by
  obtain ⟨B⟩ := square_disk
  have h (s : Bool) : ∃ G : hull P i s ≃ₜ square,
      ∀ j t, G (rimPoint P i s j t) = modelPoint j t := by
    obtain ⟨A⟩ := jordan_disk (hj s)
    obtain ⟨G, hG⟩ := extend_marking A B (CutRim.marking P i s) SquareRim.square_marking
    refine ⟨G, fun j t => ?_⟩
    let q := (CutRim.marking P i s).edge j t
    let x : hull P i s := ⟨q.val, A.rim_subset q.property⟩
    have hx : rimPoint P i s j t = x := Subtype.ext (CutRim.marking_val P i s j t).symm
    apply Subtype.ext
    change (G (rimPoint P i s j t)).val = SquareRim.side j t
    rw [hx]
    exact (hG j t).trans (SquareRim.square_marking_val j t)
  choose G hG using h
  exact ⟨G, hG⟩

end Bolza.PeakTriple.SectorGluing
