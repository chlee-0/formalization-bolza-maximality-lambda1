/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BolzaFN.Point
public import Bolza.PaperSkeleton.SurfaceTheta.Chart
public import Bolza.PaperSkeleton.SurfaceTheta.DoubleTrial.ClosedDoubleGeometry
public import Bolza.PaperSkeleton.WitnessComparison
public import Bolza.R2TriangleMap.TauCetiBolzaWitness
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! C7 at the reference surface. Unmarked isometry suffices here.
An oriented marking for a WP comparison is a separate target. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BolzaFN

open Model (GenusTwo Isometric systole)
open Reference (BolzaWitness surface)
open Theta (Triple ThetaDecomposition twist)
open ThetaFamily.Symmetry.ClosedDoubleFamily (closedDoubleFamily)
open ThetaFamily.Symmetry.SurfaceSymmetries (closedDouble_signed_permutation)
open ThetaFamily.Symmetry.IntegerTwists (closedDouble_integer_twist)
open R2TriangleMap.TauCetiBolzaWitness (bolzaWitness)

def C7 (B : BolzaWitness) : Prop :=
  Isometric (closedDoubleFamily point.lengths (twist point)).val (surface B)

/-- This environment uses fold s ↦ t - s. The external convention uses
s ↦ -t - s, handled by one simultaneous reflection. -/
theorem sign_isometry (e : ℝ) (he : e = 1 ∨ e = -1) :
    Isometric (closedDoubleFamily point.lengths (twist point)).val
      (closedDoubleFamily lengths (signed e)).val := by
  have h := closedDouble_signed_permutation lengths (twist point) (Equiv.refl _) e he
  have ht : (fun i => e * twist point ((Equiv.refl (Fin 3)) i)) = signed e := by
    rw [point_twist]
    funext i
    simp only [signed, one_mul]
  rw [ht] at h
  exact h

theorem of_signed {B : BolzaWitness} {e : ℝ} (he : e = 1 ∨ e = -1)
    (h : Isometric (surface B) (closedDoubleFamily lengths (signed e)).val) : C7 B :=
  (sign_isometry e he).trans h.symm

theorem C7.external_convention {B : BolzaWitness} (h : C7 B) :
    Isometric (closedDoubleFamily lengths (signed (-1))).val (surface B) :=
  (sign_isometry (-1) (Or.inr rfl)).symm.trans h

theorem C7.change_witness {B : BolzaWitness} (h : C7 B) (B' : BolzaWitness) : C7 B' :=
  WitnessComparison.isometric_to_surface B B' _ h

theorem C7.at_tauCeti {B : BolzaWitness} (h : C7 B) : C7 bolzaWitness :=
  h.change_witness bolzaWitness

theorem C7.reaches_center {B : BolzaWitness} (h : C7 B)
    (chart : HarmonicModel.HarmonicChart B) :
    SurfaceTheta.Chart.ReachesBall closedDoubleFamily B chart point :=
  Or.inl h

theorem C7.comparison {B : BolzaWitness} (h : C7 B) :
    SurfaceTheta.Chart.BolzaComparison closedDoubleFamily B point :=
  Or.inr h

/-- One equal-cuff representation at the reference. There is no claimed
twist value in this hypothesis. -/
def EqualCuffs (B : BolzaWitness) : Prop :=
  ∃ t : Triple, Isometric (surface B) (closedDoubleFamily lengths t).val

/-- An optional adapter if the full realization theorem is available. -/
theorem equalCuffs_of_cut {B : BolzaWitness} (X : GenusTwo)
    (hB : Isometric (surface B) X.val) (hcut : Nonempty (ThetaDecomposition X lengths))
    (hg : SurfaceTheta.DoubleTrial.ClosedDoubleGeometry.ClosedDoubleRealize) :
    EqualCuffs B := by
  obtain ⟨t, ht⟩ := hg X lengths hcut
  exact ⟨t, hB.trans ht⟩

end Bolza.PaperSkeleton.BolzaFN
