/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.R2TriangleMap.TauCetiBolzaWitness
public import Bolza.NativeEulerBranchCover
import Mathlib.Tactic.FinCases

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BolzaFN.C7Theta.BranchMarks

open Reference (surface)
open R2TriangleMap.TauCetiBolzaWitness (bolzaWitness)
open SphereMarking (Ambient Sphere axis lineHomeomorph six_marks)

/-- The sphere map of the actual fixed Bolza carrier. -/
def quotientMap : (surface bolzaWitness).carrier → Sphere := SphereMarking.surface

theorem quotient_fiber (p : (surface bolzaWitness).carrier) :
    quotientMap ⁻¹' {quotientMap p} = {p, GlobalReciprocal.hyperelliptic p} :=
  SphereMarking.surface_fiber p

theorem fixed_iff_marked (p : (surface bolzaWitness).carrier) :
    GlobalReciprocal.hyperelliptic p = p ↔
      quotientMap p ∈ NativeEulerBranchCover.branchValues := by
  have h := (HyperellipticQuotient.projection_fiber (p : GluedCurve.Space)).trans
    (SphereMarking.surface_fiber (p : GluedCurve.Space)).symm
  constructor
  · intro hp
    exact (SphereMarking.singleton_axis_values p).mp
      (h.symm.trans ((HyperellipticQuotient.singleton_fiber p).mpr hp))
  · intro hp
    exact (HyperellipticQuotient.singleton_fiber p).mp
      (h.trans ((SphereMarking.singleton_axis_values p).mpr hp))

theorem marked_cover : IsCoveringMapOn quotientMap NativeEulerBranchCover.branchValuesᶜ :=
  NativeEulerBranchCover.covering_away_from_branches

/-- The cut labels 0, 2, 4 form the positive face N, E₁, E₂.
The opposite labels 3, 5, 1 are S, E₃, E₄, respectively. -/
def label (j : Fin 6) : Sphere :=
  lineHomeomorph ((![↑(0 : ℂ), ↑(-Complex.I), ↑(1 : ℂ), OnePoint.infty,
    ↑Complex.I, ↑(-1 : ℂ)] : Fin 6 → OnePoint ℂ) j)

theorem label_axis (j : Fin 6) :
    (label j : Ambient) = ![axis 2, -axis 1, axis 0, -axis 2, axis 1, -axis 0] j := by
  fin_cases j
  · exact six_marks.1
  · exact six_marks.2.2.2.2.2
  · exact six_marks.2.2.1
  · exact six_marks.2.1
  · exact six_marks.2.2.2.2.1
  · exact six_marks.2.2.2.1

theorem range_label : Set.range label = NativeEulerBranchCover.branchValues := by
  ext q
  constructor
  · rintro ⟨j, rfl⟩
    fin_cases j
    · exact ⟨2, Or.inl (label_axis 0)⟩
    · exact ⟨1, Or.inr (label_axis 1)⟩
    · exact ⟨0, Or.inl (label_axis 2)⟩
    · exact ⟨2, Or.inr (label_axis 3)⟩
    · exact ⟨1, Or.inl (label_axis 4)⟩
    · exact ⟨0, Or.inr (label_axis 5)⟩
  · rintro ⟨j, h | h⟩
    · fin_cases j
      · exact ⟨2, Subtype.ext ((label_axis 2).trans h.symm)⟩
      · exact ⟨4, Subtype.ext ((label_axis 4).trans h.symm)⟩
      · exact ⟨0, Subtype.ext ((label_axis 0).trans h.symm)⟩
    · fin_cases j
      · exact ⟨5, Subtype.ext ((label_axis 5).trans h.symm)⟩
      · exact ⟨1, Subtype.ext ((label_axis 1).trans h.symm)⟩
      · exact ⟨3, Subtype.ext ((label_axis 3).trans h.symm)⟩

end Bolza.PaperSkeleton.BolzaFN.C7Theta.BranchMarks
