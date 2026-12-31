/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BolzaFN.C7Theta.QuarterSlit
public import Bolza.PaperSkeleton.BolzaFN.C7Theta.EdgeZero

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BolzaFN.C7Theta.MatchingCuffs

open Set
open Reference (surface)
open R2TriangleMap.TauCetiBolzaWitness (bolzaWitness)
open SpectralTrace.BolzaTriangleGeometryNormalizer (orientedGroup)
open WPNativeBolzaEvaluation (systole)

theorem exists_base_slit : ∃ g : orientedGroup, CycleSlits.slit g = Matching.edge 0 := by
  obtain ⟨g, hg⟩ := QuarterSlit.exists_slit_eq_imaginary_segment
  exact ⟨g, hg.trans EdgeZero.edge_zero_eq.symm⟩

theorem exists_matching_cuffs :
    ∃ c : Fin 3 → Geodesics.SimpleGeodesic (surface bolzaWitness),
      (∀ i, (c i).length = systole) ∧
      ∀ i, range (c i).path = BranchMarks.quotientMap ⁻¹' Matching.edge i := by
  obtain ⟨g, hg⟩ := exists_base_slit
  exact CycleSlits.cuffs_of_base_slit g hg

end Bolza.PaperSkeleton.BolzaFN.C7Theta.MatchingCuffs
