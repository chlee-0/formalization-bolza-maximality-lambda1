/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientBranchArc
public import Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientRegular
public import Mathlib.Topology.Covering.Basic

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientRegularCover

open Model Hyperelliptic HyperellipticQuotientBasic HyperellipticQuotientMetric
open HyperellipticQuotientOpen HyperellipticQuotientRegular HyperellipticQuotientBranchArc
open Metric Set Topology

variable {X : GenusTwo}

/-- The regular locus is the complement of the six branch values. -/
def regularValues (h : Hyperelliptic X) : Set (Space h) := (project h '' fixedPoints h)ᶜ

theorem project_regular_localHomeomorph (h : Hyperelliptic X) :
    IsLocalHomeomorphOn (project h) (project h ⁻¹' regularValues h) := by
  rw [isLocalHomeomorphOn_iff_isOpenEmbedding_restrict]
  intro x hx
  have hnonfix : h.ι x ≠ x :=
    fun he => hx ((project_mem_branch_values h x).2 he)
  letI := intrinsicFiniteMetric X.val
  obtain ⟨r, hr, _, _, ⟨e, he⟩, _⟩ := exists_regular_sheets h x hnonfix
  refine ⟨nativeBall X.val x r, (isOpen_nativeBall X.val x r).mem_nhds ?_, ?_⟩
  · exact mem_ball_self hr
  · let f : nativeBall X.val x r → Space h := fun w => (e w).val
    have hf : IsOpenEmbedding f :=
      isOpen_ball.isOpenEmbedding_subtypeVal.comp e.toHomeomorph.isOpenEmbedding
    have heq : f = (nativeBall X.val x r).domRestrict (project h) := funext he
    exact heq ▸ hf

/-- Removing the branch values turns the orbit projection into a covering. -/
theorem project_regular_covering (h : Hyperelliptic X) :
    IsCoveringMapOn (project h) (regularValues h) :=
  IsCoveringMapOn.of_isLocalHomeomorphOn (project_continuous h) (project_regular_localHomeomorph h)

end Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientRegularCover
