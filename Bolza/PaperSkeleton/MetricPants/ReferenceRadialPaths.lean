/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.MetricPants.TrimmedCollarBands
public import Mathlib.Topology.Path

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.MetricPants.ReferenceRadialPaths

open Set Topology Model Theta
open MetricPants.ActualCollars MetricPants.EndComparison MetricPants.LiftedSides
open MetricPants.CutArcLift MetricPants.CutCollarLift MetricPants.CutClosedCollar
open MetricPants.CutCollarTails MetricPants.TrimmedCollarBands
open scoped UpperHalfPlane

variable {X : GenusTwo} {l : Lengths} {D : PantsDecomposition X l}
variable {A : Collars D} {b : Bool} {z : ℍ}
variable {hz : X.val.projection z ∈ D.side b} {q : Adjacent A b} {R : ℝ}

def foot (T : InwardLift hz q) (hR : R < A.width) (δ : Width) (hδ : δ.val ≤ R)
    (θ : UnitAddCircle) : Cut A b z :=
  closedCollar T hR (⟨0, le_rfl, δ.property.le.trans hδ⟩, θ)

def contact (T : InwardLift hz q) (hR : R < A.width) (δ : Width) (hδ : δ.val ≤ R)
    (θ : UnitAddCircle) : Cut A b z :=
  closedCollar T hR (⟨δ.val, δ.property.le, hδ⟩, θ)

theorem foot_mem_boundary (T : InwardLift hz q) (hR : R < A.width) (δ : Width)
    (hδ : δ.val ≤ R) (θ : UnitAddCircle) : foot T hR δ hδ θ ∈ signedBoundary hz q :=
  closedCollar_boundary T hR _ rfl

def ray (T : InwardLift hz q) (hR : R < A.width) (δ : Width) (θ : UnitAddCircle) :
    Set (Cut A b z) :=
  closedCollar T hR '' {u : Icc (0 : ℝ) R × UnitAddCircle | u.1.val ≤ δ.val ∧ u.2 = θ}

theorem contact_mem_ray (T : InwardLift hz q) (hR : R < A.width) (δ : Width)
    (hδ : δ.val ≤ R) (θ : UnitAddCircle) : contact T hR δ hδ θ ∈ ray T hR δ θ :=
  ⟨(⟨δ.val, δ.property.le, hδ⟩, θ), ⟨le_rfl, rfl⟩, rfl⟩

theorem ray_subset_band (T : InwardLift hz q) (hR : R < A.width) (δ : Width) (θ : UnitAddCircle) :
    ray T hR δ θ ⊆ closedBand T hR δ.val := by
  rintro _ ⟨u, hu, rfl⟩
  exact ⟨u, hu.1, rfl⟩

theorem ray_angle_eq (T : InwardLift hz q) (hR : R < A.width) (δ : Width)
    {θ φ : UnitAddCircle} {w : Cut A b z} (hw : w ∈ ray T hR δ θ) (hw' : w ∈ ray T hR δ φ) :
    θ = φ := by
  obtain ⟨u, hu, he⟩ := hw
  obtain ⟨v, hv, he'⟩ := hw'
  have huv := (closedCollar_embedding T hR).isEmbedding.injective (he.trans he'.symm)
  exact hu.2.symm.trans ((congrArg (fun u : Icc (0 : ℝ) R × UnitAddCircle => u.2) huv).trans hv.2)

def radialParam (δ : Width) (hδ : δ.val ≤ R) (s : unitInterval) : Icc (0 : ℝ) R :=
  ⟨δ.val * s.val, mul_nonneg δ.property.le s.property.1,
    (mul_le_of_le_one_right δ.property.le s.property.2).trans hδ⟩

def radialPath (T : InwardLift hz q) (hR : R < A.width) (δ : Width) (hδ : δ.val ≤ R)
    (θ : UnitAddCircle) : Path (foot T hR δ hδ θ) (contact T hR δ hδ θ) where
  toFun s := closedCollar T hR (radialParam δ hδ s, θ)
  continuous_toFun :=
    (closedCollar_embedding T hR).continuous.comp
      (((continuous_const.mul continuous_subtypeVal).subtype_mk _).prodMk continuous_const)
  source' := congrArg (closedCollar T hR) (Prod.ext (Subtype.ext (mul_zero _)) rfl)
  target' := congrArg (closedCollar T hR) (Prod.ext (Subtype.ext (mul_one _)) rfl)

theorem radialPath_injective (T : InwardLift hz q) (hR : R < A.width) (δ : Width)
    (hδ : δ.val ≤ R) (θ : UnitAddCircle) :
    Function.Injective (radialPath T hR δ hδ θ) := by
  intro s t he
  have he' : closedCollar T hR (radialParam δ hδ s, θ) =
      closedCollar T hR (radialParam δ hδ t, θ) := he
  have hargs := (closedCollar_embedding T hR).isEmbedding.injective he'
  have hr : δ.val * s.val = δ.val * t.val :=
    congrArg (fun u : Icc (0 : ℝ) R × UnitAddCircle => u.1.val) hargs
  exact Subtype.ext (mul_left_cancel₀ (ne_of_gt δ.property) hr)

theorem radialPath_range (T : InwardLift hz q) (hR : R < A.width) (δ : Width)
    (hδ : δ.val ≤ R) (θ : UnitAddCircle) :
    range (radialPath T hR δ hδ θ) ⊆ ray T hR δ θ := by
  rintro _ ⟨t, rfl⟩
  exact ⟨(radialParam δ hδ t, θ), ⟨mul_le_of_le_one_right δ.property.le t.property.2, rfl⟩, rfl⟩

theorem radialPath_range_interior_or_foot (T : InwardLift hz q) (hR : R < A.width) (δ : Width)
    (hδ : δ.val ≤ R) (θ : UnitAddCircle) {w : Cut A b z} (hw : w ∈ range (radialPath T hR δ hδ θ)) :
    w ∈ cutInterior X.val (piece X.val (D.side b) z) ∨ w = foot T hR δ hδ θ := by
  obtain ⟨t, rfl⟩ := hw
  by_cases ht : t = 0
  · subst t
    exact Or.inr (radialPath T hR δ hδ θ).source
  · have hpos : 0 < t.val :=
      lt_of_le_of_ne t.property.1 (fun he => ht (Subtype.ext he.symm))
    exact Or.inl (closedCollar_positive T hR (radialParam δ hδ t, θ) (mul_pos δ.property hpos))

end Bolza.PaperSkeleton.MetricPants.ReferenceRadialPaths
