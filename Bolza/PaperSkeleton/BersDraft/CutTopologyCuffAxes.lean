/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.FiniteTraces.Realization
public import Bolza.PaperSkeleton.MetricPants.FermiStrips

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.CutTopologyCuffAxes

open Set Model Geodesics ClosedGeodesics ClosedGeodesicsLoops
open Straightening.Carriers Straightening.AxisTranslations Straightening.SimpleGeodesics
open FiniteTraces.Realization MetricPants.FermiStrips
open scoped UpperHalfPlane

/-- The deck representatives and Fermi charts of three cuffs before cutting. -/
structure CuffAxes {X : Surface} (c : Fin 3 → SimpleGeodesic X) where
  element : Fin 3 → X.group
  primitive : ∀ i, Primitive (element i)
  noCrossing : ∀ i (k : X.group), ¬ Crosses (element i) (k * element i * k⁻¹)
  represents : ∀ i, Represents X (element i) (c i).path
  length : ∀ i, (c i).length = translationLength X (element i)
  axis : ∀ i, AxisData X (element i)

theorem exists_cuffAxes {X : Surface} (c : Fin 3 → SimpleGeodesic X) : Nonempty (CuffAxes c) := by
  classical
  choose g hg hc hr hl using fun i => simpleGeodesic_class X (c i)
  exact ⟨⟨g, hg, hc, hr, hl, fun i => Classical.choice (axisData_nonempty X _ (hg i).1)⟩⟩

variable {X : Surface} {c : Fin 3 → SimpleGeodesic X}

theorem projected_carrier (A : CuffAxes c) (i : Fin 3) :
    X.projection '' carrier (A.element i) = range (c i).path := by
  rw [path_range_eq_periodic_range (c i)]
  exact (simpleGeodesic_range_eq_projected_carrier (c i) (A.axis i)
    (A.represents i) (A.length i)).symm

theorem projected_translate (A : CuffAxes c) (i : Fin 3) (k : X.group) :
    X.projection '' carrier (k * A.element i * k⁻¹) = range (c i).path := by
  have hproj : (fun z : ℍ => X.projection ((k : ℍ ≃ᵢ ℍ) z)) = X.projection :=
    funext (projection_invariant X k)
  rw [carrier_conj, image_image, hproj, projected_carrier A i]

theorem axis_at (A : CuffAxes c) (i : Fin 3) (t : ℝ) :
    chart (A.axis i) (0, t) ∈ carrier (A.element i) :=
  (chart_carrier _ _).mpr rfl

theorem translate_axis_at (A : CuffAxes c) (i : Fin 3) (k : X.group) (t : ℝ) :
    (k : ℍ ≃ᵢ ℍ) (chart (A.axis i) (0, t)) ∈ carrier (k * A.element i * k⁻¹) := by
  rw [carrier_conj]
  exact mem_image_of_mem _ (axis_at A i t)

end Bolza.PaperSkeleton.BersDraft.CutTopologyCuffAxes
