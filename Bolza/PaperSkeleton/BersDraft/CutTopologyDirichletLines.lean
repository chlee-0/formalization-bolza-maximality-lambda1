/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.CutTopologyDirichletCuffs
public import Bolza.HyperbolicPolygons.Hexagon
import Bolza.PaperSkeleton.MetricPants.LorentzCuffLine
import Bolza.PaperSkeleton.BersDraft.CutTopologyCuffWidth
import Mathlib.Tactic.Group
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.CutTopologyDirichletLines

open Set Model Geodesics ClosedGeodesics Straightening.Carriers
open CutTopologyCuffAxes CutTopologyCuffWidth CutTopologyDirichletCuffs
open HyperbolicPolygons.Lines HyperbolicPolygons.Hexagon
open ThinPartNativeDirichlet ThinPartNativeHalfspaces
open MetricPants.LorentzCuffLine
open scoped UpperHalfPlane Topology

variable {X : Surface} {c : Fin 3 → SimpleGeodesic X}

private theorem exists_line_of_axis {g : X.group} (a : AxisData X g) :
    ∃ L : GeodesicLine, L.carrier = carrier g := by
  let e := ThinPartUniformizingAction.nativeSL2 a.matrix
  obtain ⟨L, hL⟩ := lorentz_image_vertical e
  refine ⟨L, hL.trans ?_⟩
  rw [← axisCarrier_eq_carrier a]
  ext z
  rw [mem_axisCarrier_iff a]
  constructor
  · rintro ⟨w, hw, rfl⟩
    change (e.symm (e w)).re = 0
    rw [e.symm_apply_apply]
    exact hw
  · intro hz
    exact ⟨e.symm z, hz, e.apply_symm_apply z⟩

private theorem exists_meeting_line {A : CuffAxes c} {K : Set ℍ} (p : meetingCuffs A K) :
    ∃ L : GeodesicLine, L.carrier = p.val.2 := by
  obtain ⟨g, hg⟩ := p.property.1
  have hn : g * A.element p.val.1 * g⁻¹ ≠ 1 := by
    intro h
    apply (A.primitive p.val.1).1
    calc
      A.element p.val.1 = g⁻¹ * (g * A.element p.val.1 * g⁻¹) * g := by group
      _ = 1 := by rw [h]; simp
  obtain ⟨a⟩ := axisData_nonempty X _ hn
  obtain ⟨L, hL⟩ := exists_line_of_axis a
  exact ⟨L, hL.trans hg.symm⟩

@[no_expose] def meetingLine {A : CuffAxes c} {K : Set ℍ} (p : meetingCuffs A K) : GeodesicLine :=
  (exists_meeting_line p).choose

theorem meetingLine_carrier {A : CuffAxes c} {K : Set ℍ} (p : meetingCuffs A K) :
    (meetingLine p).carrier = p.val.2 := (exists_meeting_line p).choose_spec

private theorem disjoint_normalized (A : CuffAxes c) {r : ℝ} (hr : 0 < r)
    (hs : Separated A r) (i j : Fin 3) (g k : X.group)
    (hne : carrier (g * A.element i * g⁻¹) ≠ carrier (k * A.element j * k⁻¹)) :
    Disjoint (carrier (g * A.element i * g⁻¹)) (carrier (k * A.element j * k⁻¹)) := by
  let e : ℍ ≃ᵢ ℍ := g
  let d : X.group := g⁻¹ * k
  have h₁ : carrier (g * A.element i * g⁻¹) = e '' carrier (A.element i) := carrier_conj g _
  have h₂ : carrier (k * A.element j * k⁻¹) = e '' carrier (d * A.element j * d⁻¹) := by
    change carrier (k * A.element j * k⁻¹) = (g : ℍ ≃ᵢ ℍ) '' _
    rw [← carrier_conj]
    congr 1
    dsimp [d]
    group
  have hne' : carrier (A.element i) ≠ carrier (d * A.element j * d⁻¹) := by
    intro he
    apply hne
    rw [h₁, h₂, he]
  have hd : Disjoint (carrier (A.element i)) (carrier (d * A.element j * d⁻¹)) := by
    apply Set.disjoint_left.mpr
    intro z hz₁ hz₂
    have h := hs i j d hne' z hz₁ z hz₂
    rw [dist_self] at h
    exact (not_le_of_gt (mul_pos (by norm_num) hr)) h
  rw [h₁, h₂]
  exact (Set.disjoint_image_iff e.injective).mpr hd

/-- The walls do not cross. Different labels are disjoint by projection,
and distinct lifts of the same label are separated by the cuff collars. -/
theorem meetingLine_pairwise_disjoint (A : CuffAxes c) (K : Set ℍ)
    (hd : Pairwise fun i j => Disjoint (range (c i).path) (range (c j).path)) :
    Pairwise (fun (p q : meetingCuffs A K) => Disjoint (meetingLine p).carrier (meetingLine q).carrier) := by
  obtain ⟨r, hr, hs⟩ := exists_width A hd
  intro p q hpq
  rw [meetingLine_carrier, meetingLine_carrier]
  obtain ⟨g, hg⟩ := p.property.1
  obtain ⟨k, hk⟩ := q.property.1
  by_cases hlabel : p.val.1 = q.val.1
  · have hcar : p.val.2 ≠ q.val.2 := fun h => hpq (Subtype.ext (Prod.ext hlabel h))
    rw [hg, hk] at hcar ⊢
    exact disjoint_normalized A hr hs _ _ g k hcar
  · rw [hg, hk]
    apply Set.disjoint_left.mpr
    intro z hzg hzk
    exact Set.disjoint_left.mp (hd hlabel)
      (projected_translate A p.val.1 g ▸ mem_image_of_mem X.projection hzg)
      (projected_translate A q.val.1 k ▸ mem_image_of_mem X.projection hzk)

/-- Each cuff trace in the cell is a convex affine slice in the explicit
coordinates of the Dirichlet construction. -/
theorem cell_trace_image (x : ℍ) (L : GeodesicLine) :
    coordinates '' (cell X.group x ∩ L.carrier) =
      (coordinates '' cell X.group x) ∩ {p | affineScore L p = 0} := by
  ext p
  constructor
  · rintro ⟨w, ⟨hw, hL⟩, rfl⟩
    exact ⟨mem_image_of_mem _ hw, (carrier_iff_equation L w).mp hL⟩
  · rintro ⟨⟨w, hw, rfl⟩, hL⟩
    exact ⟨w, ⟨hw, (carrier_iff_equation L w).mpr hL⟩, rfl⟩

end Bolza.PaperSkeleton.BersDraft.CutTopologyDirichletLines
