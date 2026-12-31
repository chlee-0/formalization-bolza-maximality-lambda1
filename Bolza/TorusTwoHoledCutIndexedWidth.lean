/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.TorusTwoHoledCutIndexedAxes
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.TorusTwoHoledCutIndexedWidth

open Set PaperSkeleton.Model PaperSkeleton.Geodesics PaperSkeleton.ClosedGeodesicsLoops
open PaperSkeleton.Straightening.Carriers PaperSkeleton.Straightening.Simplicity
open PaperSkeleton.MetricPants.AxisSeparation PaperSkeleton.MetricPants.FermiStrips
open TorusTwoHoledCutIndexedAxes
open ThinPartFermi (Plane)
open scoped UpperHalfPlane

variable {n : ℕ} {X : Surface} {c : Fin n → SimpleGeodesic X}

/-- Separation is measured from each chosen axis to the translates of each chosen axis. -/
def Separated (A : CuffAxes c) (r : ℝ) : Prop :=
  ∀ (i j : Fin n) (k : X.group),
    carrier (A.element i) ≠ carrier (k * A.element j * k⁻¹) →
    ∀ z ∈ carrier (A.element i), ∀ w ∈ carrier (k * A.element j * k⁻¹), 2 * r ≤ dist z w

private theorem disjoint_carrier_translate (A : CuffAxes c)
    (hd : Pairwise (fun i j => Disjoint (range (c i).path) (range (c j).path)))
    (i j : Fin n) (k : X.group)
    (hne : carrier (A.element i) ≠ carrier (k * A.element j * k⁻¹)) :
    Disjoint (carrier (A.element i)) (carrier (k * A.element j * k⁻¹)) := by
  apply Set.disjoint_left.mpr
  intro z hz hw
  by_cases hij : i = j
  · subst j
    have hne1 : k * A.element i * k⁻¹ ≠ 1 := by
      intro he
      apply (A.primitive i).1
      calc
        A.element i = k⁻¹ * (k * A.element i * k⁻¹) * k := by group
        _ = 1 := by rw [he]; simp
    exact A.noCrossing i k ⟨(A.primitive i).1, hne1, hne, z, hz, hw⟩
  · have hi : X.projection z ∈ range (c i).path :=
      projected_carrier A i ▸ mem_image_of_mem X.projection hz
    have hj : X.projection z ∈ range (c j).path :=
      projected_translate A j k ▸ mem_image_of_mem X.projection hw
    exact Set.disjoint_left.mp (hd hij) hi hj

theorem exists_width [NeZero n] (A : CuffAxes c)
    (hd : Pairwise (fun i j => Disjoint (range (c i).path) (range (c j).path))) :
    ∃ r > 0, Separated A r := by
  classical
  choose R hR hsep using fun (i j : Fin n) =>
    @separated_translates X (A.element i) (A.element j) (A.axis i)
  let ε := Finset.univ.inf' (Finset.univ_nonempty (α := Fin n × Fin n))
    (fun ij => R ij.1 ij.2)
  have hε : 0 < ε := (Finset.lt_inf'_iff _).mpr fun ij _ => hR ij.1 ij.2
  refine ⟨ε / 2, half_pos hε, ?_⟩
  intro i j k hne z hz w hw
  have h := hsep i j k (disjoint_carrier_translate A hd i j k hne) z hz w hw
  have hεR : ε ≤ R i j := Finset.inf'_le _ (Finset.mem_univ (i, j))
  linarith only [h, hεR]

private theorem carrier_eq_of_chart_eq (A : CuffAxes c) {r : ℝ} (hs : Separated A r)
    {i j : Fin n} {u v : Plane} (hu : |u.1| < r) (hv : |v.1| < r)
    (k : X.group) (hk : (k : ℍ ≃ᵢ ℍ) (chart (A.axis i) u) = chart (A.axis j) v) :
    carrier (A.element j) = carrier (k * A.element i * k⁻¹) := by
  by_contra hne
  let f : ℍ ≃ᵢ ℍ := k
  let x := f (chart (A.axis i) (0, u.2))
  let y := chart (A.axis j) (0, v.2)
  have hsep := hs j i k hne y (axis_at A j v.2) x (translate_axis_at A i k u.2)
  have hd₁ : dist (chart (A.axis j) v) x = |u.1| := by
    rw [← hk]
    change dist (f (chart (A.axis i) u)) (f (chart (A.axis i) (0, u.2))) = _
    rw [f.dist_eq]
    exact radial_distance _ _ _
  have hd₂ : dist y (chart (A.axis j) v) = |v.1| := by
    rw [dist_comm]
    exact radial_distance _ _ _
  have htri := dist_triangle y (chart (A.axis j) v) x
  rw [hd₂, hd₁] at htri
  linarith only [hsep, htri, hu, hv]

private theorem label_eq_of_carrier_eq (A : CuffAxes c)
    (hd : Pairwise (fun i j => Disjoint (range (c i).path) (range (c j).path)))
    {i j : Fin n} (k : X.group)
    (he : carrier (A.element j) = carrier (k * A.element i * k⁻¹)) : i = j := by
  by_contra hij
  have hr : range (c j).path = range (c i).path := by
    rw [← projected_carrier A j, ← projected_translate A i k, he]
  have hz : (c j).path 0 ∈ range (c j).path := mem_range_self 0
  exact Set.disjoint_left.mp (hd hij) (hr ▸ hz) hz

/-- The projected strips only meet at integer angular translates of the same cuff. -/
theorem projected_chart_fiber (A : CuffAxes c)
    (hd : Pairwise (fun i j => Disjoint (range (c i).path) (range (c j).path)))
    {r : ℝ} (hs : Separated A r) {i j : Fin n} {u v : Plane} (hu : |u.1| < r) (hv : |v.1| < r)
    (h : X.projection (chart (A.axis i) u) = X.projection (chart (A.axis j) v)) :
    i = j ∧ ∃ n : ℤ, v = (u.1, u.2 + (n : ℝ)) := by
  obtain ⟨k, hk⟩ := (projection_eq_iff_deck X _ _).mp h
  have he := carrier_eq_of_chart_eq A hs hu hv k hk
  have hij := label_eq_of_carrier_eq A hd k he
  subst j
  rw [carrier_conj] at he
  obtain ⟨n, rfl⟩ := (A.primitive i).2 k he.symm
  refine ⟨rfl, n, (chart (A.axis i)).injective ?_⟩
  rw [chart_add_int]
  exact hk.symm

end Bolza.TorusTwoHoledCutIndexedWidth
