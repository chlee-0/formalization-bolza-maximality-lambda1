/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.MetricPants.FermiStrips
public import Bolza.PaperSkeleton.MetricPants.LiftedSides
import Bolza.PaperSkeleton.BersDraft.FiniteTraces.Realization
import Mathlib.Tactic.Group

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientSingleCuff

open Set Topology Model Geodesics ClosedGeodesics ClosedGeodesicsLoops
open Straightening.Carriers Straightening.SimpleGeodesics Straightening.Simplicity
open MetricPants.FermiStrips MetricPants.AxisSeparation MetricPants.LiftedSides
open FiniteTraces.Realization
open scoped UpperHalfPlane

/-- A positive-width Fermi strip for one simple cuff. Its axis projects
onto the whole cuff, and nonzero signed radii avoid that cuff. -/
structure CuffStrip {X : Surface} (c : SimpleGeodesic X) where
  deck : X.group
  axis : AxisData X deck
  radius : ℝ
  positive : 0 < radius
  axis_trace : X.projection '' carrier deck = range c.path
  off_axis : ∀ (s t : ℝ), |s| < radius → s ≠ 0 →
    X.projection (chart axis (s, t)) ∉ range c.path

private theorem disjoint_self_translate {X : Surface} {g : X.group}
    (hg : g ≠ 1) (hnocross : ∀ k : X.group, ¬ Crosses g (k * g * k⁻¹))
    (k : X.group) (hne : carrier g ≠ carrier (k * g * k⁻¹)) :
    Disjoint (carrier g) (carrier (k * g * k⁻¹)) := by
  have hkg : k * g * k⁻¹ ≠ 1 := by
    intro he
    apply hg
    calc
      g = k⁻¹ * (k * g * k⁻¹) * k := by group
      _ = 1 := by rw [he]; simp
  apply Set.disjoint_left.mpr
  intro z hz hw
  exact hnocross k ⟨hg, hkg, hne, z, hz, hw⟩

private theorem strip_avoids_axis {X : Surface} {g : X.group} (a : AxisData X g)
    (r : ℝ) (hsep : ∀ k : X.group, carrier g ≠ carrier (k * g * k⁻¹) →
      ∀ z ∈ carrier g, ∀ w ∈ carrier (k * g * k⁻¹), r ≤ dist z w)
    (s t : ℝ) (hs : |s| < r) (hne : s ≠ 0) :
    X.projection (chart a (s, t)) ∉ X.projection '' carrier g := by
  rintro ⟨w, hw, hproj⟩
  obtain ⟨k, hk⟩ := (projection_eq_iff_deck X _ _).mp hproj
  have ht : chart a (s, t) ∈ carrier (k * g * k⁻¹) := by
    rw [carrier_conj]
    exact ⟨w, hw, hk⟩
  have he : carrier g ≠ carrier (k * g * k⁻¹) := by
    intro he
    apply hne
    rw [← he] at ht
    exact (chart_carrier a (s, t)).mp ht
  have h₀ : chart a (0, t) ∈ carrier g := (chart_carrier a (0, t)).mpr rfl
  have h := hsep k he _ h₀ _ ht
  rw [dist_comm, radial_distance] at h
  exact (not_lt_of_ge h) hs

theorem exists_cuffStrip {X : Surface} (c : SimpleGeodesic X) : Nonempty (CuffStrip c) := by
  obtain ⟨g, hg, hnocross, hrep, hlen⟩ := simpleGeodesic_class X c
  obtain ⟨a⟩ := axisData_nonempty X g hg.1
  obtain ⟨r, hr, hsep⟩ := @separated_translates X g g a
  have he : X.projection '' carrier g = range c.path := by
    rw [path_range_eq_periodic_range]
    exact (simpleGeodesic_range_eq_projected_carrier c a hrep hlen).symm
  refine ⟨⟨g, a, r, hr, he, fun s t hs hzero => ?_⟩⟩
  rw [← he]
  exact strip_avoids_axis a r (fun k hn => hsep k (disjoint_self_translate hg.1 hnocross k hn))
    s t hs hzero

variable {X : Surface} {c : SimpleGeodesic X} (A : CuffStrip c)

/-- Both signs of an open single-cuff strip, projected to the surface. -/
def stripSide (b : Bool) : Set X.carrier := X.projection '' half A.axis A.radius b

def stripTube : Set X.carrier :=
  X.projection '' (chart A.axis '' (Ioo (-A.radius) A.radius ×ˢ (univ : Set ℝ)))

theorem stripSide_connected (b : Bool) : IsConnected (stripSide A b) :=
  (half_connected A.axis A.positive b).image _ (projection_continuous X).continuousOn

theorem stripTube_open : IsOpen (stripTube A) :=
  projection_open X _ ((chart A.axis).isOpenMap _ (isOpen_Ioo.prod isOpen_univ))

theorem trace_subset_stripTube : range c.path ⊆ stripTube A := by
  unfold stripTube
  rw [← A.axis_trace]
  apply image_mono
  intro z hz
  obtain ⟨u, rfl⟩ := (chart A.axis).surjective z
  have hzero := (chart_carrier A.axis u).mp hz
  exact ⟨u, ⟨by rw [hzero]; exact ⟨neg_lt_zero.mpr A.positive, A.positive⟩, mem_univ _⟩, rfl⟩

theorem stripSide_subset_compl (b : Bool) : stripSide A b ⊆ (range c.path)ᶜ := by
  rintro _ ⟨_, ⟨⟨s, t⟩, ⟨hs, _⟩, rfl⟩, rfl⟩
  cases b
  · change s ∈ Ioo (-A.radius) 0 at hs
    exact A.off_axis s t (abs_lt.mpr ⟨hs.1, hs.2.trans A.positive⟩) hs.2.ne
  · change s ∈ Ioo 0 A.radius at hs
    exact A.off_axis s t (abs_lt.mpr ⟨(neg_lt_zero.mpr A.positive).trans hs.1, hs.2⟩) hs.1.ne'

theorem stripTube_compl_subset :
    stripTube A ∩ (range c.path)ᶜ ⊆ stripSide A false ∪ stripSide A true := by
  rintro _ ⟨⟨_, ⟨⟨s, t⟩, ⟨hs, _⟩, rfl⟩, rfl⟩, hx⟩
  rcases lt_trichotomy s 0 with hneg | rfl | hpos
  · exact Or.inl ⟨_, ⟨(s, t), ⟨⟨hs.1, hneg⟩, mem_univ _⟩, rfl⟩, rfl⟩
  · apply (hx ?_).elim
    rw [← A.axis_trace]
    exact mem_image_of_mem _ ((chart_carrier A.axis (0, t)).mpr rfl)
  · exact Or.inr ⟨_, ⟨(s, t), ⟨⟨hpos, hs.2⟩, mem_univ _⟩, rfl⟩, rfl⟩

end Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientSingleCuff
