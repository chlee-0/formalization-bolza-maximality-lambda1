/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.MetricPants.FermiStrips
public import Bolza.PaperSkeleton.MetricPants.LiftedSides
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.MetricPants.ActualCollars

open Set Metric Topology Model Theta ClosedGeodesics ClosedGeodesicsAxis ClosedGeodesicsLoops
open Straightening.Carriers Straightening.Simplicity
open MetricPants.CuffLifts MetricPants.FermiStrips MetricPants.LiftedSides
open ThinPartFermi (Plane)
open scoped UpperHalfPlane

variable {X : GenusTwo} {l : Lengths} {D : PantsDecomposition X l}

/-- Fermi collars on all three actual cuffs with a common positive width. -/
structure Collars (D : PantsDecomposition X l) where
  deck : Generators D
  axis : ∀ i, AxisData X.val (deck.element i)
  width : ℝ
  positive : 0 < width
  separated : ∀ i j (k m : X.val.group),
    carrier (k * deck.element i * k⁻¹) ≠ carrier (m * deck.element j * m⁻¹) →
    ∀ z ∈ carrier (k * deck.element i * k⁻¹), ∀ w ∈ carrier (m * deck.element j * m⁻¹),
      2 * width ≤ dist z w

theorem collars_exist (D : PantsDecomposition X l) : Nonempty (Collars D) := by
  classical
  obtain ⟨G⟩ := generators_exist D
  let a (i : Fin 3) : AxisData X.val (G.element i) :=
    Classical.choice (axisData_nonempty X.val _ (G.primitive i).1)
  obtain ⟨ε, hε, hs⟩ := common_separation G a
  refine ⟨⟨G, a, ε / 2, by positivity, ?_⟩⟩
  intro i j k m hne z hz w hw
  rw [show 2 * (ε / 2) = ε by ring]
  exact hs i j k m hne z hz w hw

private theorem carrier_at (A : Collars D) (i : Fin 3) (k : X.val.group) (t : ℝ) :
    (k : ℍ ≃ᵢ ℍ) (chart (A.axis i) (0, t)) ∈ carrier (k * A.deck.element i * k⁻¹) := by
  rw [carrier_conj]
  exact mem_image_of_mem _ ((chart_carrier _ _).mpr rfl)

theorem label_of_carrier_eq (A : Collars D) {i j : Fin 3} {k m : X.val.group}
    (he : carrier (k * A.deck.element i * k⁻¹) = carrier (m * A.deck.element j * m⁻¹)) :
    i = j := by
  by_contra hne
  let z := (k : ℍ ≃ᵢ ℍ) (chart (A.axis i) (0, 0))
  have hi : X.val.projection z ∈ range (D.curves i).path := by
    change z ∈ X.val.projection ⁻¹' range (D.curves i).path
    rw [preimage_cuff A.deck]
    exact mem_iUnion.mpr ⟨k, carrier_at A i k 0⟩
  have hj : X.val.projection z ∈ range (D.curves j).path := by
    change z ∈ X.val.projection ⁻¹' range (D.curves j).path
    rw [preimage_cuff A.deck]
    exact mem_iUnion.mpr ⟨m, he ▸ carrier_at A i k 0⟩
  exact Set.disjoint_left.mp (D.disjoint hne) hi hj

/-- The only identifications in the open Fermi cylinders are the
integer shifts in the angular coordinate of the same cuff. -/
theorem projected_chart_eq (A : Collars D) {i j : Fin 3} {u v : Plane}
    (hu : |u.1| < A.width) (hv : |v.1| < A.width)
    (h : X.val.projection (chart (A.axis i) u) = X.val.projection (chart (A.axis j) v)) :
    i = j ∧ u.1 = v.1 := by
  obtain ⟨k, hk⟩ := (projection_eq_iff_deck X.val _ _).mp h
  let f : ℍ ≃ᵢ ℍ := k
  let x := f (chart (A.axis i) (0, u.2))
  let y := chart (A.axis j) (0, v.2)
  have he : carrier (k * A.deck.element i * k⁻¹) = carrier (1 * A.deck.element j * 1⁻¹) := by
    by_contra hne
    have hx : x ∈ carrier (k * A.deck.element i * k⁻¹) := carrier_at A i k u.2
    have hy : y ∈ carrier (1 * A.deck.element j * 1⁻¹) := by
      simpa using carrier_at A j 1 v.2
    have hs := A.separated i j k 1 hne x hx y hy
    have ht := dist_triangle x (chart (A.axis j) v) y
    have hd₁ : dist x (chart (A.axis j) v) = |u.1| := by
      rw [← hk, dist_comm]
      change dist (f (chart (A.axis i) u)) (f (chart (A.axis i) (0, u.2))) = _
      rw [f.dist_eq]
      exact radial_distance _ u.1 u.2
    have hd₂ : dist (chart (A.axis j) v) y = |v.1| := by
      change dist (chart (A.axis j) (v.1, v.2)) (chart (A.axis j) (0, v.2)) = _
      exact radial_distance _ _ _
    linarith
  have hij := label_of_carrier_eq A he
  subst j
  rw [carrier_conj] at he
  simp only [one_mul, inv_one, mul_one] at he
  obtain ⟨n, rfl⟩ := (A.deck.primitive i).2 k he
  have hkv : chart (A.axis i) (u.1, u.2 + (n : ℝ)) = chart (A.axis i) v :=
    (chart_add_int (A.axis i) u.1 u.2 n).trans hk
  have huv : (u.1, u.2 + (n : ℝ)) = v := (chart (A.axis i)).injective hkv
  have hrs := congrArg (fun p : Plane => p.1) huv
  exact ⟨rfl, hrs⟩

def halfImage (A : Collars D) (r : ℝ) (q : Fin 3 × Bool) : Set X.val.carrier :=
  X.val.projection '' half (A.axis q.1) r q.2

def tubeImage (A : Collars D) (r : ℝ) (i : Fin 3) : Set X.val.carrier :=
  X.val.projection '' (chart (A.axis i) '' (Ioo (-r) r ×ˢ (univ : Set ℝ)))

theorem halfImage_open (A : Collars D) (r : ℝ) (q : Fin 3 × Bool) :
    IsOpen (halfImage A r q) := projection_open X.val _ (half_open _ _ _)

theorem halfImage_connected (A : Collars D) {r : ℝ} (hr : 0 < r) (q : Fin 3 × Bool) :
    IsConnected (halfImage A r q) :=
  (half_connected _ hr _).image _ (projection_continuous X.val).continuousOn

theorem norm_half_coord {r : ℝ} {s : Bool} {t : ℝ}
    (ht : t ∈ if s then Ioo 0 r else Ioo (-r) 0) : |t| < r := by
  cases s
  · change -r < t ∧ t < 0 at ht
    rw [abs_of_neg ht.2]
    linarith [ht.1]
  · change 0 < t ∧ t < r at ht
    simpa only [abs_of_pos ht.1] using ht.2

theorem halves_disjoint (A : Collars D) {r : ℝ} (hr : r ≤ A.width) :
    Pairwise (fun q q' => Disjoint (halfImage A r q) (halfImage A r q')) := by
  rintro ⟨i, s⟩ ⟨j, t⟩ hne
  apply Set.disjoint_left.mpr
  rintro _ ⟨_, ⟨u, hu, rfl⟩, rfl⟩ ⟨_, ⟨v, hv, rfl⟩, he⟩
  have hp := projected_chart_eq A ((norm_half_coord hu.1).trans_le hr)
    ((norm_half_coord hv.1).trans_le hr) he.symm
  obtain ⟨rfl, hx⟩ := hp
  have hst : s = t := by
    cases s <;> cases t
    · rfl
    · have hu' : u.1 < 0 := hu.1.2
      have hv' : 0 < v.1 := hv.1.1
      linarith
    · have hu' : 0 < u.1 := hu.1.1
      have hv' : v.1 < 0 := hv.1.2
      linarith
    · rfl
  exact hne (Prod.ext rfl hst)

theorem halfImage_no_cuff (A : Collars D) {r : ℝ} (hr : r ≤ A.width) (q : Fin 3 × Bool) :
    Disjoint (halfImage A r q) (⋃ i, range (D.curves i).path) := by
  apply Set.disjoint_left.mpr
  rintro _ ⟨_, ⟨u, hu, rfl⟩, rfl⟩ hw
  obtain ⟨i, hi⟩ := mem_iUnion.mp hw
  rw [← projected_carrier A.deck i, ← axisCarrier_eq_carrier (A.axis i)] at hi
  obtain ⟨_, ⟨t, rfl⟩, he⟩ := hi
  rw [← chart_axis] at he
  have hz : |((0, t) : Plane).1| < A.width := by simpa using A.positive
  have h := (projected_chart_eq A ((norm_half_coord hu.1).trans_le hr) hz he.symm).2
  have hne : u.1 ≠ 0 := by
    rcases q with ⟨i, s⟩
    cases s
    · exact (show u.1 < 0 from hu.1.2).ne
    · exact (show 0 < u.1 from hu.1.1).ne'
  exact hne h

theorem halfImage_one_side (A : Collars D) {r : ℝ} (hpos : 0 < r) (hr : r ≤ A.width)
    (q : Fin 3 × Bool) : ∃ b, halfImage A r q ⊆ D.side b := by
  have hsub : halfImage A r q ⊆ D.side false ∪ D.side true := by
    rw [D.complement]
    exact fun _ hx hy => Set.disjoint_left.mp (halfImage_no_cuff A hr q) hx hy
  rcases (halfImage_connected A hpos q).isPreconnected.subset_or_subset
    (D.openSide false) (D.openSide true) D.sides_disjoint hsub with h | h
  · exact ⟨false, h⟩
  · exact ⟨true, h⟩

theorem tubeImage_open (A : Collars D) (r : ℝ) (i : Fin 3) :
    IsOpen (tubeImage A r i) := projection_open X.val _
  ((chart (A.axis i)).isOpenMap _ (isOpen_Ioo.prod isOpen_univ))

theorem tubeImage_split (A : Collars D) {r : ℝ} (hr : 0 < r) (i : Fin 3) :
    tubeImage A r i = range (D.curves i).path ∪
      halfImage A r (i, false) ∪ halfImage A r (i, true) := by
  have hc : range (D.curves i).path = X.val.projection ''
      (chart (A.axis i) '' ({0} ×ˢ (univ : Set ℝ))) := by
    rw [← projected_carrier A.deck]
    congr 1
    ext z
    constructor
    · intro hz
      let p := (chart (A.axis i)).symm z
      have he : chart (A.axis i) p = z := (chart (A.axis i)).apply_symm_apply z
      exact ⟨p, ⟨(chart_carrier _ _).mp (he ▸ hz), mem_univ _⟩, he⟩
    · rintro ⟨⟨s, t⟩, ⟨hs, _⟩, rfl⟩
      exact (chart_carrier _ _).mpr hs
  unfold tubeImage halfImage half
  rw [hc]
  simp only [← Set.image_union]
  apply congrArg (Set.image X.val.projection)
  apply congrArg (Set.image (chart (A.axis i)))
  ext p
  have hp := hr
  simp only [mem_union, mem_prod, mem_singleton_iff, mem_Ioo, mem_univ, and_true]
  change (-r < p.1 ∧ p.1 < r) ↔
    (p.1 = 0 ∨ (-r < p.1 ∧ p.1 < 0)) ∨ (0 < p.1 ∧ p.1 < r)
  constructor
  · intro h
    rcases lt_trichotomy p.1 0 with hl | he | hg
    · exact Or.inl (Or.inr ⟨h.1, hl⟩)
    · exact Or.inl (Or.inl he)
    · exact Or.inr ⟨hg, h.2⟩
  · rintro ((he | hl) | hg)
    · rw [he]
      exact ⟨neg_lt_zero.mpr hp, hp⟩
    · exact ⟨hl.1, hl.2.trans hp⟩
    · exact ⟨(neg_lt_zero.mpr hp).trans hg.1, hg.2⟩

/-- A signed ambient cuff whose inward half-collar belongs to this piece. -/
def Adjacent (A : Collars D) (b : Bool) :=
  {q : Fin 3 × Bool // halfImage A A.width q ⊆ D.side b}

theorem halfImage_mono (A : Collars D) (q : Fin 3 × Bool) {r s : ℝ} (h : r ≤ s) :
    halfImage A r q ⊆ halfImage A s q := by
  apply image_mono
  apply image_mono
  intro u hu
  rcases q with ⟨i, c⟩
  cases c
  · exact ⟨⟨(neg_le_neg h).trans_lt hu.1.1, hu.1.2⟩, hu.2⟩
  · exact ⟨⟨hu.1.1, hu.1.2.trans_le h⟩, hu.2⟩

theorem adjacent_of_half_meets (A : Collars D) (b : Bool) {t : ℝ} (ht : t ≤ A.width)
    {q : Fin 3 × Bool} {x : X.val.carrier} (hx : x ∈ D.side b) (hx' : x ∈ halfImage A t q) :
    q ∈ {q : Fin 3 × Bool | halfImage A A.width q ⊆ D.side b} := by
  obtain ⟨c, hc⟩ := halfImage_one_side A A.positive le_rfl q
  have hb : c = b := by
    have hxc := hc (halfImage_mono A q ht hx')
    cases c <;> cases b
    · rfl
    · exact (Set.disjoint_left.mp D.sides_disjoint hxc hx).elim
    · exact (Set.disjoint_left.mp D.sides_disjoint hx hxc).elim
    · rfl
  exact hb ▸ hc

end Bolza.PaperSkeleton.MetricPants.ActualCollars
