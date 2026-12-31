/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.CutMeshPlanarNormalChordAffine
public import Mathlib.Analysis.Normed.Module.Convex
public import Mathlib.Analysis.Convex.Topology
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.CutMeshPlanarNormalDiskChambers

open Set Metric Topology
open CutMeshPlanarNormalChordLine CutMeshPlanarNormalChordAffine

/-- The closed parallel band about a chord, clipped to the closed unit disk. -/
def closedBand (p q : ℂ) (r : ℝ) : Set ℂ :=
  closedBall 0 1 ∩ {z | |chordSide p q z| ≤ r}

def signedSide (p q : ℂ) (side : Bool) (z : ℂ) : ℝ :=
  if side then chordSide p q z else -chordSide p q z

/-- The complementary region with the specified signs at all bands. -/
def strictChamber {ι : Type*} (p q : ι → ℂ) (r : ι → ℝ) (side : ι → Bool) : Set ℂ :=
  closedBall 0 1 ∩ {z | ∀ i, r i < signedSide (p i) (q i) (side i) z}

private theorem signedSide_continuous (p q : ℂ) (b : Bool) : Continuous (signedSide p q b) := by
  cases b
  · exact (chordSide_continuous p q).neg
  · exact chordSide_continuous p q

private theorem signedSide_affine (p q x y : ℂ) (b : Bool) (a c : ℝ) (hac : a + c = 1) :
    signedSide p q b (a • x + c • y) = a * signedSide p q b x + c * signedSide p q b y := by
  have he := chordSide_affine_combination p q x y a c hac
  cases b
  · change -chordSide p q (a • x + c • y) =
      a * (-chordSide p q x) + c * (-chordSide p q y)
    rw [he] <;> ring
  · exact he

theorem strictChamber_convex {ι : Type*} (p q : ι → ℂ) (r : ι → ℝ) (s : ι → Bool) :
    Convex ℝ (strictChamber p q r s) := by
  intro x hx y hy a b ha hb hab
  refine ⟨(convex_closedBall (0 : ℂ) 1) hx.1 hy.1 ha hb hab, fun i => ?_⟩
  rw [signedSide_affine _ _ _ _ _ a b hab]
  have hpos : 0 < a * (signedSide (p i) (q i) (s i) x - r i) +
      b * (signedSide (p i) (q i) (s i) y - r i) := by
    by_cases h : 0 < a
    · exact add_pos_of_pos_of_nonneg (mul_pos h (sub_pos.mpr (hx.2 i)))
        (mul_nonneg hb (sub_nonneg.mpr (hy.2 i).le))
    · have hb' : 0 < b := by linarith
      exact add_pos_of_nonneg_of_pos (mul_nonneg ha (sub_nonneg.mpr (hx.2 i).le))
        (mul_pos hb' (sub_pos.mpr (hy.2 i)))
  have he : a * (signedSide (p i) (q i) (s i) x - r i) +
      b * (signedSide (p i) (q i) (s i) y - r i) =
      a * signedSide (p i) (q i) (s i) x + b * signedSide (p i) (q i) (s i) y - r i := by
    calc
      _ = a * signedSide (p i) (q i) (s i) x +
          b * signedSide (p i) (q i) (s i) y - (a + b) * r i := by ring
      _ = _ := by rw [hab, one_mul]
  rw [he] at hpos
  exact sub_pos.mp hpos

private theorem abs_gt_of_outside_bands {ι : Type*} {p q : ι → ℂ} {r : ι → ℝ} {z : ℂ}
    (hz : z ∈ closedBall (0 : ℂ) 1 \ ⋃ i, closedBand (p i) (q i) (r i)) (i : ι) :
    r i < |chordSide (p i) (q i) z| :=
  lt_of_not_ge (fun h => hz.2 (mem_iUnion.mpr ⟨i, hz.1, h⟩))

private theorem strictChamber_subset {ι : Type*} (p q : ι → ℂ) (r : ι → ℝ) (s : ι → Bool) :
    strictChamber p q r s ⊆ closedBall (0 : ℂ) 1 \ ⋃ i, closedBand (p i) (q i) (r i) := by
  intro z hz
  refine ⟨hz.1, ?_⟩
  intro h
  obtain ⟨i, hi⟩ := mem_iUnion.mp h
  have hs := hz.2 i
  have hle : signedSide (p i) (q i) (s i) z ≤ |chordSide (p i) (q i) z| := by
    cases hsi : s i with
    | false => simpa [signedSide, hsi] using (neg_le_abs (chordSide (p i) (q i) z))
    | true => simpa [signedSide, hsi] using (le_abs_self (chordSide (p i) (q i) z))
  exact (hs.trans_le hle).not_ge hi.2

private theorem oppositeSide_cover {ι : Type*} (p q : ι → ℂ) (r : ι → ℝ) (i : ι) (b : Bool) :
    closedBall (0 : ℂ) 1 \ ⋃ k, closedBand (p k) (q k) (r k) ⊆
      {z | r i < signedSide (p i) (q i) b z} ∪ {z | r i < signedSide (p i) (q i) (!b) z} := by
  intro z hz
  have h := abs_gt_of_outside_bands hz i
  have hsplit : r i < chordSide (p i) (q i) z ∨ r i < -chordSide (p i) (q i) z := by
    by_cases hn : 0 ≤ chordSide (p i) (q i) z
    · exact Or.inl (by simpa only [abs_of_nonneg hn] using h)
    · exact Or.inr (by simpa only [abs_of_neg (lt_of_not_ge hn)] using h)
  cases b
  · exact hsplit.symm
  · exact hsplit

private theorem signedSide_halfplane_disjoint (p q : ℂ) {r : ℝ} (hr : 0 < r) (b : Bool) :
    Disjoint {z | r < signedSide p q b z} {z | r < signedSide p q (!b) z} := by
  apply Set.disjoint_left.mpr
  intro z hz hw
  change r < signedSide p q b z at hz
  change r < signedSide p q (!b) z at hw
  cases b <;> simp [signedSide] at hz hw <;> linarith

/-- Every component of the disk minus the closed bands is the intersection of
the disk with the strict half-planes determined by one side of each band. -/
theorem connectedComponentIn_eq_strictChamber {ι : Type*} (p q : ι → ℂ) (r : ι → ℝ)
    (hr : ∀ i, 0 < r i) {w : ℂ}
    (hw : w ∈ closedBall (0 : ℂ) 1 \ ⋃ i, closedBand (p i) (q i) (r i)) :
    ∃ s : ι → Bool, connectedComponentIn (closedBall (0 : ℂ) 1 \ ⋃ i, closedBand (p i) (q i) (r i)) w =
      strictChamber p q r s := by
  let A : Set ℂ := closedBall 0 1 \ ⋃ i, closedBand (p i) (q i) (r i)
  let s (i : ι) : Bool := if 0 ≤ chordSide (p i) (q i) w then true else false
  have hws : w ∈ strictChamber p q r s := by
    refine ⟨hw.1, fun i => ?_⟩
    have hi := abs_gt_of_outside_bands hw i
    by_cases hn : 0 ≤ chordSide (p i) (q i) w
    · simpa [s, hn, signedSide, abs_of_nonneg hn] using hi
    · simpa [s, hn, signedSide, abs_of_neg (lt_of_not_ge hn)] using hi
  refine ⟨s, Subset.antisymm ?_ ((strictChamber_convex p q r s).isPreconnected.subset_connectedComponentIn
    hws (strictChamber_subset p q r s))⟩
  intro z hz
  change z ∈ connectedComponentIn A w at hz
  refine ⟨(connectedComponentIn_subset A w hz).1, fun i => ?_⟩
  let U : Set ℂ := {x | r i < signedSide (p i) (q i) (s i) x}
  let V : Set ℂ := {x | r i < signedSide (p i) (q i) (!(s i)) x}
  have hU : IsOpen U := isOpen_lt continuous_const (signedSide_continuous _ _ _)
  have hV : IsOpen V := isOpen_lt continuous_const (signedSide_continuous _ _ _)
  have hd : Disjoint U V := signedSide_halfplane_disjoint _ _ (hr i) (s i)
  have hcover : A ⊆ U ∪ V := oppositeSide_cover p q r i (s i)
  have hsub := isPreconnected_connectedComponentIn (x := w) (F := A)
  exact hsub.subset_left_of_subset_union hU hV hd ((connectedComponentIn_subset A w).trans hcover)
    ⟨w, mem_connectedComponentIn hw, hws.2 i⟩ hz

/-- The closure of each chamber is a compact convex subset of the disk. -/
theorem strictChamber_closure_compact_convex {ι : Type*}
    (p q : ι → ℂ) (r : ι → ℝ) (s : ι → Bool) :
    IsCompact (closure (strictChamber p q r s)) ∧ Convex ℝ (closure (strictChamber p q r s)) := by
  have hsub : strictChamber p q r s ⊆ closedBall 0 1 := fun _ hz => hz.1
  have hcl : closure (strictChamber p q r s) ⊆ closedBall 0 1 :=
    closure_minimal hsub isClosed_closedBall
  exact ⟨(isCompact_closedBall (0 : ℂ) 1).of_isClosed_subset isClosed_closure hcl,
    (strictChamber_convex p q r s).closure⟩

theorem strictChamber_closure_interior_nonempty {ι : Type*} [Finite ι]
    (p q : ι → ℂ) (r : ι → ℝ) (s : ι → Bool) (hn : (strictChamber p q r s).Nonempty) :
    (interior (closure (strictChamber p q r s))).Nonempty := by
  let U : Set ℂ := ⋂ i, {z | r i < signedSide (p i) (q i) (s i) z}
  have hU : IsOpen U := isOpen_iInter_of_finite fun _ =>
    isOpen_lt continuous_const (signedSide_continuous _ _ _)
  obtain ⟨w, hw⟩ := hn
  have hwU : w ∈ U := mem_iInter.mpr hw.2
  have hwcl : w ∈ closure (ball (0 : ℂ) 1) := by
    rw [closure_ball _ one_ne_zero]
    exact hw.1
  obtain ⟨z, hz, hzB⟩ := mem_closure_iff.mp hwcl U hU hwU
  have hsub : U ∩ ball (0 : ℂ) 1 ⊆ closure (strictChamber p q r s) := by
    intro x hx
    exact subset_closure ⟨ball_subset_closedBall hx.2, mem_iInter.mp hx.1⟩
  exact ⟨z, interior_maximal hsub (hU.inter isOpen_ball) ⟨hz, hzB⟩⟩

/-- Positive band widths keep the closed chambers with different signs disjoint. -/
theorem strictChamber_closure_disjoint {ι : Type*} (p q : ι → ℂ) (r : ι → ℝ)
    (hr : ∀ i, 0 < r i) : Pairwise fun s t : ι → Bool =>
      Disjoint (closure (strictChamber p q r s)) (closure (strictChamber p q r t)) := by
  intro s t hne
  obtain ⟨i, hi⟩ : ∃ i, s i ≠ t i := by
    by_contra! he
    exact hne (funext he)
  have hbound (v : ι → Bool) : closure (strictChamber p q r v) ⊆
      {z | r i ≤ signedSide (p i) (q i) (v i) z} :=
    closure_minimal (fun _ hz => (hz.2 i).le) (isClosed_le continuous_const (signedSide_continuous _ _ _))
  apply Set.disjoint_left.mpr
  intro z hz hw
  have hs : r i ≤ signedSide (p i) (q i) (s i) z := hbound s hz
  have ht : r i ≤ signedSide (p i) (q i) (t i) z := hbound t hw
  have hri := hr i
  cases hsi : s i <;> cases hti : t i
  · exact hi (hsi.trans hti.symm)
  · simp [hsi, hti, signedSide] at hs ht
    linarith
  · simp [hsi, hti, signedSide] at hs ht
    linarith
  · exact hi (hsi.trans hti.symm)

end Bolza.CutMeshPlanarNormalDiskChambers
