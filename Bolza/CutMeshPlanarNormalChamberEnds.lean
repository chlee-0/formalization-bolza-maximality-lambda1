/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.CutMeshPlanarNormalChamberFrontier
import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.CutMeshPlanarNormalChamberEnds

open Set Metric Topology
open CutMeshPlanarNormalChordLine CutMeshPlanarNormalDiskChambers
open CutMeshPlanarNormalChamberNormal CutMeshPlanarNormalChamberFrontier

/-- The transverse segment at one end of a closed band. -/
def bandEnd (p q : ℂ) (r : ℝ) (side : Bool) : Set ℂ :=
  closedBall 0 1 ∩ {z | signedSide p q side z = r}

theorem bandEnd_convex (p q : ℂ) (r : ℝ) (b : Bool) : Convex ℝ (bandEnd p q r b) := by
  intro x hx y hy a c ha hc hsum
  refine ⟨(convex_closedBall (0 : ℂ) 1) hx.1 hy.1 ha hc hsum, ?_⟩
  have hx' : signedSide p q b x = r := hx.2
  have hy' : signedSide p q b y = r := hy.2
  change signedSide p q b (a • x + c • y) = r
  rw [signedSide_affine _ _ _ _ _ _ _ hsum, hx', hy', ← add_mul, hsum, one_mul]

theorem bandEnd_subset_band (p q : ℂ) {r : ℝ} (hr : 0 < r) (b : Bool) :
    bandEnd p q r b ⊆ closedBand p q r := by
  intro z hz
  refine ⟨hz.1, ?_⟩
  change |chordSide p q z| ≤ r
  have he : signedSide p q b z = r := hz.2
  cases b
  · change -chordSide p q z = r at he
    have h : chordSide p q z = -r := by linarith only [he]
    rw [h, abs_neg, abs_of_pos hr]
  · change chordSide p q z = r at he
    rw [he, abs_of_pos hr]

theorem weakChamber_inter_band {ι : Type*} (p q : ι → ℂ) (r : ι → ℝ) (s : ι → Bool)
    (i : ι) (hr : 0 < r i) (h : bandEnd (p i) (q i) (r i) (s i) ⊆ weakChamber p q r s) :
    weakChamber p q r s ∩ closedBand (p i) (q i) (r i) = bandEnd (p i) (q i) (r i) (s i) := by
  refine Subset.antisymm ?_ (subset_inter h (bandEnd_subset_band _ _ hr _))
  intro z hz
  refine ⟨hz.1.1, ?_⟩
  change signedSide (p i) (q i) (s i) z = r i
  refine le_antisymm ?_ (hz.1.2 i)
  have hz' : |chordSide (p i) (q i) z| ≤ r i := hz.2.2
  cases s i with
  | false =>
    change -chordSide (p i) (q i) z ≤ r i
    exact (neg_le_abs _).trans hz'
  | true =>
    change chordSide (p i) (q i) z ≤ r i
    exact (le_abs_self _).trans hz'

private theorem end_other_sign {ι : Type*} (p q : ι → ℂ) (r : ι → ℝ)
    (hr : ∀ i, 0 < r i) (hd : Pairwise fun i j => Disjoint (closedBand (p i) (q i) (r i))
      (closedBand (p j) (q j) (r j)))
    {i j : ι} (hij : i ≠ j) (b : Bool) {z : ℂ} (hz : z ∈ bandEnd (p i) (q i) (r i) b) :
    ∃ c : Bool, ∀ x ∈ bandEnd (p i) (q i) (r i) b, r j < signedSide (p j) (q j) c x := by
  let E := bandEnd (p i) (q i) (r i) b
  let U : Set ℂ := {x | r j < chordSide (p j) (q j) x}
  let V : Set ℂ := {x | r j < -chordSide (p j) (q j) x}
  have hU : IsOpen U := isOpen_lt continuous_const (chordSide_continuous _ _)
  have hV : IsOpen V := isOpen_lt continuous_const (chordSide_continuous _ _).neg
  have huv : Disjoint U V := by
    apply Set.disjoint_left.mpr
    intro x hx hy
    change r j < chordSide (p j) (q j) x at hx
    change r j < -chordSide (p j) (q j) x at hy
    linarith only [hx, hy, hr j]
  have hc : E ⊆ U ∪ V := by
    intro x hx
    have ha : r j < |chordSide (p j) (q j) x| := by
      by_contra! h
      exact Set.disjoint_left.mp (hd hij) (bandEnd_subset_band _ _ (hr i) b hx) ⟨hx.1, h⟩
    by_cases ht : 0 ≤ chordSide (p j) (q j) x
    · apply Or.inl
      change r j < chordSide (p j) (q j) x
      rwa [abs_of_nonneg ht] at ha
    · apply Or.inr
      change r j < -chordSide (p j) (q j) x
      rwa [abs_of_neg (lt_of_not_ge ht)] at ha
  have hp : IsPreconnected E := (bandEnd_convex _ _ _ _).isPreconnected
  rcases hc hz with h | h
  · have hsub := hp.subset_left_of_subset_union hU hV huv hc ⟨z, hz, h⟩
    exact ⟨true, fun _ hx => hsub hx⟩
  · have hcv : E ⊆ V ∪ U := fun x hx => (hc hx).symm
    have hsub := hp.subset_left_of_subset_union hV hU huv.symm hcv ⟨z, hz, h⟩
    exact ⟨false, fun _ hx => hsub hx⟩

private theorem nonempty_after_end {ι : Type*} [Finite ι]
    (p q : ι → ℂ) (r : ι → ℝ) (s : ι → Bool) (i : ι) (hne : p i ≠ q i)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) (hi : signedSide (p i) (q i) (s i) z = r i)
    (hother : ∀ j, j ≠ i → r j < signedSide (p j) (q j) (s j) z) :
    (strictChamber p q r s).Nonempty := by
  obtain ⟨n, hn⟩ := exists_signedSide_normal hne (s i)
  let f (t : ℝ) := z + t • n
  let U : Set ℂ := ball 0 1 ∩ ⋂ j : {j : ι // j ≠ i},
    {x | r j.val < signedSide (p j.val) (q j.val) (s j.val) x}
  have hU : IsOpen U := isOpen_ball.inter (isOpen_iInter_of_finite fun _ =>
    isOpen_lt continuous_const (continuous_signedSide _ _ _))
  have hf : Continuous f := continuous_const.add (continuous_id.smul continuous_const)
  have h0 : (0 : ℝ) ∈ f ⁻¹' U := by
    have hzU : z ∈ U := ⟨hz, mem_iInter.mpr fun j => hother j.val j.property⟩
    change z + (0 : ℝ) • n ∈ U
    simpa only [zero_smul, add_zero] using hzU
  have h0cl : (0 : ℝ) ∈ closure (Ioi 0) := by rw [closure_Ioi] <;> exact le_rfl
  obtain ⟨t, ht, hpos⟩ := mem_closure_iff.mp h0cl _ (hU.preimage hf) h0
  have htU : f t ∈ U := ht
  refine ⟨f t, ball_subset_closedBall htU.1, fun j => ?_⟩
  by_cases hji : j = i
  · subst j
    change r i < signedSide (p i) (q i) (s i) (z + t • n)
    rw [hn, hi]
    have ht₀ : 0 < t := hpos
    linarith only [ht₀]
  · exact (mem_iInter.mp htU.2) ⟨j, hji⟩

/-- A band end attaches to exactly one complementary chamber, along its
whole transverse segment. The witness lies at the end inside the unit disk. -/
theorem exists_unique_chamber_at_bandEnd {ι : Type*} [Finite ι]
    (p q : ι → ℂ) (r : ι → ℝ) (hr : ∀ i, 0 < r i)
    (hd : Pairwise fun i j => Disjoint (closedBand (p i) (q i) (r i)) (closedBand (p j) (q j) (r j)))
    (i : ι) (hneq : p i ≠ q i) (b : Bool) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) (hb : signedSide (p i) (q i) b z = r i) :
    ∃! s : ι → Bool, s i = b ∧ (strictChamber p q r s).Nonempty ∧
      closure (strictChamber p q r s) ∩ closedBand (p i) (q i) (r i) = bandEnd (p i) (q i) (r i) b := by
  classical
  have hzE : z ∈ bandEnd (p i) (q i) (r i) b := ⟨ball_subset_closedBall hz, hb⟩
  have hsign (j : ι) (hj : j ≠ i) := end_other_sign p q r hr hd (Ne.symm hj) b hzE
  let s (j : ι) := if hj : j = i then b else Classical.choose (hsign j hj)
  have hsi : s i = b := dif_pos rfl
  have hother (j : ι) (hj : j ≠ i) (x : ℂ) (hx : x ∈ bandEnd (p i) (q i) (r i) b) :
      r j < signedSide (p j) (q j) (s j) x := by
    unfold s
    rw [dif_neg hj]
    exact Classical.choose_spec (hsign j hj) x hx
  have hne := nonempty_after_end p q r s i hneq hz (by rw [hsi, hb]) (fun j hj => hother j hj z hzE)
  have hsub : bandEnd (p i) (q i) (r i) (s i) ⊆ weakChamber p q r s := by
    rw [hsi]
    intro x hx
    refine ⟨hx.1, fun j => ?_⟩
    by_cases hj : j = i
    · subst j
      rw [hsi]
      have hxe : signedSide (p i) (q i) b x = r i := hx.2
      exact hxe.ge
    · exact (hother j hj x hx).le
  have he : closure (strictChamber p q r s) ∩ closedBand (p i) (q i) (r i) = bandEnd (p i) (q i) (r i) b := by
    rw [closure_strictChamber_eq_weak p q r s hne, weakChamber_inter_band p q r s i (hr i) hsub, hsi]
  refine ⟨s, ⟨hsi, hne, he⟩, fun t ht => ?_⟩
  by_contra hst
  have hzs : z ∈ closure (strictChamber p q r s) ∩ closedBand (p i) (q i) (r i) := by rwa [he]
  have hzt : z ∈ closure (strictChamber p q r t) ∩ closedBand (p i) (q i) (r i) := by rwa [ht.2.2]
  have hzS : z ∈ closure (strictChamber p q r s) := hzs.1
  have hzT : z ∈ closure (strictChamber p q r t) := hzt.1
  exact Set.disjoint_left.mp (strictChamber_closure_disjoint p q r hr hst) hzT hzS

end Bolza.CutMeshPlanarNormalChamberEnds
