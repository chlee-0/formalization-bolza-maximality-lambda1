/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientBranchArc
public import Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientSegment
import Bolza.G4AmbientJointDiskSphereSegmentWindow
import Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientCenterLift
import Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientContiguitySupport
import Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientCrossingLine
import Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientSegmentRealize
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.Choose
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Uncrossing for the shortest matching in the S42 cutoff argument. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.ShortestMatching.Uncrossing

open Set Model BersDraft.Hyperelliptic BersDraft.HyperellipticQuotientBasic
open BersDraft.HyperellipticQuotientMetric BersDraft.HyperellipticQuotientSegment
open BersDraft.HyperellipticQuotientBranchArc BersDraft.HyperellipticQuotientLineWindow
open BersDraft.HyperellipticQuotientCenterLift (exists_centered_segment_line)
open BersDraft.HyperellipticQuotientCrossingLine (centered_splice_forces_line)
open BersDraft.HyperellipticQuotientContiguitySupport (fixedLabels)
open BersDraft.HyperellipticQuotientSegmentRealize (exists_minimizingSegment)
open G4AmbientJointDiskSphereMinimizingArc
  (minimizing_fixed_iff minimizingBranchArc minimizingBranchArc_range)
open G4AmbientJointDiskSphereSegmentWindow (minimizingWindow)
open scoped BigOperators ENNReal UpperHalfPlane

variable {X : GenusTwo}

/-- An ordered presentation of a perfect matching labels all six ends
by a pair number and an end number. The cost uses the quotient metric. -/
def matchingCost (h : Hyperelliptic X) (f : Fin 3 × Fin 2 ≃ ↥(fixedPoints h)) : ℝ :=
  ∑ i : Fin 3, dist (project h (f (i, 0)).val) (project h (f (i, 1)).val)

/-- Every perfect matching has an ordered presentation, and the cost is
independent of the order of the pairs and of the two ends of each pair. -/
theorem exists_minimum (h : Hyperelliptic X) :
    ∃ f : Fin 3 × Fin 2 ≃ ↥(fixedPoints h), ∀ g, matchingCost h f ≤ matchingCost h g := by
  classical
  letI branchFintype := (fixedPoints_finite h).fintype
  let P := Fin 3 × Fin 2 ≃ ↥(fixedPoints h)
  letI pairingNonempty : Nonempty P := ⟨finProdFinEquiv.trans (fixedLabels h)⟩
  obtain ⟨f, _, hf⟩ :=
    Finset.exists_min_image (Finset.univ : Finset P) (matchingCost h) Finset.univ_nonempty
  exact ⟨f, fun g => hf g (Finset.mem_univ g)⟩

/-- Exchange the second ends of the two intersecting pairs. -/
def swapRight (h : Hyperelliptic X) (f : Fin 3 × Fin 2 ≃ ↥(fixedPoints h))
    (i j : Fin 3) : Fin 3 × Fin 2 ≃ ↥(fixedPoints h) :=
  (Equiv.swap (i, (1 : Fin 2)) (j, 1)).trans f

private theorem matchingCost_swap (h : Hyperelliptic X)
    (f : Fin 3 × Fin 2 ≃ ↥(fixedPoints h)) {i j : Fin 3} (hij : i ≠ j) :
    let q (k : Fin 3) (l : Fin 2) := project h (f (k, l)).val
    matchingCost h (swapRight h f i j) + (dist (q i 0) (q i 1) + dist (q j 0) (q j 1)) =
      matchingCost h f + (dist (q i 0) (q j 1) + dist (q j 0) (q i 1)) := by
  classical
  let σ := Equiv.swap (i, (1 : Fin 2)) (j, 1)
  let q (k : Fin 3 × Fin 2) := project h (f k).val
  let a (k : Fin 3) := dist (q (k, 0)) (q (k, 1))
  let b (k : Fin 3) := dist (q (σ (k, 0))) (q (σ (k, 1)))
  let s := ((Finset.univ : Finset (Fin 3)).erase i).erase j
  have h01 : (0 : Fin 2) ≠ 1 := by decide +kernel
  have hzero (k : Fin 3) : σ (k, 0) = (k, 0) :=
    Equiv.swap_apply_of_ne_of_ne
      (fun he => h01 (congrArg Prod.snd he)) (fun he => h01 (congrArg Prod.snd he))
  have hi : b i = dist (q (i, 0)) (q (j, 1)) := by
    change dist (q (σ (i, 0))) (q (σ (i, 1))) = _
    rw [hzero, show σ (i, 1) = (j, 1) from Equiv.swap_apply_left _ _]
  have hj : b j = dist (q (j, 0)) (q (i, 1)) := by
    change dist (q (σ (j, 0))) (q (σ (j, 1))) = _
    rw [hzero, show σ (j, 1) = (i, 1) from Equiv.swap_apply_right _ _]
  have heq : ∑ k ∈ s, a k = ∑ k ∈ s, b k := by
    apply Finset.sum_congr rfl
    intro k hk
    have hkj := (Finset.mem_erase.mp hk).1
    have hki := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
    have hkσ : σ (k, 1) = (k, 1) := Equiv.swap_apply_of_ne_of_ne
      (fun he => hki (congrArg Prod.fst he)) (fun he => hkj (congrArg Prod.fst he))
    change dist (q (k, 0)) (q (k, 1)) = dist (q (σ (k, 0))) (q (σ (k, 1)))
    rw [hzero, hkσ]
  have hjmem : j ∈ (Finset.univ : Finset (Fin 3)).erase i :=
    Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
  have hsum (w : Fin 3 → ℝ) : (∑ k, w k) = (∑ k ∈ s, w k) + w j + w i := calc
    (∑ k, w k) = (∑ k ∈ (Finset.univ : Finset (Fin 3)).erase i, w k) + w i :=
      (Finset.sum_erase_add _ w (Finset.mem_univ i)).symm
    _ = _ := congrArg (fun r : ℝ => r + w i) (Finset.sum_erase_add _ w hjmem).symm
  change (∑ k, b k) + (a i + a j) =
    (∑ k, a k) + (dist (q (i, 0)) (q (j, 1)) + dist (q (j, 0)) (q (i, 1)))
  rw [hsum b, hsum a, heq, hi, hj]
  ring

/-- A minimum bounds the alternative obtained by swapping the second ends
of two pairs. Both costs are in the quotient metric. -/
theorem crossed_cost_le (h : Hyperelliptic X)
    (f : Fin 3 × Fin 2 ≃ ↥(fixedPoints h))
    (hmin : ∀ g, matchingCost h f ≤ matchingCost h g) {i j : Fin 3} (hij : i ≠ j) :
    let q (k : Fin 3) (e : Fin 2) := project h (f (k, e)).val
    dist (q i 0) (q i 1) + dist (q j 0) (q j 1) ≤
      dist (q i 0) (q j 1) + dist (q j 0) (q i 1) := by
  dsimp only
  have hcost := matchingCost_swap h f hij
  dsimp only at hcost
  linarith only [hmin (swapRight h f i j), hcost]

private def reverseEnds (flip : Fin 3 → Bool) : Equiv.Perm (Fin 3 × Fin 2) := by
  let reverse (p : Fin 3 × Fin 2) :=
    if flip p.1 then (p.1, Equiv.swap (0 : Fin 2) 1 p.2) else p
  have involutive : Function.Involutive reverse := by
    rintro ⟨i, e⟩
    by_cases hi : flip i = true
    · fin_cases e <;> simp [reverse, hi]
    · simp [reverse, hi]
  exact ⟨reverse, reverse, involutive, involutive⟩

private theorem reverseEnds_apply (flip : Fin 3 → Bool) (i : Fin 3) (e : Fin 2) :
    reverseEnds flip (i, e) = if flip i then (i, Equiv.swap (0 : Fin 2) 1 e) else (i, e) :=
  rfl

private theorem matchingCost_reverseEnds (h : Hyperelliptic X)
    (f : Fin 3 × Fin 2 ≃ ↥(fixedPoints h)) (flip : Fin 3 → Bool) :
    matchingCost h ((reverseEnds flip).trans f) = matchingCost h f := by
  unfold matchingCost
  apply Finset.sum_congr rfl
  intro i _
  simp only [Equiv.trans_apply, reverseEnds_apply]
  by_cases hi : flip i = true
  · simp [hi, dist_comm]
  · simp [hi]

/-- A minimum also bounds the alternative which joins the two first ends
and the two second ends. Reversing a slit label preserves its cost. -/
theorem parallel_cost_le (h : Hyperelliptic X)
    (f : Fin 3 × Fin 2 ≃ ↥(fixedPoints h))
    (hmin : ∀ g, matchingCost h f ≤ matchingCost h g) {i j : Fin 3} (hij : i ≠ j) :
    let q (k : Fin 3) (e : Fin 2) := project h (f (k, e)).val
    dist (q i 0) (q i 1) + dist (q j 0) (q j 1) ≤
      dist (q i 0) (q j 0) + dist (q i 1) (q j 1) := by
  let flip (k : Fin 3) := decide (k = j)
  have hmin' (g : Fin 3 × Fin 2 ≃ ↥(fixedPoints h)) :
      matchingCost h ((reverseEnds flip).trans f) ≤ matchingCost h g := by
    rw [matchingCost_reverseEnds]
    exact hmin g
  have hc := crossed_cost_le h ((reverseEnds flip).trans f) hmin' hij
  dsimp only at hc ⊢
  simp only [Equiv.trans_apply, reverseEnds_apply, flip, decide_eq_true_eq, hij,
    if_false, if_true, Equiv.swap_apply_left, Equiv.swap_apply_right] at hc
  rwa [dist_comm (project h (f (j, 1)).val) (project h (f (j, 0)).val),
    dist_comm (project h (f (j, 1)).val) (project h (f (i, 1)).val)] at hc

private def permuteRight (σ : Equiv.Perm (Fin 3)) : Equiv.Perm (Fin 3 × Fin 2) where
  toFun p := if p.2 = 0 then p else (σ p.1, p.2)
  invFun p := if p.2 = 0 then p else (σ.symm p.1, p.2)
  left_inv := by
    rintro ⟨i, e⟩
    by_cases he : e = 0 <;> simp [he]
  right_inv := by
    rintro ⟨i, e⟩
    by_cases he : e = 0 <;> simp [he]

private def cyclicSuccessor : Equiv.Perm (Fin 3) where
  toFun i := i + 1
  invFun i := i - 1
  left_inv i := add_sub_cancel_right i 1
  right_inv i := sub_add_cancel i 1

/-- Each outgoing seam uses one end of its slit and each incoming seam
uses the other end. The two ends can be labeled independently at every slit. -/
theorem cyclic_cost_le (h : Hyperelliptic X)
    (f : Fin 3 × Fin 2 ≃ ↥(fixedPoints h))
    (hmin : ∀ g, matchingCost h f ≤ matchingCost h g) (flip : Fin 3 → Bool) :
    let q (k : Fin 3) (e : Fin 2) := project h (f (k, if flip k then Equiv.swap (0 : Fin 2) 1 e else e)).val
    matchingCost h f ≤ ∑ i : Fin 3, dist (q i 0) (q (i + 1) 1) := by
  have hc := hmin ((permuteRight cyclicSuccessor).trans ((reverseEnds flip).trans f))
  have hzero (i : Fin 3) : permuteRight cyclicSuccessor (i, 0) = (i, 0) := by
    change (if (0 : Fin 2) = 0 then (i, 0) else (i + 1, 0)) = (i, 0)
    rw [if_pos rfl]
  have hone (i : Fin 3) : permuteRight cyclicSuccessor (i, 1) = (i + 1, 1) := by
    have h10 : (1 : Fin 2) ≠ 0 := by decide +kernel
    change (if (1 : Fin 2) = 0 then (i, 1) else (i + 1, 1)) = (i + 1, 1)
    rw [if_neg h10]
  apply hc.trans_eq
  unfold matchingCost
  apply Finset.sum_congr rfl
  intro i _
  simp only [Equiv.trans_apply, hzero, hone, reverseEnds_apply]
  cases hi : flip i <;> cases hj : flip (i + 1) <;> simp [hi, hj]

/-- Read the alternative matching costs in a choice of near and far labels
at each slit. The incoming seam uses the far label of the outgoing seam. -/
theorem fold_cost_bounds (h : Hyperelliptic X)
    (ends : Fin 3 × Fin 2 ≃ ↥(fixedPoints h))
    (hmin : ∀ other, matchingCost h ends ≤ matchingCost h other)
    (near far : Fin 3 → Space h)
    (hlabels : ∀ i,
      (near i = project h (ends (i, 0)).val ∧ far i = project h (ends (i, 1)).val) ∨
      (near i = project h (ends (i, 1)).val ∧ far i = project h (ends (i, 0)).val)) :
    (∀ i j : Fin 3, i ≠ j →
      (dist (near i) (far i) + dist (near j) (far j) ≤
        dist (near i) (far j) + dist (near j) (far i)) ∧
      (dist (near i) (far i) + dist (near j) (far j) ≤
        dist (near i) (near j) + dist (far i) (far j))) ∧
    matchingCost h ends ≤ ∑ i : Fin 3, dist (near i) (far (i + 1)) := by
  have hflip (i : Fin 3) : ∃ b : Bool,
      near i = project h (ends (i, if b then 1 else 0)).val ∧
      far i = project h (ends (i, if b then 0 else 1)).val := by
    rcases hlabels i with hl | hl
    · exact ⟨false, hl⟩
    · exact ⟨true, hl⟩
  choose flip hn hf using hflip
  let F := (reverseEnds flip).trans ends
  have hn' (i : Fin 3) : project h (F (i, 0)).val = near i := by
    change project h (((reverseEnds flip).trans ends) (i, 0)).val = near i
    rw [Equiv.trans_apply, reverseEnds_apply]
    cases hi : flip i <;>
      simpa only [hi, Bool.false_eq_true, if_false, if_true, Equiv.swap_apply_left] using (hn i).symm
  have hf' (i : Fin 3) : project h (F (i, 1)).val = far i := by
    change project h (((reverseEnds flip).trans ends) (i, 1)).val = far i
    rw [Equiv.trans_apply, reverseEnds_apply]
    cases hi : flip i <;>
      simpa only [hi, Bool.false_eq_true, if_false, if_true, Equiv.swap_apply_right] using (hf i).symm
  have hmin' (other : Fin 3 × Fin 2 ≃ ↥(fixedPoints h)) :
      matchingCost h F ≤ matchingCost h other := by
    change matchingCost h ((reverseEnds flip).trans ends) ≤ matchingCost h other
    rw [matchingCost_reverseEnds]
    exact hmin other
  refine ⟨?_, ?_⟩
  · intro i j hij
    have hc := crossed_cost_le h F hmin' hij
    have hp := parallel_cost_le h F hmin' hij
    dsimp only at hc hp
    simpa only [hn', hf'] using And.intro hc hp
  · refine (cyclic_cost_le h ends hmin flip).trans_eq ?_
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [hn i, hf (i + 1)]
    cases hi : flip i <;> cases hnext : flip (i + 1) <;>
      simp only [hi, hnext, Bool.false_eq_true, if_false, if_true,
        Equiv.swap_apply_left, Equiv.swap_apply_right]

private theorem dist_project_fixed (h : Hyperelliptic X) (a b : X.val.carrier)
    (hb : b ∈ fixedPoints h) :
    letI := intrinsicFiniteMetric X.val
    dist (project h a) (project h b) = dist a b := by
  letI := intrinsicFiniteMetric X.val
  change h.ι b = b at hb
  rw [dist_project, hb, min_self]

/-- The minimum over all matchings bounds each individual two-pair swap. -/
theorem exists_pairing_with_swap_bound (h : Hyperelliptic X) :
    letI := intrinsicFiniteMetric X.val
    ∃ f : Fin 3 × Fin 2 ≃ ↥(fixedPoints h), ∀ i j : Fin 3, i ≠ j →
      dist (f (i, 0)).val (f (i, 1)).val + dist (f (j, 0)).val (f (j, 1)).val ≤
        dist (f (i, 0)).val (f (j, 1)).val + dist (f (j, 0)).val (f (i, 1)).val := by
  letI := intrinsicFiniteMetric X.val
  obtain ⟨f, hf⟩ := exists_minimum h
  refine ⟨f, fun i j hij => ?_⟩
  have hcost := matchingCost_swap h f hij
  simp only [dist_project_fixed h (f (i, 0)).val (f (i, 1)).val (f (i, 1)).property,
    dist_project_fixed h (f (j, 0)).val (f (j, 1)).val (f (j, 1)).property,
    dist_project_fixed h (f (i, 0)).val (f (j, 1)).val (f (j, 1)).property,
    dist_project_fixed h (f (j, 0)).val (f (i, 1)).val (f (i, 1)).property] at hcost
  linarith only [hf (swapRight h f i j), hcost]

/-- A splice through the intersection can realize distance only when
the two centered developments lie on the same line. At a transverse
intersection one exchanged pair is therefore strictly shortened. -/
theorem transverse_swap_lt {a b c e : X.val.carrier}
    (S : MinimizingSegment X.val a b) (T : MinimizingSegment X.val c e)
    (hab : a ≠ b) (hce : c ≠ e) {s t : unitInterval} (hs : (0 : unitInterval) ≠ s)
    (ht : (1 : unitInterval) ≠ t) (hcross : S.path s = T.path t)
    {G H : ℝ → ℍ} (hG : Isometry G) (hH : Isometry H) (h0 : G 0 = H 0)
    (hne : G ≠ H) (hne_rev : G ≠ fun u : ℝ => H (-u)) :
    letI := intrinsicFiniteMetric X.val
    (∀ w : unitInterval, S.path w = X.val.projection (G (dist a b * ((w : ℝ) - s)))) →
    (∀ w : unitInterval, T.path w = X.val.projection (H (dist c e * ((w : ℝ) - t)))) →
    dist a e + dist c b < dist a b + dist c e := by
  letI := intrinsicFiniteMetric X.val
  intro hS hT
  have hcorner : dist a e < dist a (S.path s) + dist (S.path s) e := by
    refine lt_of_le_of_ne (dist_triangle a (S.path s) e) fun he => ?_
    have hdist (u v : X.val.carrier) : intrinsicEDist X.val u v = ENNReal.ofReal (dist u v) :=
      (edist_intrinsicFiniteMetric X.val u v).symm.trans (edist_dist u v)
    have hsplice : intrinsicEDist X.val a e =
        intrinsicEDist X.val a (S.path s) + intrinsicEDist X.val (S.path s) e := by
      rw [hdist a e, hdist a (S.path s), hdist (S.path s) e, he,
        ENNReal.ofReal_add dist_nonneg dist_nonneg]
    exact (centered_splice_forces_line S T hG hH h0 hab hce hs ht hS hT
      (by simpa only [S.path.source, T.path.target] using hsplice)).elim hne hne_rev
  have hSsum : dist a b = dist a (S.path s) + dist (S.path s) b := by
    rw [dist_from_start S, dist_to_end S]
    ring
  have hTsum : dist c e = dist c (S.path s) + dist (S.path s) e := by
    rw [hcross, dist_from_start T, dist_to_end T]
    ring
  linarith only [hcorner, hSsum, hTsum, dist_triangle c (S.path s) b]

private theorem fixed_on_segment (h : Hyperelliptic X) {a b x : X.val.carrier}
    (S : MinimizingSegment X.val a b) (hab : a ≠ b)
    (ha : a ∈ fixedPoints h) (hb : b ∈ fixedPoints h)
    (hf : x ∈ fixedPoints h) (hx : x ∈ range S.path) : x ∈ ({a, b} : Set X.val.carrier) := by
  obtain ⟨s, rfl⟩ := hx
  rcases (minimizing_fixed_iff h S hab ha hb s).mp hf with rfl | rfl
  · rw [S.path.source]
    exact mem_insert _ _
  · rw [S.path.target]
    exact Or.inr (mem_singleton _)

private theorem interior_at_regular (h : Hyperelliptic X) {a b : X.val.carrier}
    (S : MinimizingSegment X.val a b) (hab : a ≠ b) (ha : a ∈ fixedPoints h)
    (hb : b ∈ fixedPoints h) (s : unitInterval) (hs : S.path s ∉ fixedPoints h) :
    0 < (s : ℝ) ∧ (s : ℝ) < 1 := by
  refine ⟨lt_of_le_of_ne s.property.1 ?_, lt_of_le_of_ne s.property.2 ?_⟩
  · intro he
    exact hs ((minimizing_fixed_iff h S hab ha hb s).2 (Or.inl (Subtype.ext he.symm)))
  · intro he
    exact hs ((minimizing_fixed_iff h S hab ha hb s).2 (Or.inr (Subtype.ext he)))

private theorem native_swap_lt (h : Hyperelliptic X) {a b c e : X.val.carrier}
    (S : MinimizingSegment X.val a b) (T : MinimizingSegment X.val c e)
    (hab : a ≠ b) (hce : c ≠ e) (ha : a ∈ fixedPoints h) (hb : b ∈ fixedPoints h)
    (hc : c ∈ fixedPoints h) (he : e ∈ fixedPoints h)
    (hends : Disjoint ({a, b} : Set X.val.carrier) {c, e})
    (s t : unitInterval) (hcross : S.path s = T.path t) :
    letI := intrinsicFiniteMetric X.val
    dist a e + dist c b < dist a b + dist c e := by
  letI := intrinsicFiniteMetric X.val
  have hx : S.path s ∉ fixedPoints h := fun hf => disjoint_left.mp hends
    (fixed_on_segment h S hab ha hb hf (mem_range_self s))
    (fixed_on_segment h T hce hc he hf ⟨t, hcross.symm⟩)
  obtain ⟨hs₀, hs₁⟩ := interior_at_regular h S hab ha hb s hx
  obtain ⟨ht₀, ht₁⟩ := interior_at_regular h T hce hc he t (by rwa [← hcross])
  obtain ⟨z, hz⟩ := projection_surjective X.val (S.path s)
  obtain ⟨G, hG, hG₀, hS⟩ := exists_centered_segment_line S hab s z hz
  obtain ⟨H, hH, hH₀, hT⟩ := exists_centered_segment_line T hce t z (hz.trans hcross)
  have hs : (0 : unitInterval) ≠ s := fun eq => hs₀.ne' (congrArg Subtype.val eq).symm
  have ht : (1 : unitInterval) ≠ t := fun eq => ht₁.ne (congrArg Subtype.val eq).symm
  have htrace : range S.path ≠ range T.path := by
    intro hsame
    exact disjoint_left.mp hends (mem_insert _ _)
      (fixed_on_segment h T hce hc he ha (hsame.subset S.path.source_mem_range))
  have W := minimizingWindow h S hab ha hb G s hs₀ hs₁ hS
  have V := minimizingWindow h T hce hc he H t ht₀ ht₁ hT
  -- Tangency would continue to a common fixed endpoint.
  have hne : G ≠ H := by
    intro hline
    rw [hline] at W
    exact htrace (window_trace_eq W V)
  have hne_rev : G ≠ fun u : ℝ => H (-u) := by
    intro hline
    rw [hline] at W
    exact htrace (window_trace_eq W (reverseWindow V))
  exact transverse_swap_lt S T hab hce hs ht hcross hG hH (hG₀.trans hH₀.symm)
    hne hne_rev hS hT

/-- The native no-crossing statement follows from strict shortening. -/
theorem minimizing_traces_disjoint (h : Hyperelliptic X) {a b c e : X.val.carrier}
    (S : MinimizingSegment X.val a b) (T : MinimizingSegment X.val c e)
    (hab : a ≠ b) (hce : c ≠ e) (ha : a ∈ fixedPoints h) (hb : b ∈ fixedPoints h)
    (hc : c ∈ fixedPoints h) (he : e ∈ fixedPoints h)
    (hends : Disjoint ({a, b} : Set X.val.carrier) {c, e}) :
    letI := intrinsicFiniteMetric X.val
    dist a b + dist c e ≤ dist a e + dist c b → Disjoint (range S.path) (range T.path) := by
  letI := intrinsicFiniteMetric X.val
  intro hcost
  refine disjoint_left.mpr ?_
  rintro x ⟨s, hs⟩ ⟨t, ht⟩
  exact (not_lt_of_ge hcost) (native_swap_lt h S T hab hce ha hb hc he hends s t (hs.trans ht.symm))

private def reflectSegment (h : Hyperelliptic X) {a b : X.val.carrier}
    (S : MinimizingSegment X.val a b) (ha : a ∈ fixedPoints h) (hb : b ∈ fixedPoints h) :
    MinimizingSegment X.val a b := by
  have hcont : Continuous (fun x : X.val.carrier => h.ι x) :=
    @Isometry.continuous _ _ (intrinsicPseudoMetric X.val) (intrinsicPseudoMetric X.val)
      _ h.ι_isometry
  refine ⟨⟨⟨fun t => h.ι (S.path t), hcont.comp S.path.continuous⟩,
    (congrArg h.ι S.path.source).trans ha, (congrArg h.ι S.path.target).trans hb⟩, ?_⟩
  letI := intrinsicFiniteMetric X.val
  intro s t
  change dist (h.ι (S.path s)) (h.ι (S.path t)) = _
  rw [intrinsic_dist_ι, S.distance]

/-- A crossing of the projected slits also strictly improves the swap.
A crossing on opposite sheets is moved to a single sheet by the involution,
which fixes the ends and preserves all distances. -/
theorem projected_swap_lt (h : Hyperelliptic X) {a b c e : X.val.carrier}
    (S : MinimizingSegment X.val a b) (T : MinimizingSegment X.val c e)
    (hab : a ≠ b) (hce : c ≠ e) (ha : a ∈ fixedPoints h) (hb : b ∈ fixedPoints h)
    (hc : c ∈ fixedPoints h) (he : e ∈ fixedPoints h)
    (hends : Disjoint ({a, b} : Set X.val.carrier) {c, e})
    (s t : unitInterval) (hcross : project h (S.path s) = project h (T.path t)) :
    dist (project h a) (project h e) + dist (project h c) (project h b) <
      dist (project h a) (project h b) + dist (project h c) (project h e) := by
  letI := intrinsicFiniteMetric X.val
  rw [dist_project_fixed h a e he, dist_project_fixed h c b hb,
    dist_project_fixed h a b hb, dist_project_fixed h c e he]
  rcases (project_eq h (S.path s) (T.path t)).mp hcross with hs | hs
  · exact native_swap_lt h S T hab hce ha hb hc he hends s t hs.symm
  · let R := reflectSegment h S ha hb
    have hRt : R.path s = T.path t := hs.symm
    exact native_swap_lt h R T hab hce ha hb hc he hends s t hRt

private theorem ends_disjoint (h : Hyperelliptic X)
    (f : Fin 3 × Fin 2 ≃ ↥(fixedPoints h)) {i j : Fin 3} (hij : i ≠ j) :
    Disjoint ({(f (i, 0)).val, (f (i, 1)).val} : Set X.val.carrier)
      {(f (j, 0)).val, (f (j, 1)).val} := by
  have hpoint (k l : Fin 2) : (f (i, k)).val ≠ (f (j, l)).val :=
    fun he => hij (congrArg Prod.fst (f.injective (Subtype.ext he)))
  refine disjoint_left.mpr fun x hx hy => ?_
  simp only [mem_insert_iff, mem_singleton_iff] at hx hy
  rcases hx with hx | hx <;> rcases hy with hy | hy
  · exact hpoint 0 0 (hx.symm.trans hy)
  · exact hpoint 0 1 (hx.symm.trans hy)
  · exact hpoint 1 0 (hx.symm.trans hy)
  · exact hpoint 1 1 (hx.symm.trans hy)

private theorem ends_ne (h : Hyperelliptic X)
    (f : Fin 3 × Fin 2 ≃ ↥(fixedPoints h)) (i : Fin 3) :
    (f (i, 0)).val ≠ (f (i, 1)).val := by
  have h01 : (0 : Fin 2) ≠ 1 := by decide +kernel
  exact fun he => h01 (congrArg Prod.snd (f.injective (Subtype.ext he)))

/-- Cutting the two minimizing segments at a common projected point
and exchanging their second ends decreases the whole matching cost. -/
theorem repair_at_intersection (h : Hyperelliptic X)
    (f : Fin 3 × Fin 2 ≃ ↥(fixedPoints h)) {i j : Fin 3} (hij : i ≠ j)
    (S : MinimizingSegment X.val (f (i, 0)).val (f (i, 1)).val)
    (T : MinimizingSegment X.val (f (j, 0)).val (f (j, 1)).val)
    (s t : unitInterval) (hcross : project h (S.path s) = project h (T.path t)) :
    matchingCost h (swapRight h f i j) < matchingCost h f := by
  have hshort := projected_swap_lt h S T (ends_ne h f i) (ends_ne h f j)
    (f (i, 0)).property (f (i, 1)).property (f (j, 0)).property (f (j, 1)).property
    (ends_disjoint h f hij) s t hcross
  have hcost := matchingCost_swap h f hij
  dsimp only at hcost
  linarith only [hshort, hcost]

/-- The finite minimum is attained by three shortest quotient arcs.
Their regular interiors are supplied by the projected minimizing-segment
construction. A common point would give the strictly better repair. -/
theorem exists_shortest_disjoint_matching (h : Hyperelliptic X) :
    ∃ (f : Fin 3 × Fin 2 ≃ ↥(fixedPoints h))
      (A : ∀ i : Fin 3, BranchArc h (project h (f (i, 0)).val) (project h (f (i, 1)).val)),
      (∀ g, matchingCost h f ≤ matchingCost h g) ∧
      (∀ i, (A i).length = dist (project h (f (i, 0)).val) (project h (f (i, 1)).val)) ∧
      Pairwise (fun i j => Disjoint (range (A i).path) (range (A j).path)) := by
  letI := intrinsicFiniteMetric X.val
  obtain ⟨f, hf⟩ := exists_minimum h
  let S (i : Fin 3) := Classical.choice (exists_minimizingSegment X.val (f (i, 0)).val (f (i, 1)).val)
  let A (i : Fin 3) := minimizingBranchArc h (S i) (ends_ne h f i)
    (f (i, 0)).property (f (i, 1)).property
  refine ⟨f, A, hf, ?_, ?_⟩
  · intro i
    change dist (f (i, 0)).val (f (i, 1)).val = _
    exact (dist_project_fixed h _ _ (f (i, 1)).property).symm
  · have htrace (k : Fin 3) : range (A k).path = project h '' range (S k).path :=
      minimizingBranchArc_range h (S k) (ends_ne h f k) (f (k, 0)).property (f (k, 1)).property
    intro i j hij
    rw [htrace i, htrace j]
    refine disjoint_left.mpr ?_
    rintro x ⟨_, ⟨s, rfl⟩, hs⟩ ⟨_, ⟨t, rfl⟩, ht⟩
    exact (not_lt_of_ge (hf (swapRight h f i j)))
      (repair_at_intersection h f hij (S i) (S j) s t (hs.trans ht.symm))

/-- The matching supplied to the sphere-cut construction. -/
theorem exists_disjoint_matching_arcs (h : Hyperelliptic X) :
    ∃ (f : Fin 3 × Fin 2 ≃ ↥(fixedPoints h))
      (A : ∀ i : Fin 3, BranchArc h (project h (f (i, 0)).val) (project h (f (i, 1)).val)),
      Pairwise (fun i j => Disjoint (range (A i).path) (range (A j).path)) := by
  obtain ⟨f, A, _, _, hdisjoint⟩ := exists_shortest_disjoint_matching h
  exact ⟨f, A, hdisjoint⟩

end Bolza.PaperSkeleton.ShortestMatching.Uncrossing

#print axioms Bolza.PaperSkeleton.ShortestMatching.Uncrossing.crossed_cost_le
#print axioms Bolza.PaperSkeleton.ShortestMatching.Uncrossing.parallel_cost_le
#print axioms Bolza.PaperSkeleton.ShortestMatching.Uncrossing.cyclic_cost_le

#print axioms Bolza.PaperSkeleton.ShortestMatching.Uncrossing.fold_cost_bounds
