/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.CutMeshPlanarNormalChamberNormal
import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.CutMeshPlanarNormalChamberFrontier

open Set Metric Topology
open CutMeshPlanarNormalDiskChambers CutMeshPlanarNormalChamberNormal

def weakChamber {ι : Type*} (p q : ι → ℂ) (r : ι → ℝ) (s : ι → Bool) : Set ℂ :=
  closedBall 0 1 ∩ {z | ∀ i, r i ≤ signedSide (p i) (q i) (s i) z}

theorem weakChamber_closed {ι : Type*} (p q : ι → ℂ) (r : ι → ℝ) (s : ι → Bool) :
    IsClosed (weakChamber p q r s) := by
  have h : {z : ℂ | ∀ i, r i ≤ signedSide (p i) (q i) (s i) z} =
      ⋂ i, {z | r i ≤ signedSide (p i) (q i) (s i) z} := by ext z; simp
  rw [weakChamber, h]
  exact isClosed_closedBall.inter (isClosed_iInter fun _ => isClosed_le continuous_const (continuous_signedSide _ _ _))

/-- Every point of the weak chamber is approached from within the strict chamber. -/
theorem closure_strictChamber_eq_weak {ι : Type*} (p q : ι → ℂ) (r : ι → ℝ) (s : ι → Bool)
    (hne : (strictChamber p q r s).Nonempty) :
    closure (strictChamber p q r s) = weakChamber p q r s := by
  have hweak : strictChamber p q r s ⊆ weakChamber p q r s := by
    intro z hz
    refine ⟨hz.1, fun i => ?_⟩
    have hi : r i < signedSide (p i) (q i) (s i) z := hz.2 i
    change r i ≤ signedSide (p i) (q i) (s i) z
    exact hi.le
  refine Subset.antisymm (closure_minimal hweak (weakChamber_closed p q r s)) ?_
  obtain ⟨y, hy⟩ := hne
  intro x hx
  let f (t : ℝ) := (1 - t) • x + t • y
  have hc : Continuous f :=
    ((continuous_const.sub continuous_id).smul continuous_const).add (continuous_id.smul continuous_const)
  have hsub : f '' Ioo 0 1 ⊆ strictChamber p q r s := by
    rintro _ ⟨t, ht, rfl⟩
    have ht₀ : 0 < t := ht.1
    have ht₁ : t < 1 := ht.2
    have hs : 0 ≤ 1 - t := sub_nonneg.mpr ht₁.le
    have ha : (1 - t) + t = 1 := sub_add_cancel 1 t
    refine ⟨(convex_closedBall (0 : ℂ) 1) hx.1 hy.1 hs ht₀.le ha, fun i => ?_⟩
    change r i < signedSide (p i) (q i) (s i) ((1 - t) • x + t • y)
    rw [signedSide_affine _ _ _ _ _ _ _ ha]
    have hl := mul_le_mul_of_nonneg_left (hx.2 i) hs
    have hr := mul_lt_mul_of_pos_left (hy.2 i) ht₀
    simpa only [← add_mul, ha, one_mul] using add_lt_add_of_le_of_lt hl hr
  have hz : (0 : ℝ) ∈ closure (Ioo 0 1) := by
    rw [closure_Ioo zero_ne_one]
    exact ⟨le_rfl, zero_le_one⟩
  have him : f 0 ∈ closure (f '' Ioo 0 1) :=
    image_closure_subset_closure_image hc (mem_image_of_mem _ hz)
  have hf0 : f 0 = x := by simp [f]
  have hf : f 0 ∈ closure (strictChamber p q r s) := closure_mono hsub him
  rwa [hf0] at hf

theorem interior_weakChamber {ι : Type*} [Finite ι] (p q : ι → ℂ) (r : ι → ℝ) (s : ι → Bool)
    (hpq : ∀ i, p i ≠ q i) :
    interior (weakChamber p q r s) =
      ball 0 1 ∩ {z | ∀ i, r i < signedSide (p i) (q i) (s i) z} := by
  refine Subset.antisymm ?_ ?_
  · intro z hz
    have hb := interior_mono (show weakChamber p q r s ⊆ closedBall 0 1 from inter_subset_left) hz
    rw [interior_closedBall _ one_ne_zero] at hb
    refine ⟨hb, fun i => ?_⟩
    have hi := interior_mono (show weakChamber p q r s ⊆
      {z | r i ≤ signedSide (p i) (q i) (s i) z} from fun _ h => h.2 i) hz
    rw [interior_signed_halfPlane (hpq i) (s i) (r i)] at hi
    exact hi
  · let U : Set ℂ := ⋂ i, {z | r i < signedSide (p i) (q i) (s i) z}
    have hU : IsOpen U := isOpen_iInter_of_finite fun _ =>
      isOpen_lt continuous_const (continuous_signedSide _ _ _)
    intro z hz
    have hsub : ball (0 : ℂ) 1 ∩ U ⊆ weakChamber p q r s := fun _ h =>
      ⟨ball_subset_closedBall h.1, fun i => ((mem_iInter.mp h.2) i : r i < _).le⟩
    exact interior_maximal hsub (isOpen_ball.inter hU) ⟨hz.1, mem_iInter.mpr hz.2⟩

/-- A chamber frontier consists precisely of its round-rim pieces and band ends. -/
theorem frontier_weakChamber {ι : Type*} [Finite ι] (p q : ι → ℂ) (r : ι → ℝ) (s : ι → Bool)
    (hpq : ∀ i, p i ≠ q i) :
    frontier (weakChamber p q r s) = weakChamber p q r s ∩
      (sphere 0 1 ∪ ⋃ i, {z | signedSide (p i) (q i) (s i) z = r i}) := by
  classical
  rw [frontier, (weakChamber_closed p q r s).closure_eq, interior_weakChamber p q r s hpq]
  ext z
  constructor
  · intro hz
    refine ⟨hz.1, ?_⟩
    by_cases h : z ∈ ball (0 : ℂ) 1
    · right
      have hn : ¬ ∀ i, r i < signedSide (p i) (q i) (s i) z := fun hh => hz.2 ⟨h, hh⟩
      obtain ⟨i, hi⟩ := not_forall.mp hn
      exact mem_iUnion.mpr ⟨i, le_antisymm (le_of_not_gt hi) (hz.1.2 i)⟩
    · left
      exact mem_sphere.mpr (le_antisymm (mem_closedBall.mp hz.1.1)
        (le_of_not_gt (fun hn => h (mem_ball.mpr hn))))
  · intro hz
    refine ⟨hz.1, fun hi => ?_⟩
    rcases hz.2 with hs | he
    · exact (mem_ball.mp hi.1).ne (mem_sphere.mp hs)
    · obtain ⟨i, hi'⟩ := mem_iUnion.mp he
      exact (hi.2 i).ne hi'.symm

end Bolza.CutMeshPlanarNormalChamberFrontier
