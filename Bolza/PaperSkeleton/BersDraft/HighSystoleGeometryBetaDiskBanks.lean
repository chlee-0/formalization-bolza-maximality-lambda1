/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.Straightening.AnnulusLift

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.HighSystoleGeometryBetaDiskBanks

open Set Metric TauCeti
open Model ClosedGeodesics Straightening.AnnulusLift
open ThinPartCayleySchwarz ThinPartUniformizingAction R2EOctagonBelyiSide.CayleyRotation
open scoped UpperHalfPlane Topology

/-- The two open banks of a lifted trace. Every point of the trace is in
the closure of both banks. -/
structure OpenTraceBanks (T : Set ℍ) where
  bank : Bool → Set ℍ
  open_bank : ∀ b, IsOpen (bank b)
  cover : bank false ∪ bank true = Tᶜ
  disjoint : Disjoint (bank false) (bank true)
  trace_closure : ∀ b, T ⊆ closure (bank b)

/-- Mark the two banks by the actual arcs of the ideal boundary.
The lifted path and its geodesic wall use the same two ideal ends. -/
structure RootTraceBanks {X : Surface} {g : X.group}
    (A : AxisData X g) (G : C(ℝ, ℍ)) where
  split : OpenTraceBanks (range G)
  cut : Path (-1 : ℂ) 1
  crosscut : cut.IsCrosscut (ball (0 : ℂ) 1)
  trace_eq : range cut ∩ ball (0 : ℂ) 1 = range (rootChart A ∘ G)
  rim : Bool → Path (-1 : ℂ) 1
  rim_injective : ∀ b, Function.Injective (rim b)
  rim_sphere : ∀ b, range (rim b) ⊆ sphere 0 1
  rim_inter : range (rim false) ∩ range (rim true) = {-1, 1}
  bank_eq : ∀ b, split.bank b =
    rootChart A ⁻¹' (filledHull (range cut ∪ range (rim b)) \ (range cut ∪ range (rim b)))

private theorem root_chart_open {X : Surface} {g : X.group} (A : AxisData X g) :
    IsOpenMap (rootChart A) := by
  have hc : IsOpenMap (fun w : ℍ => toDisk UpperHalfPlane.I w) :=
    fun U hU => (diskChart UpperHalfPlane.I).isOpen_image_of_subset_source hU (subset_univ U)
  exact hc.comp (nativeSL2 A.matrix).symm.toHomeomorph.isOpenMap

private theorem root_chart_continuous {X : Surface} {g : X.group} (A : AxisData X g) :
    Continuous (rootChart A) :=
  (toDisk_analytic UpperHalfPlane.I).continuous.comp (nativeSL2 A.matrix).symm.continuous

private theorem trace_bank_closure {X : Surface} {g : X.group} (A : AxisData X g)
    {J : Set ℂ} (hJ : IsJordanCurve J) {w : ℍ}
    (hw : rootChart A w ∈ J) :
    w ∈ closure (rootChart A ⁻¹' (filledHull J \ J)) := by
  have hx : rootChart A w ∈ closure (filledHull J \ J) := by
    rw [hJ.closure_filledHull_sdiff]
    exact subset_filledHull hw
  apply _root_.mem_closure_iff.mpr
  intro U hU hwU
  obtain ⟨z, hzU, hzJ⟩ := _root_.mem_closure_iff.mp hx (rootChart A '' U)
    (root_chart_open A U hU) (mem_image_of_mem _ hwU)
  obtain ⟨y, hy, rfl⟩ := hzU
  exact ⟨y, hy, hzJ⟩

/-- Compactify the embedded lift in the normalized disk. Its sides are
the interiors of the two filled Jordan curves obtained with the two
arcs of the unit circle. -/
theorem exists_open_trace_banks {X : Surface} {g : X.group} (A : AxisData X g)
    (G : C(ℝ, ℍ)) (hi : Function.Injective G)
    (hG : ∀ t, G (t + 1) = (g : ℍ ≃ᵢ ℍ) (G t)) :
    Nonempty (RootTraceBanks A G) := by
  have hG' (t : ℝ) : G (t + 1) = ((g ^ (1 : ℕ) : X.group) : ℍ ≃ᵢ ℍ) (G t) := by
    simpa only [pow_one] using hG t
  obtain ⟨P, hP, htrace⟩ := exists_root_crosscut A Nat.zero_lt_one G hi hG'
  obtain ⟨α, γ, hiα, hiγ, harcs, hend, hJ₀, hJ₁, hcover, hmeet⟩ :=
    hP.exists_filledHull_union_filledHull_eq_closedBall
  let J₀ := range P ∪ range α
  let J₁ := range P ∪ range γ
  let U := filledHull J₀ \ J₀
  let V := filledHull J₁ \ J₁
  have hα : range α ⊆ sphere (0 : ℂ) 1 := harcs ▸ subset_union_left
  have hγ : range γ ⊆ sphere (0 : ℂ) 1 := harcs ▸ subset_union_right
  have hm (w : ℍ) : rootChart A w ∈ range P ↔ w ∈ range G := by
    have hw : rootChart A w ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr (toDisk_lt _ _)
    constructor
    · intro hz
      obtain ⟨t, ht⟩ := htrace ▸ (show rootChart A w ∈ range P ∩ ball (0 : ℂ) 1 from ⟨hz, hw⟩)
      exact ⟨t, rootChart_injective A ht⟩
    · rintro ⟨t, rfl⟩
      have ht : rootChart A (G t) ∈ range (rootChart A ∘ G) := mem_range_self t
      rw [← htrace] at ht
      exact ht.1
  let B : Bool → Set ℍ := fun b => rootChart A ⁻¹' (if b then V else U)
  have hopen : ∀ b, IsOpen (B b) := by
    intro b
    cases b
    · exact hJ₀.isClosed.isOpen_filledHull_sdiff.preimage (root_chart_continuous A)
    · exact hJ₁.isClosed.isOpen_filledHull_sdiff.preimage (root_chart_continuous A)
  let banks : OpenTraceBanks (range G) := by
    refine ⟨B, hopen, ?_, ?_, ?_⟩
    · ext w
      have hw : rootChart A w ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr (toDisk_lt _ _)
      constructor
      · intro h
        intro hn
        have hp := (hm w).mpr hn
        rcases h with h | h
        · exact h.2 (Or.inl hp)
        · exact h.2 (Or.inl hp)
      · intro h
        have hp : rootChart A w ∉ range P := fun he => h ((hm w).mp he)
        have hball := ball_subset_closedBall hw
        have hc : rootChart A w ∈ filledHull J₀ ∪ filledHull J₁ := hcover.symm ▸ hball
        rcases hc with hc | hc
        · exact Or.inl ⟨hc, fun hj => hj.elim hp
            (fun ha => (mem_ball.mp hw).ne (mem_sphere.mp (hα ha)))⟩
        · exact Or.inr ⟨hc, fun hj => hj.elim hp
            (fun hg => (mem_ball.mp hw).ne (mem_sphere.mp (hγ hg)))⟩
    · apply Set.disjoint_left.mpr
      intro w hw₀ hw₁
      have h : rootChart A w ∈ filledHull J₀ ∩ filledHull J₁ := ⟨hw₀.1, hw₁.1⟩
      rw [show filledHull J₀ ∩ filledHull J₁ = range P from hmeet] at h
      exact hw₀.2 (Or.inl h)
    · intro b w hw
      cases b
      · exact trace_bank_closure A hJ₀ (Or.inl ((hm w).mpr hw))
      · exact trace_bank_closure A hJ₁ (Or.inl ((hm w).mpr hw))
  let R : Bool → Path (-1 : ℂ) 1 := fun b => if b then γ else α
  refine ⟨⟨banks, P, hP, htrace, R, ?_, ?_, hend, ?_⟩⟩
  · intro b
    cases b
    · exact hiα
    · exact hiγ
  · intro b
    cases b
    · exact hα
    · exact hγ
  · intro b
    cases b <;> rfl

end Bolza.PaperSkeleton.BersDraft.HighSystoleGeometryBetaDiskBanks
