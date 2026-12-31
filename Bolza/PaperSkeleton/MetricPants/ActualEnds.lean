/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.MetricPants.ActualCollars
public import Bolza.PaperSkeleton.MetricPants.EndComparison

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.MetricPants.ActualEnds

open Set Metric Topology Model Theta ClosedGeodesicsLoops
open MetricPants.FermiStrips MetricPants.ActualCollars MetricPants.EndComparison
open Straightening.Simplicity
open ThinPartFermi (Plane)

variable {X : GenusTwo} {l : Lengths} {D : PantsDecomposition X l}

def actualTail (A : Collars D) (b : Bool) (r : Width) (q : Adjacent A b) :
    Set (D.side b) :=
  Subtype.val ⁻¹' halfImage A (min r.val A.width) q.val

private theorem actual_core (A : Collars D) (b : Bool) (r : Width) :
    IsCompact (⋃ q : Adjacent A b, actualTail A b r q)ᶜ := by
  let t := min r.val A.width
  have ht : 0 < t := lt_min r.property A.positive
  let U := ⋃ i, tubeImage A t i
  let K := Uᶜ ∩ (D.side (!b))ᶜ
  have hopen : IsOpen U := isOpen_iUnion fun i => tubeImage_open A t i
  have hK : IsCompact K := (hopen.isClosed_compl.inter (D.openSide (!b)).isClosed_compl).isCompact
  have htraces : (⋃ i, range (D.curves i).path) ⊆ U := by
    intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    refine mem_iUnion.mpr ⟨i, ?_⟩
    rw [tubeImage_split A ht i]
    exact Or.inl (Or.inl hi)
  have hsub : K ⊆ D.side b := by
    intro x hx
    have hc : x ∈ (⋃ i, range (D.curves i).path)ᶜ := fun h => hx.1 (htraces h)
    rw [← D.complement] at hc
    cases b
    · exact hc.resolve_right hx.2
    · exact hc.resolve_left hx.2
  have he : (⋃ q : Adjacent A b, actualTail A b r q)ᶜ = Subtype.val ⁻¹' K := by
    ext p
    constructor
    · intro hp
      refine ⟨?_, ?_⟩
      · intro h
        obtain ⟨i, hi⟩ := mem_iUnion.mp h
        rw [tubeImage_split A ht i] at hi
        rcases hi with (hi | hi) | hi
        · have hall : p.val ∈ D.side false ∪ D.side true := by
            cases b
            · exact Or.inl p.property
            · exact Or.inr p.property
          rw [D.complement] at hall
          exact hall (mem_iUnion.mpr ⟨i, hi⟩)
        · exact hp (mem_iUnion.mpr
            ⟨⟨(i, false), adjacent_of_half_meets A b (min_le_right _ _) p.property hi⟩, hi⟩)
        · exact hp (mem_iUnion.mpr
            ⟨⟨(i, true), adjacent_of_half_meets A b (min_le_right _ _) p.property hi⟩, hi⟩)
      · intro h
        cases b
        · exact Set.disjoint_left.mp D.sides_disjoint p.property h
        · exact Set.disjoint_left.mp D.sides_disjoint h p.property
    · intro hp h
      obtain ⟨⟨⟨i, s⟩, _⟩, hi⟩ := mem_iUnion.mp h
      apply hp.1
      refine mem_iUnion.mpr ⟨i, ?_⟩
      rw [tubeImage_split A ht i]
      cases s
      · exact Or.inl (Or.inr hi)
      · exact Or.inr hi
  rw [he]
  exact IsInducing.subtypeVal.isCompact_preimage' hK (by simpa only [Subtype.range_coe] using hsub)

private theorem collar_escapes (A : Collars D) (b : Bool) (i : Fin 3)
    (L : Set (D.side b)) (hL : IsCompact L) :
    ∃ δ > 0, ∀ (s : Bool), Disjoint (halfImage A δ (i, s)) (Subtype.val '' L) := by
  let K : Set X.val.carrier := Subtype.val '' L
  have hK : IsClosed K := (hL.image continuous_subtypeVal).isClosed
  let f : Plane → X.val.carrier := X.val.projection ∘ chart (A.axis i)
  have hf : Continuous f := (projection_continuous X.val).comp (chart (A.axis i)).continuous
  let P : Set Plane := {0} ×ˢ Icc 0 1
  have hP : IsCompact P := isCompact_singleton.prod isCompact_Icc
  have hdis : Disjoint P (f ⁻¹' K) := by
    apply Set.disjoint_left.mpr
    rintro ⟨u, t⟩ ⟨hu, _⟩ ⟨p, _, hp⟩
    have hu' : u = 0 := hu
    subst u
    have htrace : f (0, t) ∈ range (D.curves i).path := by
      rw [← CuffLifts.projected_carrier A.deck]
      exact mem_image_of_mem _ ((chart_carrier _ _).mpr rfl)
    have hall : p.val ∈ D.side false ∪ D.side true := by
      cases b
      · exact Or.inl p.property
      · exact Or.inr p.property
    rw [D.complement, hp] at hall
    exact hall (mem_iUnion.mpr ⟨i, htrace⟩)
  obtain ⟨δ, hδ, hd⟩ := Metric.exists_pos_forall_lt_edist hP (hK.preimage hf) hdis
  refine ⟨(δ : ℝ), by exact_mod_cast hδ, fun s => Set.disjoint_left.mpr ?_⟩
  rintro _ ⟨_, ⟨⟨u, t⟩, ht, rfl⟩, rfl⟩ hp
  obtain ⟨v, n, hv, he⟩ := reduce_period 0 t
  have hproj : f (u, v) = f (u, t) := by
    change X.val.projection (chart (A.axis i) (u, v)) =
      X.val.projection (chart (A.axis i) (u, t))
    rw [he, chart_add_int, projection_invariant]
  have hp' : (u, v) ∈ f ⁻¹' K := by
    change f (u, v) ∈ K
    rw [hproj]
    exact hp
  have hedist := hd (0, v) ⟨rfl, ⟨hv.1, by simpa using hv.2.le⟩⟩ (u, v) hp'
  rw [edist_nndist, ENNReal.coe_lt_coe] at hedist
  have hdist : (δ : ℝ) < dist ((0, v) : Plane) (u, v) := hedist
  rw [dist_prod_same_right, Real.dist_eq, zero_sub, abs_neg] at hdist
  exact (not_lt_of_ge hdist.le) (norm_half_coord ht.1)

def actualEnds (A : Collars D) (b : Bool) : EndBasis (D.side b) (Adjacent A b) where
  tail := actualTail A b
  monotone_tail q r s hrs := by
    have hle : min r.val A.width ≤ min s.val A.width :=
      min_le_min_right _ (show r.val ≤ s.val from hrs)
    exact preimage_mono (halfImage_mono A q.val hle)
  connected r q := by
    apply (halfImage_connected A (lt_min r.property A.positive) q.val).preimage_of_isOpenMap
      Subtype.val_injective (D.openSide b).isOpenMap_subtypeVal
    rw [Subtype.range_coe]
    exact (halfImage_mono A q.val (min_le_right _ _)).trans q.property
  open_tail r q := (halfImage_open A _ q.val).preimage continuous_subtypeVal
  disjoint r q q' h := (halves_disjoint A (min_le_right r.val A.width)
    (fun he => h (Subtype.ext he))).preimage _
  compact_core := by exact actual_core A b
  escapes L hL := by
    classical
    choose δ hδ hd using fun i => collar_escapes A b i L hL
    let r := Finset.univ.inf' Finset.univ_nonempty δ
    have hr : 0 < r := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ => hδ i
    refine ⟨⟨r, hr⟩, Set.disjoint_left.mpr ?_⟩
    intro p hp hLp
    obtain ⟨q, hq⟩ := mem_iUnion.mp hp
    have hle : min r A.width ≤ δ q.val.1 :=
      (min_le_left _ _).trans (Finset.inf'_le _ (Finset.mem_univ q.val.1))
    exact Set.disjoint_left.mp (hd q.val.1 q.val.2)
      (halfImage_mono A q.val hle hq) (mem_image_of_mem _ hLp)

end Bolza.PaperSkeleton.MetricPants.ActualEnds
