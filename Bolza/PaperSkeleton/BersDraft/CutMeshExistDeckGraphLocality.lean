/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThinPartJunctionStars
import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Topology.MetricSpace.Pseudo.Defs

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.CutMeshExistDeckGraphLocality

open Set Filter Topology Metric
open ThinPartNativeDirichlet ThinPartJunctionStars ThinPartAmbientCharts
open scoped UpperHalfPlane

variable {Y ι : Type*} [TopologicalSpace Y]
variable {Γ : Subgroup (ℍ ≃ᵢ ℍ)}

/-- The graph of the closed cut map of a native cell, with its first
coordinate developed by a deck motion. -/
def developedGraph (K : Set ℍ) (f : K → Y) (g : Γ) : Set (ℍ × Y) :=
  range (fun u : K => ((g : ℍ ≃ᵢ ℍ) u.val, f u))

theorem developedGraph_compact {K : Set ℍ} (hK : IsCompact K) {f : K → Y}
    (hf : Continuous f) (g : Γ) : IsCompact (developedGraph K f g) := by
  letI compactDomain : CompactSpace K := isCompact_iff_compactSpace.mp hK
  exact isCompact_range (((g : ℍ ≃ᵢ ℍ).continuous.comp continuous_subtypeVal).prodMk hf)

private theorem developedGraph_in_cell {K : Set ℍ} {f : K → Y} {x : ℍ}
    (hK : K ⊆ cell Γ x) {g : Γ} {z : ℍ} {y : Y} (h : (z, y) ∈ developedGraph K f g) :
    z ∈ translatedCell Γ x g := by
  obtain ⟨u, hu⟩ := h
  exact ⟨u.val, hK u.property, congrArg Prod.fst hu⟩

/-- Near a marked pair only developed graphs through that pair can
occur. Local finiteness is used on the native coordinate, and the graph
filter on the cut coordinate retains the signed bank at a cuff. -/
theorem exists_developedGraph_neighborhood [T2Space Y] [Finite ι]
    (hΓ : LocalDisjoint Γ) (x z : ℍ) (y : Y)
    (K : ι → Set ℍ) (f : (i : ι) → K i → Y)
    (hK : ∀ i, IsCompact (K i)) (hcell : ∀ i, K i ⊆ cell Γ x)
    (hf : ∀ i, Continuous (f i)) :
    ∃ r > 0, ∃ V : Set Y, V ∈ 𝓝 y ∧
      ∀ u ∈ ball z r, ∀ v ∈ V, ∀ (i : ι) (g : Γ),
        (u, v) ∈ developedGraph (K i) (f i) g → (z, y) ∈ developedGraph (K i) (f i) g := by
  obtain ⟨ε, hε, hnear⟩ := star_neighborhood Γ hΓ x z
  let J := {j : ι × Γ | j.2 ∈ star Γ x z ∧ (z, y) ∉ developedGraph (K j.1) (f j.1) j.2}
  have hJ : J.Finite :=
    ((Set.finite_univ : (univ : Set ι).Finite).prod (star_finite Γ hΓ x z)).subset
      (fun _ h => ⟨mem_univ _, h.1⟩)
  let E := ⋃ j ∈ J, developedGraph (K j.1) (f j.1) j.2
  have hE : IsClosed E := hJ.isClosed_biUnion fun j _ =>
    (developedGraph_compact (hK j.1) (hf j.1) j.2).isClosed
  have hz : (z, y) ∈ Eᶜ := by
    intro h
    obtain ⟨j, hj, he⟩ := mem_iUnion₂.mp h
    exact hj.2 he
  obtain ⟨U, hU, V, hV, hsub⟩ := mem_nhds_prod_iff.mp (hE.isOpen_compl.mem_nhds hz)
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hU
  refine ⟨min ε δ, lt_min hε hδ, V, hV, fun u hu v hv i g hg => ?_⟩
  have huε : u ∈ ball z ε := ball_subset_ball (min_le_left _ _) hu
  have huδ : u ∈ ball z δ := ball_subset_ball (min_le_right _ _) hu
  by_contra hn
  have hJ' : (i, g) ∈ J := ⟨hnear u huε g (developedGraph_in_cell (hcell i) hg), hn⟩
  exact (hsub ⟨hball huδ, hv⟩) (mem_iUnion₂.mpr ⟨(i, g), hJ', hg⟩)

/-- Restrict graph localization to any continuous local development into
the cut, including a map defined only on one closed bank. -/
theorem exists_developedGraph_along_chart [T2Space Y] [Finite ι]
    (hΓ : LocalDisjoint Γ) (x : ℍ) (K : ι → Set ℍ) (f : (i : ι) → K i → Y)
    (hK : ∀ i, IsCompact (K i)) (hcell : ∀ i, K i ⊆ cell Γ x)
    (hf : ∀ i, Continuous (f i)) {B : Set ℍ} (F : B → Y) (hF : Continuous F) (z : B) :
    ∃ r > 0, ∀ u : B, u.val ∈ ball z.val r → ∀ (i : ι) (g : Γ),
      (u.val, F u) ∈ developedGraph (K i) (f i) g →
      (z.val, F z) ∈ developedGraph (K i) (f i) g := by
  obtain ⟨ε, hε, V, hV, hclose⟩ :=
    exists_developedGraph_neighborhood hΓ x z.val (F z) K f hK hcell hf
  obtain ⟨δ, hδ, hsub⟩ :=
    Metric.mem_nhds_iff.mp (hF.continuousAt.preimage_mem_nhds hV)
  refine ⟨min ε δ, lt_min hε hδ, fun u hu i g hg => ?_⟩
  have huε : u.val ∈ ball z.val ε := ball_subset_ball (min_le_left _ _) hu
  have huδ : u ∈ ball z δ := by
    change u.val ∈ ball z.val δ
    exact ball_subset_ball (min_le_right ε δ) hu
  exact hclose u.val huε (F u) (hsub huδ) i g hg

end Bolza.PaperSkeleton.BersDraft.CutMeshExistDeckGraphLocality
