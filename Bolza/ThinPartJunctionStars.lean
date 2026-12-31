/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThinPartAngularMeasure

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Bolza.ThinPartJunctionStars
open Topology Set Metric
open scoped UpperHalfPlane
open ThinPartNativeDirichlet ThinPartBisectorMeasure ThinPartBisectorIntersections
open ThinPartAmbientCharts ThinPartEmbeddedCollar ThinPartNativeMinimum

/-- The literal translated actual nearest-orbit cell. -/
def translatedCell (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (x : ℍ) (g : Γ) : Set ℍ :=
  (g : ℍ ≃ᵢ ℍ) '' cell Γ x

theorem mem_translatedCell (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (x z : ℍ) (g : Γ) :
    z∈translatedCell Γ x g ↔ (g : ℍ ≃ᵢ ℍ).symm z∈cell Γ x := by
  constructor
  · rintro ⟨q,hq,rfl⟩
    simpa only [(g : ℍ ≃ᵢ ℍ).symm_apply_apply] using hq
  · intro hq
    exact ⟨_,hq,(g : ℍ ≃ᵢ ℍ).apply_symm_apply z⟩

theorem translatedCell_closed (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (x : ℍ) (g : Γ) :
    IsClosed (translatedCell Γ x g) := by
  have he : translatedCell Γ x g=(g : ℍ ≃ᵢ ℍ).symm ⁻¹' cell Γ x := by
    ext z
    exact mem_translatedCell Γ x z g
  rw [he]
  exact (cell_closed Γ x).preimage (g : ℍ ≃ᵢ ℍ).symm.continuous

/-- All actual cells incident at an upstairs point, including singleton incidences. -/
def star (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (x z : ℍ) : Set Γ :=
  {g | z∈translatedCell Γ x g}

theorem star_iff_minimal (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (x z : ℍ) (g : Γ) :
    g∈star Γ x z ↔ ∀ k : Γ,dist z ((g : ℍ ≃ᵢ ℍ) x)≤dist z ((k : ℍ ≃ᵢ ℍ) x) := by
  rw [star,mem_setOf_eq,mem_translatedCell,inverse_cell_iff_minimal]

theorem star_nonempty (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ) (x z : ℍ) :
    (star Γ x z).Nonempty := by
  obtain ⟨g,q,hq,hgq⟩ := translates_cover Γ h x z
  exact ⟨g,q,hq,hgq⟩

/-- A cell meeting the actual unit ball has a quantitatively bounded actual orbit center. -/
theorem nearby_center_bound (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (x z u : ℍ) (g : Γ)
    (hu : u∈ball z 1) (hg : u∈translatedCell Γ x g) :
    dist x ((g : ℍ ≃ᵢ ℍ) x)≤2*(dist z x+1) := by
  have hm := (star_iff_minimal Γ x u g).mp hg 1
  simp only [OneMemClass.coe_one,IsometryEquiv.coe_one,id_eq] at hm
  have ht := dist_triangle x u ((g : ℍ ≃ᵢ ℍ) x)
  rw [dist_comm x u] at ht
  have ht' := dist_triangle u z x
  change dist u z<1 at hu
  linarith

/-- Actual cell translates are locally finite, with no compact-quotient assumption. -/
theorem translated_locallyFinite (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ) (x : ℍ) :
    LocallyFinite (translatedCell Γ x) := by
  intro z
  refine ⟨ball z 1,isOpen_ball.mem_nhds (mem_ball_self (by norm_num)),?_⟩
  apply (orbit_finite Γ h x (2*(dist z x+1))).subset
  rintro g ⟨u,hg,hu⟩
  exact nearby_center_bound Γ x z u g hu hg

theorem star_finite (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ) (x z : ℍ) :
    (star Γ x z).Finite := by
  apply (orbit_finite Γ h x (2*dist z x)).subset
  intro g hg
  have hm := (star_iff_minimal Γ x z g).mp hg 1
  simp only [OneMemClass.coe_one,IsometryEquiv.coe_one,id_eq] at hm
  have ht := dist_triangle x z ((g : ℍ ≃ᵢ ℍ) x)
  rw [dist_comm x z] at ht
  change dist x ((g : ℍ ≃ᵢ ℍ) x)≤2*dist z x
  linarith

/-- A sufficiently small actual ball meets no translated cell outside the full incident star. -/
theorem star_neighborhood (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ) (x z : ℍ) :
    ∃ ε : ℝ,0<ε ∧ ∀ u∈ball z ε,∀ g : Γ,
      u∈translatedCell Γ x g → g∈star Γ x z := by
  let S := {g : Γ | dist x ((g : ℍ ≃ᵢ ℍ) x)≤2*(dist z x+1)}
  have hS : S.Finite := orbit_finite Γ h x (2*(dist z x+1))
  let T := S \ star Γ x z
  let E := ⋃ g∈T,translatedCell Γ x g
  have hc : IsClosed E := (hS.subset sdiff_subset).isClosed_biUnion (fun g _ => translatedCell_closed Γ x g)
  have hz : z∈Eᶜ := by
    intro hzE
    obtain ⟨g,hg⟩ := mem_iUnion.mp hzE
    obtain ⟨hg,hz⟩ := mem_iUnion.mp hg
    exact hg.2 hz
  obtain ⟨δ,hδ,hball⟩ := Metric.isOpen_iff.mp hc.isOpen_compl z hz
  refine ⟨min 1 δ,lt_min (by norm_num) hδ,?_⟩
  intro u hu g hg
  by_contra hn
  have hu1 : u∈ball z 1 := by
    exact lt_of_lt_of_le (show dist u z<min 1 δ from hu) (min_le_left _ _)
  have huδ : u∈ball z δ := by
    exact lt_of_lt_of_le (show dist u z<min 1 δ from hu) (min_le_right _ _)
  apply hball huδ
  exact mem_iUnion.mpr ⟨g,mem_iUnion.mpr ⟨⟨nearby_center_bound Γ x z u g hu1 hg,hn⟩,hg⟩⟩

/-- The full finite actual star covers a genuine neighborhood, not just almost every point. -/
theorem star_local_cover (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ) (x z : ℍ) :
    ∃ ε : ℝ,0<ε ∧ ball z ε ⊆ ⋃ g : star Γ x z,translatedCell Γ x g := by
  obtain ⟨ε,hε,hs⟩ := star_neighborhood Γ h x z
  refine ⟨ε,hε,?_⟩
  intro u hu
  obtain ⟨g,q,hq,he⟩ := translates_cover Γ h x u
  have hg : u∈translatedCell Γ x g := ⟨q,hq,he⟩
  exact mem_iUnion.mpr ⟨⟨g,hs u hu g hg⟩,hg⟩

/-- All actual closed-cell representatives of one actual quotient point. -/
def cellFiber (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (x z : ℍ) : Set ℍ :=
  {q | q∈cell Γ x ∧ ambientProjection Γ q=ambientProjection Γ z}

/-- Every incident translated cell supplies its literal original-cell representative. -/
def representative (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (x z : ℍ) (g : star Γ x z) : cellFiber Γ x z :=
  ⟨(g.val : ℍ ≃ᵢ ℍ).symm z,(mem_translatedCell Γ x z g).mp g.property,
    by simpa only [(g.val : ℍ ≃ᵢ ℍ).apply_symm_apply] using
      (projection_invariant Γ g.val ((g.val : ℍ ≃ᵢ ℍ).symm z)).symm⟩

theorem representative_injective (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ) (x z : ℍ) :
    Function.Injective (representative Γ x z) := by
  intro g k he
  apply Subtype.ext
  apply inv_injective
  apply orbit_injective Γ h z
  exact congrArg Subtype.val he

theorem representative_surjective (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (x z : ℍ) :
    Function.Surjective (representative Γ x z) := by
  intro q
  obtain ⟨g,hg⟩ := (ambientProjection_eq_iff Γ q.val z).mp q.property.2
  let G : star Γ x z := ⟨g,q,q.property.1,hg⟩
  refine ⟨G,Subtype.ext ?_⟩
  change (g : ℍ ≃ᵢ ℍ).symm z=q.val
  exact (congrArg (g : ℍ ≃ᵢ ℍ).symm hg).symm.trans ((g : ℍ ≃ᵢ ℍ).symm_apply_apply q.val)

/-- Full actual star cells and all actual quotient representatives are canonically equivalent. -/
def starEquivFiber (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ) (x z : ℍ) :
    star Γ x z ≃ cellFiber Γ x z :=
  Equiv.ofBijective (representative Γ x z) ⟨representative_injective Γ h x z,representative_surjective Γ x z⟩

theorem cellFiber_finite (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ) (x z : ℍ) :
    (cellFiber Γ x z).Finite := by
  have he : cellFiber Γ x z=(fun g : star Γ x z => (representative Γ x z g).val) '' univ := by
    ext q
    constructor
    · intro hq
      obtain ⟨g,hg⟩ := representative_surjective Γ x z ⟨q,hq⟩
      exact ⟨g,mem_univ _,congrArg Subtype.val hg⟩
    · rintro ⟨g,_,rfl⟩
      exact (representative Γ x z g).property
  rw [he]
  letI : Finite (star Γ x z) := (star_finite Γ h x z).to_subtype
  exact (Set.toFinite (univ : Set (star Γ x z))).image _

/-- Every representative of an actual junction is itself an actual junction. -/
theorem representative_junction (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (x z : ℍ)
    (hz : z∈junctions Γ x) (g : star Γ x z) :
    (representative Γ x z g).val∈junctions Γ x := by
  by_cases hg : g.val=1
  · change (g.val : ℍ ≃ᵢ ℍ).symm z∈junctions Γ x
    have he : (g.val : ℍ ≃ᵢ ℍ).symm z=z := by rw [hg]; rfl
    rw [he]
    exact hz
  · exact junction_inverse Γ x z g hg hz ⟨hz.1,g.property⟩

/-- On an actual junction fiber the full cell fiber is exactly the junction fiber. -/
theorem junction_fiber_eq (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (x z : ℍ) (hz : z∈junctions Γ x) :
    cellFiber Γ x z={q | q∈junctions Γ x ∧ ambientProjection Γ q=ambientProjection Γ z} := by
  ext q
  constructor
  · intro hq
    obtain ⟨g,hg⟩ := representative_surjective Γ x z ⟨q,hq⟩
    have hj := representative_junction Γ x z hz g
    rw [hg] at hj
    exact ⟨hj,hq.2⟩
  · rintro ⟨hq,he⟩
    exact ⟨hq.1,he⟩

/-- On the original cell the incident centers are precisely the actual tied orbit centers. -/
theorem star_iff_equal (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (x z : ℍ) (hz : z∈cell Γ x) (g : Γ) :
    g∈star Γ x z ↔ dist z x=dist z ((g : ℍ ≃ᵢ ℍ) x) := by
  rw [star,mem_setOf_eq,mem_translatedCell,inverse_cell_iff_equal Γ x z g hz]

theorem one_mem_star (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (x z : ℍ) (hz : z∈cell Γ x) :
    (1 : Γ)∈star Γ x z := by
  apply (star_iff_equal Γ x z hz 1).mpr
  simp

/-- Recentring the original point reindexes the entire actual star by actual group multiplication. -/
theorem star_recenter (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (x z : ℍ) (g k : Γ) :
    k∈star Γ x ((g : ℍ ≃ᵢ ℍ).symm z) ↔ g*k∈star Γ x z := by
  constructor
  · rintro ⟨q,hq,he⟩
    refine ⟨q,hq,?_⟩
    change (g : ℍ ≃ᵢ ℍ) ((k : ℍ ≃ᵢ ℍ) q)=z
    rw [he,(g : ℍ ≃ᵢ ℍ).apply_symm_apply]
  · rintro ⟨q,hq,he⟩
    refine ⟨q,hq,?_⟩
    change (g : ℍ ≃ᵢ ℍ) ((k : ℍ ≃ᵢ ℍ) q)=z at he
    exact (congrArg (g : ℍ ≃ᵢ ℍ).symm he).symm.trans
      ((g : ℍ ≃ᵢ ℍ).symm_apply_apply ((k : ℍ ≃ᵢ ℍ) q)) |>.symm

/-- A singleton star gives an actual whole ball in the original cell. -/
theorem singleton_star_interior (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ) (x z : ℍ)
    (hs : star Γ x z={(1 : Γ)}) : z∈interior (cell Γ x) := by
  obtain ⟨ε,hε,hcover⟩ := star_local_cover Γ h x z
  have hb : ball z ε ⊆ cell Γ x := by
    intro u hu
    obtain ⟨g,hg⟩ := mem_iUnion.mp (hcover hu)
    have hg1 : g.val=1 := by simpa only [hs,mem_singleton_iff] using g.property
    obtain ⟨q,hq,he⟩ := hg
    have hqu : q=u := by simpa only [hg1,OneMemClass.coe_one,IsometryEquiv.coe_one,id_eq] using he
    exact hqu ▸ hq
  exact (interior_maximal hb isOpen_ball) (mem_ball_self hε)

/-- The full actual star at an original-cell interior point contains only the identity. -/
theorem interior_star_singleton (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ) (x z : ℍ)
    (hz : z∈interior (cell Γ x)) : star Γ x z={(1 : Γ)} := by
  have hzC := interior_subset hz
  ext g
  constructor
  · intro hg
    by_cases hgone : g=1
    · exact hgone
    · have hf := ThinPartCellSides.overlap_subset_frontier Γ h x g hgone ⟨hzC,hg⟩
      exact False.elim (hf.2 hz)
  · intro hg
    rw [mem_singleton_iff] at hg
    subst g
    exact one_mem_star Γ x z hzC

/-- At a boundary point, the whole star has a nonidentity member, without compactness. -/
theorem frontier_star_nontrivial (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ) (x z : ℍ)
    (hz : z∈frontier (cell Γ x)) : ∃ g∈star Γ x z,g≠1 := by
  have hzC : z∈cell Γ x := by
    have ht := hz.1
    rwa [(cell_closed Γ x).closure_eq] at ht
  by_contra hn
  have hs : star Γ x z={(1 : Γ)} := by
    ext g
    constructor
    · intro hg
      by_contra hgne
      exact hn ⟨g,hg,hgne⟩
    · intro hg
      rw [mem_singleton_iff] at hg
      subst g
      exact one_mem_star Γ x z hzC
  exact hz.2 (singleton_star_interior Γ h x z hs)

/-- Away from junctions, a second incident cell leaves precisely two members in the full star. -/
theorem nonjunction_star_pair (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (x z : ℍ)
    (hz : z∈cell Γ x) (hj : z∉junctions Γ x) (g : Γ)
    (hg : g∈star Γ x z) (hg1 : g≠1) : star Γ x z={(1 : Γ),g} := by
  ext k
  constructor
  · intro hk
    by_cases hk1 : k=1
    · exact Or.inl hk1
    · by_cases hkg : k=g
      · exact Or.inr hkg
      · exact False.elim (hj ⟨hz,g,k,hg1,hk1,Ne.symm hkg,
          (star_iff_equal Γ x z hz g).mp hg,(star_iff_equal Γ x z hz k).mp hk⟩)
  · rintro (rfl|rfl)
    · exact one_mem_star Γ x z hz
    · exact hg

/-- A genuine actual junction has at least three distinct incident actual cells. -/
theorem junction_star_triple (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (x z : ℍ) (hz : z∈junctions Γ x) :
    ∃ g k : Γ,g≠1 ∧ k≠1 ∧ g≠k ∧ (1 : Γ)∈star Γ x z ∧
      g∈star Γ x z ∧ k∈star Γ x z := by
  obtain ⟨hzC,g,k,hg,hk,hgk,he⟩ := hz
  exact ⟨g,k,hg,hk,hgk,one_mem_star Γ x z hzC,
    (star_iff_equal Γ x z hzC g).mpr he.1,(star_iff_equal Γ x z hzC k).mpr he.2⟩

/-- Actual quotient junction classes, defined by the installed projection rather than a supplied partition. -/
def quotientJunctions (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (x : ℍ) : Set (Ambient Γ) :=
  ambientProjection Γ '' junctions Γ x

theorem quotientJunctions_finite (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ)
    [CompactSpace (Ambient Γ)] (x : ℍ) : (quotientJunctions Γ x).Finite :=
  (junctions_finite Γ h x).image _

/-- Every actual quotient junction class has a finite complete original-cell fiber, all of it junctions. -/
theorem quotient_junction_fiber (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ) (x : ℍ)
    (q : quotientJunctions Γ x) :
    ∃ z∈junctions Γ x,ambientProjection Γ z=q.val ∧
      (star Γ x z).Finite ∧
      cellFiber Γ x z={u | u∈junctions Γ x ∧ ambientProjection Γ u=q.val} := by
  obtain ⟨z,hz,he⟩ := q.property
  exact ⟨z,hz,he,star_finite Γ h x z,by rw [junction_fiber_eq Γ x z hz,he]⟩

/-- An actual noncompact cyclic boundary point has a nontrivial finite complete local star. -/
theorem genuine_cyclic_star :
    ∃ g : ThinPartEmbeddedCollar.periodGroup 1,g≠1 ∧
      (1 : ThinPartEmbeddedCollar.periodGroup 1)∈star (ThinPartEmbeddedCollar.periodGroup 1)
        (ThinPartBisectorGeodesics.verticalLine 0 0) (ThinPartBisectorGeodesics.verticalLine 0 (1/2)) ∧
      g∈star (ThinPartEmbeddedCollar.periodGroup 1)
        (ThinPartBisectorGeodesics.verticalLine 0 0) (ThinPartBisectorGeodesics.verticalLine 0 (1/2)) ∧
      (star (ThinPartEmbeddedCollar.periodGroup 1)
        (ThinPartBisectorGeodesics.verticalLine 0 0) (ThinPartBisectorGeodesics.verticalLine 0 (1/2))).Finite := by
  obtain ⟨g,hg,ho,_⟩ := ThinPartCellSides.genuine_cyclic_frontier
  exact ⟨g,hg,one_mem_star _ _ _ ho.1,ho.2,star_finite _ (cyclic_localDisjoint 1) _ _⟩

/-- In a genuine whole neighborhood, each incident cell is defined by just the finite star comparisons. -/
theorem star_local_description (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ) (x z : ℍ) :
    ∃ ε : ℝ,0<ε ∧ ∀ u∈ball z ε,∀ g∈star Γ x z,
      (u∈translatedCell Γ x g ↔ ∀ k∈star Γ x z,
        dist u ((g : ℍ ≃ᵢ ℍ) x)≤dist u ((k : ℍ ≃ᵢ ℍ) x)) := by
  obtain ⟨ε,hε,hs⟩ := star_neighborhood Γ h x z
  refine ⟨ε,hε,?_⟩
  intro u hu g hg
  constructor
  · intro hgu k _
    exact (star_iff_minimal Γ x u g).mp hgu k
  · intro hm
    obtain ⟨k,q,hq,he⟩ := translates_cover Γ h x u
    have hk : u∈translatedCell Γ x k := ⟨q,hq,he⟩
    apply (star_iff_minimal Γ x u g).mpr
    intro a
    exact (hm k (hs u hu k hk)).trans ((star_iff_minimal Γ x u k).mp hk a)

/-- The local star description is literally the finite affine distance-cut system in the actual coordinates. -/
theorem star_local_cuts (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ) (x z : ℍ) :
    ∃ ε : ℝ,0<ε ∧ ∀ u∈ball z ε,∀ g∈star Γ x z,
      (u∈translatedCell Γ x g ↔ ∀ k∈star Γ x z,
        ThinPartNativeHalfspaces.cut ((g : ℍ ≃ᵢ ℍ) x) ((k : ℍ ≃ᵢ ℍ) x)
          (ThinPartNativeHalfspaces.coordinates u)≤0) := by
  obtain ⟨ε,hε,hs⟩ := star_local_description Γ h x z
  refine ⟨ε,hε,?_⟩
  intro u hu g hg
  rw [hs u hu g hg]
  exact forall_congr' (fun k => forall_congr' (fun _ => ThinPartNativeHalfspaces.distance_le_iff_cut u _ _))

/-- All incident orbit centers are exactly tied at the point, including points outside the original cell. -/
theorem star_centers_tied (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (x z : ℍ)
    (g k : Γ) (hg : g∈star Γ x z) (hk : k∈star Γ x z) :
    dist z ((g : ℍ ≃ᵢ ℍ) x)=dist z ((k : ℍ ≃ᵢ ℍ) x) :=
  le_antisymm ((star_iff_minimal Γ x z g).mp hg k) ((star_iff_minimal Γ x z k).mp hk g)

/-- Pairwise actual translated-cell overlaps lie on their actual distinct-center bisector. -/
theorem translated_overlap_bisector (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (x : ℍ) (g k : Γ) :
    translatedCell Γ x g ∩ translatedCell Γ x k ⊆
      {u | dist u ((g : ℍ ≃ᵢ ℍ) x)=dist u ((k : ℍ ≃ᵢ ℍ) x)} := by
  rintro u ⟨hg,hk⟩
  exact star_centers_tied Γ x u g k hg hk

/-- Distinct translated actual cells have null overlaps without assuming a measure-preservation adapter. -/
theorem translated_overlap_null (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ) (x : ℍ)
    (g k : Γ) (hne : g≠k) :
    (MeasureTheory.volume : MeasureTheory.Measure ℍ)
      (translatedCell Γ x g ∩ translatedCell Γ x k)=0 := by
  apply MeasureTheory.measure_mono_null (translated_overlap_bisector Γ x g k)
  exact bisector_null _ _ (fun he => hne (orbit_injective Γ h x he.symm))

/-- Actual orbit separation makes the center star exactly the identity, without compactness. -/
theorem center_star (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ) (x : ℍ) :
    star Γ x x={(1 : Γ)} := by
  obtain ⟨r,hr,hball⟩ := contains_ball Γ h x
  exact interior_star_singleton Γ h x x ((interior_maximal hball isOpen_ball) (mem_ball_self hr))

/-- An actual open quotient chart neighborhood is covered by the full finite star, with literal
original-cell representatives and the actual projection law on every point. -/
theorem quotient_star_neighborhood (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ) (x z : ℍ) :
    ∃ U : Set (Ambient Γ),IsOpen U ∧ ambientProjection Γ z∈U ∧ U⊆(branch Γ h z).source ∧
      ∀ q∈U,∃ g : star Γ x z,∃ u∈cell Γ x,
        (g.val : ℍ ≃ᵢ ℍ) u=branch Γ h z q ∧ ambientProjection Γ u=q := by
  obtain ⟨ε,hε,hcover⟩ := star_local_cover Γ h x z
  let U := (branch Γ h z).source ∩ (branch Γ h z) ⁻¹' ball z ε
  refine ⟨U,(branch Γ h z).isOpen_inter_preimage isOpen_ball,?_,inter_subset_left,?_⟩
  · exact ⟨branch_source Γ h z,by rw [mem_preimage,branch_center]; exact mem_ball_self hε⟩
  · intro q hq
    obtain ⟨g,hg⟩ := mem_iUnion.mp (hcover hq.2)
    obtain ⟨u,hu,he⟩ := hg
    refine ⟨g,u,hu,he,?_⟩
    have hp := projection_invariant Γ g.val u
    rw [he,branch_section Γ h z q hq.1] at hp
    exact hp.symm

end Bolza.ThinPartJunctionStars
