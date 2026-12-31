/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThinPartNativeHalfspaces

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Bolza.ThinPartBisectorMeasure
open MeasureTheory Set Metric
open scoped UpperHalfPlane
open ThinPartNativeHalfspaces

/-- Euclidean null images give actual hyperbolic null sets through the library's weighted measure. -/
theorem upper_null_of_image (s : Set ℍ)
    (hs : (volume : Measure ℂ) (UpperHalfPlane.coe '' s) = 0) :
    (volume : Measure ℍ) s = 0 := by
  rw [UpperHalfPlane.volume_eq_lintegral,Measure.restrict_eq_zero.mpr hs,lintegral_zero_measure]

/-- A literal real-center circle has zero actual hyperbolic area, including arbitrary radii. -/
theorem circle_null (c r : ℝ) :
    (volume : Measure ℍ) {z | dist (z : ℂ) (c : ℂ) = r} = 0 := by
  apply upper_null_of_image
  apply measure_mono_null _ (Measure.addHaar_sphere (volume : Measure ℂ) (c : ℂ) r)
  rintro _ ⟨z,hz,rfl⟩
  exact hz

/-- Different-height actual hyperbolic bisectors are null for the actual library hyperbolic volume. -/
theorem bisector_null_different_heights (x y : ℍ) (h : y.im ≠ x.im) :
    (volume : Measure ℍ) {z | dist z x = dist z y} = 0 := by
  apply measure_mono_null _ (circle_null (circleCenter x y) (Real.sqrt (circleRadiusSq x y)))
  intro z hz
  apply (sq_eq_sq₀ dist_nonneg (Real.sqrt_nonneg _)).mp
  rw [Real.sq_sqrt (circle_radius_positive x y h).le]
  have he := (bisector_circle z x y h).mp hz
  rw [Complex.dist_eq,Complex.sq_norm]
  simpa [Complex.normSq_apply,pow_two] using he

/-- The literal complex vertical line is the inverse image of a null product set. -/
theorem complex_vertical_null (c : ℝ) :
    (volume : Measure ℂ) {z | z.re=c} = 0 := by
  have he := Complex.volume_preserving_equiv_real_prod.measure_preimage_emb
    Complex.measurableEquivRealProd.measurableEmbedding ({c} ×ˢ (Set.univ : Set ℝ))
  have hpre : Complex.measurableEquivRealProd ⁻¹' ({c} ×ˢ (Set.univ : Set ℝ)) =
      {z : ℂ | z.re=c} := by
    ext z
    simp
  have hzero : (volume : Measure (ℝ × ℝ)) ({c} ×ˢ (Set.univ : Set ℝ)) = 0 := by
    change ((volume : Measure ℝ).prod (volume : Measure ℝ)) ({c} ×ˢ (Set.univ : Set ℝ)) = 0
    rw [Measure.prod_prod]
    simp
  rw [hpre,hzero] at he
  exact he

/-- The actual hyperbolic measure of a literal vertical line is zero. -/
theorem vertical_null (c : ℝ) : (volume : Measure ℍ) {z | z.re=c} = 0 := by
  apply upper_null_of_image
  apply measure_mono_null _ (complex_vertical_null c)
  rintro _ ⟨z,hz,rfl⟩
  exact hz

/-- The equal-height, distinct-anchor case is retained alongside the circle case. -/
theorem bisector_null_equal_heights (x y : ℍ) (hh : y.im=x.im) (hr : y.re ≠ x.re) :
    (volume : Measure ℍ) {z | dist z x=dist z y} = 0 := by
  apply measure_mono_null _ (vertical_null ((x.re+y.re)/2))
  intro z hz
  exact (bisector_vertical z x y hh hr).mp hz

/-- Every distinct-anchor actual hyperbolic bisector has zero actual hyperbolic area. -/
theorem bisector_null (x y : ℍ) (hxy : y ≠ x) :
    (volume : Measure ℍ) {z | dist z x=dist z y} = 0 := by
  by_cases hh : y.im=x.im
  · have hr : y.re ≠ x.re := by
      intro he
      apply hxy
      apply UpperHalfPlane.ext
      exact Complex.ext he hh
    exact bisector_null_equal_heights x y hh hr
  · exact bisector_null_different_heights x y hh

/-- The actual separated native orbit excludes the coincident-anchor degeneracy. -/
theorem native_bisector_null (Γ : Subgroup (ℍ ≃ᵢ ℍ))
    (h : ThinPartAmbientCharts.LocalDisjoint Γ) (x : ℍ) (g : Γ) (hg : g≠1) :
    (volume : Measure ℍ) {z | dist z x=dist z ((g : ℍ ≃ᵢ ℍ) x)} = 0 := by
  apply bisector_null
  intro he
  obtain ⟨r,hr,hsep⟩ := ThinPartNativeMinimum.orbit_separation Γ h x
  have hs := hsep 1 g (Ne.symm hg)
  simp only [OneMemClass.coe_one,IsometryEquiv.coe_one,id_eq,he,dist_self] at hs
  linarith

/-- A finite family of actual strict comparisons has a quantitative interior ball. -/
theorem finite_strict_ball (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (x z : ℍ) (S : Finset Γ) :
    (∀ g∈S, g≠1 → dist z x<dist z ((g : ℍ ≃ᵢ ℍ) x)) →
      ∃ e>0, ∀ u∈ball z e, ∀ g∈S, g≠1 → dist u x<dist u ((g : ℍ ≃ᵢ ℍ) x) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    intro _
    exact ⟨1,zero_lt_one,by simp⟩
  | @insert g S hnot ih =>
    intro hs
    obtain ⟨e,he,hb⟩ := ih (fun k hk => hs k (Finset.mem_insert_of_mem hk))
    by_cases hg : g=1
    · refine ⟨e,he,?_⟩
      intro u hu k hk hk1
      rcases Finset.mem_insert.mp hk with hk | hk
      · exact False.elim (hk1 (hk.trans hg))
      · exact hb u hu k hk hk1
    · let d := dist z ((g : ℍ ≃ᵢ ℍ) x)-dist z x
      have hd : 0<d := sub_pos.mpr (hs g (Finset.mem_insert_self _ _) hg)
      refine ⟨min e (d/4),lt_min he (by positivity),?_⟩
      intro u hu k hk hk1
      change dist u z<min e (d/4) at hu
      have hue : u∈ball z e := by
        change dist u z<e
        exact lt_of_lt_of_le hu (min_le_left _ _)
      rcases Finset.mem_insert.mp hk with hk | hk
      · subst k
        have hud : dist u z<d/4 := lt_of_lt_of_le hu (min_le_right _ _)
        have h₁ := dist_triangle u z x
        have h₂ := dist_triangle z u ((g : ℍ ≃ᵢ ℍ) x)
        rw [dist_comm z u] at h₂
        dsimp [d] at hud
        linarith
      · exact hb u hue k hk hk1

/-- Finite actual native bisectors; proof indices exclude the identity equality. -/
def finiteBisectors (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (x : ℍ) (S : Finset Γ) : Set ℍ :=
  ⋃ g : S, ⋃ (_ : (g : Γ)≠1), {z | dist z x=dist z (((g : Γ) : ℍ ≃ᵢ ℍ) x)}

/-- Strict inequalities of a whole finite description give actual cell interior. -/
theorem strict_interior (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (x z : ℍ) (S : Finset Γ)
    (hd : ThinPartNativeDirichlet.cell Γ x =
      {u | ∀ g∈S, dist u x≤dist u ((g : ℍ ≃ᵢ ℍ) x)})
    (hz : ∀ g∈S, g≠1 → dist z x<dist z ((g : ℍ ≃ᵢ ℍ) x)) :
    z∈interior (ThinPartNativeDirichlet.cell Γ x) := by
  obtain ⟨e,he,hb⟩ := finite_strict_ball Γ x z S hz
  have hsub : ball z e ⊆ ThinPartNativeDirichlet.cell Γ x := by
    intro u hu
    rw [hd]
    intro g hg
    by_cases hgone : g=1
    · subst g
      simp
    · exact (hb u hu g hg hgone).le
  exact (interior_maximal hsub isOpen_ball) (mem_ball_self he)

/-- Every actual frontier point satisfies a nonidentity active bisector equality. -/
theorem frontier_subset_finiteBisectors (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (x : ℍ) (S : Finset Γ)
    (hd : ThinPartNativeDirichlet.cell Γ x =
      {u | ∀ g∈S, dist u x≤dist u ((g : ℍ ≃ᵢ ℍ) x)}) :
    frontier (ThinPartNativeDirichlet.cell Γ x) ⊆ finiteBisectors Γ x S := by
  intro z hz
  change z∈closure (ThinPartNativeDirichlet.cell Γ x) \ interior (ThinPartNativeDirichlet.cell Γ x) at hz
  have hzD := hz.1
  rw [(ThinPartNativeDirichlet.cell_closed Γ x).closure_eq] at hzD
  by_contra hn
  have hs : ∀ g∈S, g≠1 → dist z x<dist z ((g : ℍ ≃ᵢ ℍ) x) := by
    intro g hg hgne
    apply lt_of_le_of_ne (hzD g)
    intro he
    apply hn
    exact mem_iUnion.mpr ⟨⟨g,hg⟩,mem_iUnion.mpr ⟨hgne,he⟩⟩
  exact hz.2 (strict_interior Γ x z S hd hs)

/-- The finite nonidentity candidate union is null without a countability assumption on Γ. -/
theorem finiteBisectors_null (Γ : Subgroup (ℍ ≃ᵢ ℍ))
    (h : ThinPartAmbientCharts.LocalDisjoint Γ) (x : ℍ) (S : Finset Γ) :
    (volume : Measure ℍ) (finiteBisectors Γ x S) = 0 := by
  apply measure_iUnion_null
  intro g
  apply measure_iUnion_null
  intro hg
  exact native_bisector_null Γ h x (g : Γ) hg

/-- Whole compact native cell frontiers are null for the actual upstairs hyperbolic measure. -/
theorem cell_frontier_null (Γ : Subgroup (ℍ ≃ᵢ ℍ))
    (h : ThinPartAmbientCharts.LocalDisjoint Γ) [CompactSpace (ThinPartEmbeddedCollar.Ambient Γ)]
    (x : ℍ) : (volume : Measure ℍ) (frontier (ThinPartNativeDirichlet.cell Γ x)) = 0 := by
  obtain ⟨R,_,hS,hd⟩ := whole_finite_constraints Γ h x
  let S : Finset Γ := hS.toFinset
  have hd' : ThinPartNativeDirichlet.cell Γ x =
      {u | ∀ g∈S, dist u x≤dist u ((g : ℍ ≃ᵢ ℍ) x)} := by
    simpa only [S,Set.Finite.mem_toFinset] using hd
  exact measure_mono_null (frontier_subset_finiteBisectors Γ x S hd')
    (finiteBisectors_null Γ h x S)

/-- The literal overlap with one translated closed cell; it may be empty or lower dimensional. -/
def cellOverlap (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (x : ℍ) (g : Γ) : Set ℍ :=
  ThinPartNativeDirichlet.cell Γ x ∩ (g : ℍ ≃ᵢ ℍ) '' ThinPartNativeDirichlet.cell Γ x

/-- Inverse transport of cell membership compares the transported center with every actual orbit point. -/
theorem inverse_cell_iff_minimal (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (x z : ℍ) (g : Γ) :
    (g : ℍ ≃ᵢ ℍ).symm z ∈ ThinPartNativeDirichlet.cell Γ x ↔
      ∀ k : Γ, dist z ((g : ℍ ≃ᵢ ℍ) x) ≤ dist z ((k : ℍ ≃ᵢ ℍ) x) := by
  have he (u : ℍ) : dist ((g : ℍ ≃ᵢ ℍ).symm z) u =
      dist z ((g : ℍ ≃ᵢ ℍ) u) := by
    have hh := (g : ℍ ≃ᵢ ℍ).dist_eq ((g : ℍ ≃ᵢ ℍ).symm z) u
    rw [(g : ℍ ≃ᵢ ℍ).apply_symm_apply] at hh
    exact hh.symm
  constructor
  · intro hz k
    have hk := hz (g⁻¹*k)
    rw [he x,he (((g⁻¹*k : Γ) : ℍ ≃ᵢ ℍ) x)] at hk
    change dist z ((g : ℍ ≃ᵢ ℍ) x) ≤
      dist z ((g : ℍ ≃ᵢ ℍ) ((g : ℍ ≃ᵢ ℍ).symm ((k : ℍ ≃ᵢ ℍ) x))) at hk
    simpa only [(g : ℍ ≃ᵢ ℍ).apply_symm_apply] using hk
  · intro hz k
    rw [he x,he ((k : ℍ ≃ᵢ ℍ) x)]
    exact hz (g*k)

/-- Inside the actual cell, a second cell contains the point precisely at its active equality. -/
theorem inverse_cell_iff_equal (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (x z : ℍ) (g : Γ)
    (hz : z ∈ ThinPartNativeDirichlet.cell Γ x) :
    (g : ℍ ≃ᵢ ℍ).symm z ∈ ThinPartNativeDirichlet.cell Γ x ↔
      dist z x = dist z ((g : ℍ ≃ᵢ ℍ) x) := by
  rw [inverse_cell_iff_minimal]
  constructor
  · intro hm
    have hback := hm 1
    simp only [OneMemClass.coe_one,IsometryEquiv.coe_one,id_eq] at hback
    exact le_antisymm (hz g) hback
  · intro he k
    rw [← he]
    exact hz k

/-- Every translated-cell overlap is exactly the active part of its literal distance bisector. -/
theorem cellOverlap_eq (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (x : ℍ) (g : Γ) :
    cellOverlap Γ x g = ThinPartNativeDirichlet.cell Γ x ∩
      {z | dist z x = dist z ((g : ℍ ≃ᵢ ℍ) x)} := by
  ext z
  constructor
  · rintro ⟨hz,q,hq,hqz⟩
    refine ⟨hz,(inverse_cell_iff_equal Γ x z g hz).mp ?_⟩
    rw [← hqz,(g : ℍ ≃ᵢ ℍ).symm_apply_apply]
    exact hq
  · rintro ⟨hz,he⟩
    exact ⟨hz,(g : ℍ ≃ᵢ ℍ).symm z,(inverse_cell_iff_equal Γ x z g hz).mpr he,
      (g : ℍ ≃ᵢ ℍ).apply_symm_apply z⟩

/-- Inversion pairs the entire actual overlap sets, without asserting that an overlap is an edge. -/
theorem cellOverlap_paired (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (x : ℍ) (g : Γ) :
    (g : ℍ ≃ᵢ ℍ).symm '' cellOverlap Γ x g = cellOverlap Γ x g⁻¹ := by
  ext z
  constructor
  · rintro ⟨q,⟨hq,p,hp,hpq⟩,hqz⟩
    refine ⟨?_,q,hq,?_⟩
    · rw [← hqz,← hpq,(g : ℍ ≃ᵢ ℍ).symm_apply_apply]
      exact hp
    · exact hqz
  · rintro ⟨hz,q,hq,hqz⟩
    change (g : ℍ ≃ᵢ ℍ).symm q = z at hqz
    refine ⟨q,⟨hq,z,hz,?_⟩,hqz⟩
    rw [← hqz,(g : ℍ ≃ᵢ ℍ).apply_symm_apply]

/-- Every nonidentity translated-cell overlap is upstairs null, without compactness. -/
theorem cellOverlap_null (Γ : Subgroup (ℍ ≃ᵢ ℍ))
    (h : ThinPartAmbientCharts.LocalDisjoint Γ) (x : ℍ) (g : Γ) (hg : g≠1) :
    (volume : Measure ℍ) (cellOverlap Γ x g) = 0 := by
  rw [cellOverlap_eq]
  exact measure_mono_null inter_subset_right (native_bisector_null Γ h x g hg)

/-- The genuine bisector of i and 2i supplies null-circle and positive-radius data. -/
theorem anchor_instance :
    (volume : Measure ℍ) {z | dist z UpperHalfPlane.I = dist z ThinPartIsometryAnalytic.highAnchor} = 0 ∧
      0 < circleRadiusSq UpperHalfPlane.I ThinPartIsometryAnalytic.highAnchor := by
  have hh : ThinPartIsometryAnalytic.highAnchor.im ≠ UpperHalfPlane.I.im := by
    norm_num [ThinPartIsometryAnalytic.highAnchor]
  exact ⟨bisector_null_different_heights _ _ hh,circle_radius_positive _ _ hh⟩

/-- Distinct equal-height actual anchors exercise the vertical case. -/
theorem vertical_anchor_instance :
    (volume : Measure ℍ) {z | dist z UpperHalfPlane.I=dist z ThinPartIsometryAnalytic.sideAnchor} = 0 := by
  apply bisector_null_equal_heights
  · norm_num [ThinPartIsometryAnalytic.sideAnchor]
  · norm_num [ThinPartIsometryAnalytic.sideAnchor]

end Bolza.ThinPartBisectorMeasure
