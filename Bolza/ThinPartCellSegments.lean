/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThinPartGeodesicConvexity
public import Bolza.ThinPartBisectorMeasure

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Bolza.ThinPartCellSegments
open Topology Set Metric
open scoped UpperHalfPlane ContDiff Manifold
open ThinPartFermi ThinPartFermiPaths ThinPartHyperbolicDistance ThinPartBisectorGeodesics
open ThinPartGeodesicConvexity ThinPartAmbientCharts ThinPartEmbeddedCollar
local notation "R" => 𝓘(ℝ, ℝ)
local notation "C" => 𝓘(ℝ, ℂ)

/-- Literal parameters whose actual line points lie in the native closed cell. -/
def parameters (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (x : ℍ) (G : ℝ → ℍ) : Set ℝ :=
  G ⁻¹' ThinPartNativeDirichlet.cell Γ x

/-- Literal equal-distance locus clipped by the actual closed cell. -/
def slice (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (x y : ℍ) : Set ℍ :=
  ThinPartNativeDirichlet.cell Γ x ∩ {z | dist z x=dist z y}

theorem parameters_compact (Γ : Subgroup (ℍ ≃ᵢ ℍ)) [CompactSpace (Ambient Γ)]
    (x : ℍ) (G : ℝ → ℍ) (hG : Isometry G) : IsCompact (parameters Γ x G) :=
  hG.isClosedEmbedding.isCompact_preimage (ThinPartNativeDirichlet.cell_compact Γ x)

/-- Reuse the actual ordered-topology compact connected classification, including point intervals. -/
theorem compact_convex_interval (S : Set ℝ) (hc : IsCompact S) (hv : Convex ℝ S)
    (hne : S.Nonempty) : ∃ a b : ℝ, a≤b ∧ S=Icc a b := by
  have he := eq_Icc_of_connected_compact ⟨hne,hv.isPreconnected⟩ hc
  refine ⟨sInf S,sSup S,?_,he⟩
  exact nonempty_Icc.mp (he ▸ hne)

theorem parameters_image (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (x : ℍ) (G : ℝ → ℍ) :
    G '' parameters Γ x G = ThinPartNativeDirichlet.cell Γ x ∩ range G := by
  ext z
  constructor
  · rintro ⟨s,hs,rfl⟩
    exact ⟨hs,mem_range_self s⟩
  · rintro ⟨hz,s,rfl⟩
    exact ⟨s,hz,rfl⟩

/-- The bisector retains a constructed model with its derived cell parameter convexity. -/
theorem bisector_convex_model (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (x y : ℍ) (hxy : y≠x) :
    ∃ G : ℝ → ℍ, Isometry G ∧ ContMDiff R C ω G ∧
      range G={z | dist z x=dist z y} ∧ Convex ℝ (parameters Γ x G) ∧
      ∀ s t : ℝ, conformalPathLength (fun u => G ((1-u)*s+u*t))=edist (G s) (G t) := by
  rcases bisector_line_model x y hxy with ⟨a,ha⟩ | ⟨a,theta,ha⟩
  · exact ⟨verticalLine a,(verticalLine_laws a).1,(verticalLine_laws a).2.1,ha,
      vertical_cell_parameters_convex Γ x a,(verticalLine_laws a).2.2⟩
  · exact ⟨radialLine a theta,(radialLine_laws a theta).1,(radialLine_laws a theta).2.1,ha,
      radial_cell_parameters_convex Γ x a theta,(radialLine_laws a theta).2.2⟩

/-- Every nonempty compact-cell bisector intersection is an actual closed minimizing segment. -/
theorem nonempty_slice_segment (Γ : Subgroup (ℍ ≃ᵢ ℍ)) [CompactSpace (Ambient Γ)]
    (x y : ℍ) (hxy : y≠x) (hne : (slice Γ x y).Nonempty) :
    ∃ (G : ℝ → ℍ) (a b : ℝ), Isometry G ∧ ContMDiff R C ω G ∧
      range G={z | dist z x=dist z y} ∧ a≤b ∧ parameters Γ x G=Icc a b ∧
      slice Γ x y=G '' Icc a b ∧
      ∀ s t : ℝ, conformalPathLength (fun u => G ((1-u)*s+u*t))=edist (G s) (G t) := by
  obtain ⟨G,hG,hGa,hr,hc,hlen⟩ := bisector_convex_model Γ x y hxy
  have him : G '' parameters Γ x G=slice Γ x y := by
    rw [parameters_image,hr]
    rfl
  have hn : (parameters Γ x G).Nonempty := by
    obtain ⟨z,hz⟩ := hne
    obtain ⟨t,ht,_⟩ := (show z∈G '' parameters Γ x G from him.symm ▸ hz)
    exact ⟨t,ht⟩
  obtain ⟨a,b,hab,he⟩ := compact_convex_interval _ (parameters_compact Γ x G hG) hc hn
  refine ⟨G,a,b,hG,hGa,hr,hab,he,?_,hlen⟩
  rw [← he]
  exact him.symm

/-- Empty, singleton and positive-length minimizing intersections are all retained. -/
theorem slice_classification (Γ : Subgroup (ℍ ≃ᵢ ℍ)) [CompactSpace (Ambient Γ)]
    (x y : ℍ) (hxy : y≠x) :
    slice Γ x y=∅ ∨ (∃ z : ℍ, slice Γ x y={z}) ∨
      ∃ (G : ℝ → ℍ) (a b : ℝ), Isometry G ∧ ContMDiff R C ω G ∧
        range G={z | dist z x=dist z y} ∧ a<b ∧ parameters Γ x G=Icc a b ∧
        slice Γ x y=G '' Icc a b ∧
        ∀ s t : ℝ, conformalPathLength (fun u => G ((1-u)*s+u*t))=edist (G s) (G t) := by
  by_cases hn : (slice Γ x y).Nonempty
  · obtain ⟨G,a,b,hG,hGa,hr,hab,he,him,hlen⟩ := nonempty_slice_segment Γ x y hxy hn
    by_cases heq : a=b
    · refine Or.inr (Or.inl ⟨G a,?_⟩)
      simpa only [← heq,Icc_self,image_singleton] using him
    · exact Or.inr (Or.inr ⟨G,a,b,hG,hGa,hr,lt_of_le_of_ne hab heq,he,him,hlen⟩)
  · exact Or.inl (Set.not_nonempty_iff_eq_empty.mp hn)

/-- A nonidentity native motion has a genuinely distinct orbit anchor. -/
theorem orbit_anchor_ne (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ)
    (x : ℍ) (g : Γ) (hg : g≠1) : (g : ℍ ≃ᵢ ℍ) x≠x := by
  obtain ⟨r,hr,hsep⟩ := ThinPartNativeMinimum.orbit_separation Γ h x
  intro he
  have hs := hsep 1 g (Ne.symm hg)
  simp only [OneMemClass.coe_one,IsometryEquiv.coe_one,id_eq,he,dist_self] at hs
  linarith

/-- Literal translated-cell overlaps inherit the full empty/point/segment classification. -/
theorem overlap_classification (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ)
    [CompactSpace (Ambient Γ)] (x : ℍ) (g : Γ) (hg : g≠1) :
    ThinPartBisectorMeasure.cellOverlap Γ x g=∅ ∨
      (∃ z : ℍ, ThinPartBisectorMeasure.cellOverlap Γ x g={z}) ∨
      ∃ (G : ℝ → ℍ) (a b : ℝ), Isometry G ∧ ContMDiff R C ω G ∧
        range G={z | dist z x=dist z ((g : ℍ ≃ᵢ ℍ) x)} ∧ a<b ∧
        parameters Γ x G=Icc a b ∧ ThinPartBisectorMeasure.cellOverlap Γ x g=G '' Icc a b ∧
        ∀ s t : ℝ, conformalPathLength (fun u => G ((1-u)*s+u*t))=edist (G s) (G t) := by
  rw [ThinPartBisectorMeasure.cellOverlap_eq]
  exact slice_classification Γ x ((g : ℍ ≃ᵢ ℍ) x) (orbit_anchor_ne Γ h x g hg)

/-- A true interval model supplies its actual endpoints and exact positive native length. -/
theorem segment_endpoints (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (x y : ℍ) (G : ℝ → ℍ)
    (hG : Isometry G) (a b : ℝ) (hab : a<b) (he : slice Γ x y=G '' Icc a b) :
    G a∈slice Γ x y ∧ G b∈slice Γ x y ∧ G a≠G b ∧ dist (G a) (G b)=b-a := by
  refine ⟨?_,?_,?_,?_⟩
  · rw [he]
    exact mem_image_of_mem G ⟨le_rfl,hab.le⟩
  · rw [he]
    exact mem_image_of_mem G ⟨hab.le,le_rfl⟩
  · exact fun h => (ne_of_lt hab) (hG.injective h)
  · rw [hG.dist_eq,Real.dist_eq,abs_of_neg (sub_neg.mpr hab)]
    ring

/-- A lower endpoint of an actual bisector interval has another active native motion. -/
theorem lower_endpoint_other_active (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ)
    [CompactSpace (Ambient Γ)] (x : ℍ) (g : Γ) (G : ℝ → ℍ) (hG : Isometry G)
    (hline : ∀ t : ℝ, dist (G t) x=dist (G t) ((g : ℍ ≃ᵢ ℍ) x))
    (a b : ℝ) (hab : a≤b) (he : parameters Γ x G=Icc a b) :
    ∃ k : Γ, k≠1 ∧ k≠g ∧ dist (G a) x=dist (G a) ((k : ℍ ≃ᵢ ℍ) x) := by
  classical
  obtain ⟨boundRadius,_,hS,hd⟩ := ThinPartNativeHalfspaces.whole_finite_constraints Γ h x
  let S : Finset Γ := hS.toFinset
  have hdesc : ThinPartNativeDirichlet.cell Γ x=
      {z | ∀ k∈S, dist z x≤dist z ((k : ℍ ≃ᵢ ℍ) x)} := by
    simpa only [S,Set.Finite.mem_toFinset] using hd
  have ha : G a∈ThinPartNativeDirichlet.cell Γ x := by
    change a∈parameters Γ x G
    rw [he]
    exact ⟨le_rfl,hab⟩
  by_contra hn
  have hs : ∀ k∈S.erase g, k≠1 → dist (G a) x<dist (G a) ((k : ℍ ≃ᵢ ℍ) x) := by
    intro k hk hk1
    have hkg : k≠g := (Finset.mem_erase.mp hk).1
    have hneq : dist (G a) x≠dist (G a) ((k : ℍ ≃ᵢ ℍ) x) :=
      fun heq => hn ⟨k,hk1,hkg,heq⟩
    exact lt_of_le_of_ne (ha k) hneq
  obtain ⟨e,hepos,hball⟩ := ThinPartBisectorMeasure.finite_strict_ball Γ x (G a) (S.erase g) hs
  let t := a-e/2
  have hnear : G t∈ball (G a) e := by
    change dist (G t) (G a)<e
    rw [hG.dist_eq,Real.dist_eq]
    have hsub : t-a= -(e/2) := by dsimp [t]; ring
    rw [hsub,abs_neg,abs_of_pos (half_pos hepos)]
    linarith
  have htcell : G t∈ThinPartNativeDirichlet.cell Γ x := by
    rw [hdesc]
    intro k hk
    by_cases hk1 : k=1
    · subst k
      simp
    · by_cases hkg : k=g
      · subst k
        exact (hline t).le
      · exact (hball (G t) hnear k (Finset.mem_erase.mpr ⟨hkg,hk⟩) hk1).le
  have ht : t∈parameters Γ x G := htcell
  rw [he] at ht
  dsimp [t] at ht
  linarith [ht.1]

/-- The upper endpoint follows by reversing the actual line isometry, without a regularity premise. -/
theorem upper_endpoint_other_active (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ)
    [CompactSpace (Ambient Γ)] (x : ℍ) (g : Γ) (G : ℝ → ℍ) (hG : Isometry G)
    (hline : ∀ t : ℝ, dist (G t) x=dist (G t) ((g : ℍ ≃ᵢ ℍ) x))
    (a b : ℝ) (hab : a≤b) (he : parameters Γ x G=Icc a b) :
    ∃ k : Γ, k≠1 ∧ k≠g ∧ dist (G b) x=dist (G b) ((k : ℍ ≃ᵢ ℍ) x) := by
  let H : ℝ → ℍ := fun t => G (-t)
  have hH : Isometry H := by
    apply Isometry.of_dist_eq
    intro s t
    change dist (G (-s)) (G (-t))=dist s t
    rw [hG.dist_eq,Real.dist_eq,Real.dist_eq]
    have ht : -s- -t= -(s-t) := by ring
    rw [ht,abs_neg]
  have hh : parameters Γ x H=Icc (-b) (-a) := by
    ext t
    change (-t∈parameters Γ x G) ↔ (-b≤t ∧ t≤ -a)
    rw [he]
    change (a≤ -t ∧ -t≤b) ↔ (-b≤t ∧ t≤ -a)
    constructor <;> intro ht <;> constructor <;> linarith [ht.1,ht.2]
  have hhline : ∀ t : ℝ, dist (H t) x=dist (H t) ((g : ℍ ≃ᵢ ℍ) x) := fun t => hline (-t)
  have hhactive := lower_endpoint_other_active Γ h x g H hH hhline (-b) (-a)
    (neg_le_neg hab) hh
  simpa only [H,neg_neg] using hhactive

/-- Both endpoints of a native bisector segment have another active nonidentity element. -/
theorem segment_endpoints_other_active (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ)
    [CompactSpace (Ambient Γ)] (x : ℍ) (g : Γ) (G : ℝ → ℍ) (hG : Isometry G)
    (hrange : range G={z | dist z x=dist z ((g : ℍ ≃ᵢ ℍ) x)})
    (a b : ℝ) (hab : a≤b) (he : parameters Γ x G=Icc a b) :
    (∃ k : Γ, k≠1 ∧ k≠g ∧ dist (G a) x=dist (G a) ((k : ℍ ≃ᵢ ℍ) x)) ∧
      ∃ k : Γ, k≠1 ∧ k≠g ∧ dist (G b) x=dist (G b) ((k : ℍ ≃ᵢ ℍ) x) := by
  have hline (t : ℝ) : dist (G t) x=dist (G t) ((g : ℍ ≃ᵢ ℍ) x) := by
    have ht : G t∈range G := mem_range_self t
    rwa [hrange] at ht
  exact ⟨lower_endpoint_other_active Γ h x g G hG hline a b hab he,
    upper_endpoint_other_active Γ h x g G hG hline a b hab he⟩

/-- A genuine unit-length compact segment lies on the actual bisector of i and 1+i. -/
theorem genuine_compact_bisector_segment :
    IsCompact (verticalLine (1/2) '' Icc (0:ℝ) 1) ∧
      (verticalLine (1/2) '' Icc (0:ℝ) 1) ⊆
        {z | dist z UpperHalfPlane.I=dist z ThinPartIsometryAnalytic.sideAnchor} ∧
      dist (verticalLine (1/2) 0) (verticalLine (1/2) 1)=1 := by
  refine ⟨isCompact_Icc.image (verticalLine_laws (1/2)).1.continuous,?_,genuine_vertical_bisector.2⟩
  intro z hz
  rw [← genuine_vertical_bisector.1]
  exact image_subset_range _ _ hz

end Bolza.ThinPartCellSegments
