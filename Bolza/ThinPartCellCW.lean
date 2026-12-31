/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThinPartCellDisks
public import Mathlib.Topology.CWComplex.Classical.Finite

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Bolza.ThinPartCellCW
open Topology Set Metric Filter
open scoped UpperHalfPlane
open ThinPartEmbeddedCollar ThinPartAmbientCharts ThinPartNativeDirichlet
open ThinPartCellSides ThinPartJunctionStars ThinPartCellGluing ThinPartCellDisks

/-- The pinned one-dimensional sup-norm coordinates, without any metric rescaling upstairs. -/
def oneCoordinates : (Fin 1 → ℝ) ≃ᵢ ℝ := IsometryEquiv.funUnique (Fin 1) ℝ

theorem oneCoordinates_zero : oneCoordinates 0=0 := rfl

/-- Normalize a positive actual side interval to the constructor's unit ball. -/
def intervalModel (a b : ℝ) (hab : a<b) : ℝ ≃ₜ ℝ :=
  (Homeomorph.mulLeft₀ ((b-a)/2) (by linarith)).trans (Homeomorph.addLeft ((a+b)/2))

theorem intervalModel_value (a b : ℝ) (hab : a<b) (t : ℝ) :
    intervalModel a b hab t=(a+b)/2+((b-a)/2)*t := rfl

theorem intervalModel_ball (a b : ℝ) (hab : a<b) (t : ℝ) :
    t∈ball 0 1 ↔ intervalModel a b hab t∈Ioo a b := by
  rw [Real.ball_eq_Ioo,intervalModel_value]
  simp only [zero_sub,zero_add]
  change -1<t ∧ t<1 ↔ a<(a+b)/2+((b-a)/2)*t ∧ (a+b)/2+((b-a)/2)*t<b
  have hd : 0<(b-a)/2 := by linarith
  constructor
  · intro ht
    constructor <;> nlinarith [mul_lt_mul_of_pos_left ht.1 hd,mul_lt_mul_of_pos_left ht.2 hd]
  · intro ht
    constructor
    · by_contra hn
      have hh := mul_le_mul_of_nonneg_left (le_of_not_gt hn) hd.le
      nlinarith
    · by_contra hn
      have hh := mul_le_mul_of_nonneg_left (le_of_not_gt hn) hd.le
      nlinarith

/-- Every actual quotient edge admits the full literal characteristic-map data in dimension one. -/
theorem edge_characteristic_exists (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ)
    [CompactSpace (Ambient Γ)] (x : ℍ) (E : edges Γ x) :
    ∃ p : PartialEquiv (Fin 1 → ℝ) (Ambient Γ), p.source=ball 0 1 ∧ p.target=E.val ∧
      ContinuousOn p (closedBall 0 1) ∧ ContinuousOn p.symm p.target ∧
      MapsTo p (sphere 0 1) (quotientJunctions Γ x) := by
  classical
  obtain ⟨g,hg⟩ := E.property
  obtain ⟨G,a,b,hG,hab,⟨e,he⟩,ha,hb,hc,_⟩ := edge_interval_homeomorph Γ h x g
  let N := intervalModel a b hab
  let R : ball (0 : Fin 1 → ℝ) 1 ≃ₜ ball (0 : ℝ) 1 :=
    oneCoordinates.toHomeomorph.subtype (by
      intro v
      have hh := oneCoordinates.isometry.preimage_ball (0 : Fin 1 → ℝ) 1
      exact (Set.ext_iff.mp hh v).symm)
  let H : ball (0 : Fin 1 → ℝ) 1 ≃ₜ E.val :=
    R.trans ((N.subtype (intervalModel_ball a b hab)).trans (e.trans (Homeomorph.setCongr hg)))
  let F : (Fin 1 → ℝ) → Ambient Γ := fun v => ambientProjection Γ (G (N (oneCoordinates v)))
  have hH : ∀ v : ball (0 : Fin 1 → ℝ) 1,(H v).val=F v.val := by
    intro v
    exact he ⟨N (oneCoordinates v.val),(intervalModel_ball a b hab _).mp (R v).property⟩
  let I : Ambient Γ → (Fin 1 → ℝ) := fun Q => if hQ : Q∈E.val then (H.symm ⟨Q,hQ⟩).val else 0
  have hI : ∀ Q : E.val,I Q.val=(H.symm Q).val := by
    intro Q
    dsimp [I]
    rw [dif_pos Q.property]
  let P : PartialEquiv (Fin 1 → ℝ) (Ambient Γ) :=
    { toFun := F
      invFun := I
      source := ball 0 1
      target := E.val
      map_source' := fun {v} hv => (hH ⟨v,hv⟩) ▸ (H ⟨v,hv⟩).property
      map_target' := fun {Q} hQ => by rw [hI ⟨Q,hQ⟩]; exact (H.symm ⟨Q,hQ⟩).property
      left_inv' := fun {v} hv => by
        have hQ : F v∈E.val := (hH ⟨v,hv⟩) ▸ (H ⟨v,hv⟩).property
        rw [hI ⟨F v,hQ⟩]
        have hh : (⟨F v,hQ⟩ : E.val)=H ⟨v,hv⟩ := Subtype.ext (hH ⟨v,hv⟩).symm
        rw [hh,H.symm_apply_apply]
      right_inv' := fun {Q} hQ => by
        rw [hI ⟨Q,hQ⟩]
        exact (hH _).symm.trans (congrArg Subtype.val (H.apply_symm_apply ⟨Q,hQ⟩)) }
  refine ⟨P,rfl,rfl,?_,?_,?_⟩
  · exact (hc.comp (N.continuous.comp oneCoordinates.continuous)).continuousOn
  · apply continuousOn_iff_continuous_domRestrict.mpr
    change Continuous (E.val.domRestrict I)
    rw [show E.val.domRestrict I=(fun Q => (H.symm Q).val) from funext hI]
    exact continuous_subtypeVal.comp H.symm.continuous
  · intro v hv
    have hs : oneCoordinates v∈sphere (0 : ℝ) 1 := by
      have hh := oneCoordinates.image_sphere (0 : Fin 1 → ℝ) 1
      rw [oneCoordinates_zero] at hh
      exact hh ▸ mem_image_of_mem oneCoordinates hv
    have ha' : N (-1)=a := by rw [intervalModel_value]; ring
    have hb' : N 1=b := by rw [intervalModel_value]; ring
    have heq : |oneCoordinates v|=1 := by simpa [mem_sphere,Real.dist_eq] using hs
    change F v∈quotientJunctions Γ x
    rcases (abs_eq (by norm_num : 0≤(1 : ℝ))).mp heq with heq | heq
    · simpa only [F,heq,hb'] using hb
    · simpa only [F,heq,ha'] using ha

/-- An actual edge characteristic map chosen from the derived literal interval data. -/
def characteristicOne (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ)
    [CompactSpace (Ambient Γ)] (x : ℍ) (E : edges Γ x) : PartialEquiv (Fin 1 → ℝ) (Ambient Γ) :=
  Classical.choose (edge_characteristic_exists Γ h x E)

theorem characteristicOne_laws (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ)
    [CompactSpace (Ambient Γ)] (x : ℍ) (E : edges Γ x) :
    (characteristicOne Γ h x E).source=ball 0 1 ∧ (characteristicOne Γ h x E).target=E.val ∧
      ContinuousOn (characteristicOne Γ h x E) (closedBall 0 1) ∧
      ContinuousOn (characteristicOne Γ h x E).symm (characteristicOne Γ h x E).target ∧
      MapsTo (characteristicOne Γ h x E) (sphere 0 1) (quotientJunctions Γ x) :=
  Classical.choose_spec (edge_characteristic_exists Γ h x E)

theorem characteristicOne_image_ball (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ)
    [CompactSpace (Ambient Γ)] (x : ℍ) (E : edges Γ x) :
    characteristicOne Γ h x E '' ball 0 1=E.val := by
  rw [← (characteristicOne_laws Γ h x E).1,(characteristicOne Γ h x E).image_source_eq_target]
  exact (characteristicOne_laws Γ h x E).2.1

/-- The actual geometric indices: quotient vertices, genuine quotient edges and one interior. -/
def cellIndex (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (x : ℍ) : ℕ → Type
  | 0 => quotientJunctions Γ x
  | 1 => edges Γ x
  | 2 => Unit
  | _+3 => Empty

/-- All maps use the constructor's literal finite-function source. -/
def cellMap (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ)
    [CompactSpace (Ambient Γ)] (x : ℍ) : (n : ℕ) → cellIndex Γ x n → PartialEquiv (Fin n → ℝ) (Ambient Γ)
  | 0,i => PartialEquiv.single 0 i.val
  | 1,i => characteristicOne Γ h x i
  | 2,_ => characteristicTwo Γ h x
  | _+3,i => nomatch i

theorem cellMap_source (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ)
    [CompactSpace (Ambient Γ)] (x : ℍ) (n : ℕ) (i : cellIndex Γ x n) :
    (cellMap Γ h x n i).source=ball 0 1 := by
  rcases n with _|_|_|n
  · ext v
    have hv : v=0 := Subsingleton.elim _ _
    subst v
    simp [cellMap]
  · exact (characteristicOne_laws Γ h x i).1
  · exact characteristicTwo_source Γ h x
  · exact i.elim

theorem cellMap_continuousOn (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ)
    [CompactSpace (Ambient Γ)] (x : ℍ) (n : ℕ) (i : cellIndex Γ x n) :
    ContinuousOn (cellMap Γ h x n i) (closedBall 0 1) := by
  rcases n with _|_|_|n
  · exact continuousOn_const
  · exact (characteristicOne_laws Γ h x i).2.2.1
  · exact characteristicTwo_continuousOn Γ h x
  · exact i.elim

theorem cellMap_inverse_continuousOn (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ)
    [CompactSpace (Ambient Γ)] (x : ℍ) (n : ℕ) (i : cellIndex Γ x n) :
    ContinuousOn (cellMap Γ h x n i).symm (cellMap Γ h x n i).target := by
  rcases n with _|_|_|n
  · exact continuousOn_const
  · exact (characteristicOne_laws Γ h x i).2.2.2.1
  · exact characteristicTwo_inverse_continuousOn Γ h x
  · exact i.elim

theorem cellMap_zero_image_ball (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ)
    [CompactSpace (Ambient Γ)] (x : ℍ) (i : cellIndex Γ x 0) :
    cellMap Γ h x 0 i '' ball 0 1={i.val} := by
  rw [← cellMap_source Γ h x 0 i,(cellMap Γ h x 0 i).image_source_eq_target]
  rfl

theorem cellMap_zero_image_closed (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ)
    [CompactSpace (Ambient Γ)] (x : ℍ) (i : cellIndex Γ x 0) :
    cellMap Γ h x 0 i '' closedBall 0 1={i.val} := by
  ext Q
  constructor
  · rintro ⟨v,hv,rfl⟩
    exact rfl
  · intro hQ
    exact ⟨0,by simp,mem_singleton_iff.mp hQ |>.symm⟩

theorem cellMap_one_image_ball (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ)
    [CompactSpace (Ambient Γ)] (x : ℍ) (i : cellIndex Γ x 1) :
    cellMap Γ h x 1 i '' ball 0 1=i.val := characteristicOne_image_ball Γ h x i

theorem cellMap_two_image_ball (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ)
    [CompactSpace (Ambient Γ)] (x : ℍ) (i : cellIndex Γ x 2) :
    cellMap Γ h x 2 i '' ball 0 1=ambientProjection Γ '' interior (cell Γ x) :=
  characteristicTwo_image_ball Γ h x

theorem cellMap_pairwiseDisjoint (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ)
    [CompactSpace (Ambient Γ)] (x : ℍ) :
    (univ : Set (Σ n,cellIndex Γ x n)).PairwiseDisjoint
      (fun ni => cellMap Γ h x ni.1 ni.2 '' ball 0 1) := by
  rintro ⟨n,i⟩ _ ⟨m,j⟩ _ hne
  change Disjoint (cellMap Γ h x n i '' ball 0 1) (cellMap Γ h x m j '' ball 0 1)
  rcases n with _|_|_|n <;> rcases m with _|_|_|m
  all_goals try exact Empty.elim i
  all_goals try exact Empty.elim j
  all_goals simp only [Nat.reduceAdd,cellMap_zero_image_ball,cellMap_one_image_ball,cellMap_two_image_ball]
  · apply Set.disjoint_left.mpr
    intro Q hQi hQj
    have hij : i=j := Subtype.ext ((mem_singleton_iff.mp hQi).symm.trans (mem_singleton_iff.mp hQj))
    exact hne (hij ▸ rfl)
  · exact ((quotient_cells_disjoint Γ h x).2 j).2.mono_left (singleton_subset_iff.mpr i.property)
  · exact (quotient_cells_disjoint Γ h x).1.symm.mono_left (singleton_subset_iff.mpr i.property)
  · exact (((quotient_cells_disjoint Γ h x).2 i).2.mono_left (singleton_subset_iff.mpr j.property)).symm
  · exact edges_disjoint Γ h x i j (fun he => hne (he ▸ rfl))
  · exact ((quotient_cells_disjoint Γ h x).2 i).1.symm
  · exact (quotient_cells_disjoint Γ h x).1.mono_right (singleton_subset_iff.mpr j.property)
  · exact ((quotient_cells_disjoint Γ h x).2 j).1
  · have hij : i=j := @Subsingleton.elim Unit inferInstance i j
    exact False.elim (hne (hij ▸ rfl))

theorem cellMap_boundary (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ)
    [CompactSpace (Ambient Γ)] (x : ℍ) (n : ℕ) (i : cellIndex Γ x n) :
    MapsTo (cellMap Γ h x n i) (sphere 0 1)
      (⋃ (m<n) (j : cellIndex Γ x m),cellMap Γ h x m j '' closedBall 0 1) := by
  rcases n with _|_|_|n
  · simp [sphere_eq_empty_of_subsingleton]
  · intro v hv
    have hQ := (characteristicOne_laws Γ h x i).2.2.2.2 hv
    refine mem_iUnion.mpr ⟨0,mem_iUnion.mpr ⟨by decide,mem_iUnion.mpr ⟨⟨_,hQ⟩,?_⟩⟩⟩
    rw [cellMap_zero_image_closed]
    exact rfl
  · intro v hv
    have hQ : characteristicTwo Γ h x v∈quotientJunctions Γ x ∪ ⋃ E : edges Γ x,E.val :=
      characteristicTwo_boundary_image Γ h x ▸ mem_image_of_mem _ hv
    rcases hQ with hQ | hQ
    · refine mem_iUnion.mpr ⟨0,mem_iUnion.mpr ⟨by decide,mem_iUnion.mpr ⟨⟨_,hQ⟩,?_⟩⟩⟩
      rw [cellMap_zero_image_closed]
      exact rfl
    · obtain ⟨E,hE⟩ := mem_iUnion.mp hQ
      refine mem_iUnion.mpr ⟨1,mem_iUnion.mpr ⟨by decide,mem_iUnion.mpr ⟨E,?_⟩⟩⟩
      apply Set.image_mono ball_subset_closedBall
      rw [cellMap_one_image_ball]
      exact hE
  · exact i.elim

theorem cellMap_cover (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ)
    [CompactSpace (Ambient Γ)] (x : ℍ) :
    (⋃ (n : ℕ) (i : cellIndex Γ x n),cellMap Γ h x n i '' closedBall 0 1)=univ := by
  apply Set.eq_univ_iff_forall.mpr
  intro Q
  refine mem_iUnion.mpr ⟨2,mem_iUnion.mpr ⟨(),?_⟩⟩
  exact (characteristicTwo_image_closed Γ h x).symm ▸ mem_univ Q

theorem cellIndex_finite (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ)
    [CompactSpace (Ambient Γ)] (x : ℍ) (n : ℕ) : Finite (cellIndex Γ x n) := by
  rcases n with _|_|_|n
  · exact (quotientJunctions_finite Γ h x).to_subtype
  · exact (edges_finite Γ h x).to_subtype
  · exact inferInstanceAs (Finite Unit)
  · exact inferInstanceAs (Finite Empty)

theorem cellIndex_eventually_empty (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (x : ℍ) :
    ∀ᶠ n in atTop,IsEmpty (cellIndex Γ x n) := by
  filter_upwards [eventually_ge_atTop 3] with n hn
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hn
  have he : 3+k=k+3 := Nat.add_comm _ _
  rw [he]
  exact inferInstanceAs (IsEmpty Empty)

/-- A finite CW structure on the actual installed native quotient, built from its derived characteristic maps. -/
@[instance_reducible]
def nativeCW (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ)
    [CompactSpace (Ambient Γ)] (x : ℍ) : CWComplex (univ : Set (Ambient Γ)) :=
  CWComplex.mkFinite univ (cellIndex Γ x) (cellMap Γ h x)
    (cellIndex_eventually_empty Γ x) (cellIndex_finite Γ h x)
    (cellMap_source Γ h x) (cellMap_continuousOn Γ h x) (cellMap_inverse_continuousOn Γ h x)
    (cellMap_pairwiseDisjoint Γ h x) (cellMap_boundary Γ h x) (cellMap_cover Γ h x)

theorem nativeCW_finite (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ)
    [CompactSpace (Ambient Γ)] (x : ℍ) :
    letI := nativeCW Γ h x
    CWComplex.Finite (univ : Set (Ambient Γ)) :=
  CWComplex.finite_mkFinite univ (cellIndex Γ x) (cellMap Γ h x)
    (cellIndex_eventually_empty Γ x) (cellIndex_finite Γ h x)
    (cellMap_source Γ h x) (cellMap_continuousOn Γ h x) (cellMap_inverse_continuousOn Γ h x)
    (cellMap_pairwiseDisjoint Γ h x) (cellMap_boundary Γ h x) (cellMap_cover Γ h x)

/-- The installed CW indices are the actual native geometric indices in every dimension. -/
theorem nativeCW_cellIndex (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ)
    [CompactSpace (Ambient Γ)] (x : ℍ) (n : ℕ) :
    (nativeCW Γ h x).cell n=cellIndex Γ x n := rfl

/-- The installed CW characteristic maps retain the actual maps constructed above. -/
theorem nativeCW_cellMap (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ)
    [CompactSpace (Ambient Γ)] (x : ℍ) (n : ℕ) (i : cellIndex Γ x n) :
    (nativeCW Γ h x).map n i=cellMap Γ h x n i := rfl

end Bolza.ThinPartCellCW
