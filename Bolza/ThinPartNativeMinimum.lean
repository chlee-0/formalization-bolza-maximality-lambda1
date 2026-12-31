/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThinPartSurfaceLift

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Bolza.ThinPartNativeMinimum
open Topology Set Metric
open scoped UpperHalfPlane MatrixGroups
open ThinPartEmbeddedCollar ThinPartAmbientCharts ThinPartUniformizingAction
open ThinPartCompactDisplacement ThinPartHyperbolicNormalForm

/-- A locally disjoint native orbit has uniformly separated points. -/
theorem orbit_separation (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ) (x : ℍ) :
    ∃ r>0, ∀ g k : Γ, g≠k → r ≤ dist ((g : ℍ ≃ᵢ ℍ) x) ((k : ℍ ≃ᵢ ℍ) x) := by
  obtain ⟨r,hr,hb⟩ := local_bound Γ h x
  refine ⟨r,hr,?_⟩
  intro g k hgk
  have hn : g⁻¹*k≠1 := by simpa only [ne_eq,inv_mul_eq_one] using hgk
  have hh := hb x (mem_ball_self hr) (g⁻¹*k) hn
  have he := (g : ℍ ≃ᵢ ℍ).dist_eq x (((g⁻¹*k : Γ) : ℍ ≃ᵢ ℍ) x)
  change dist ((g : ℍ ≃ᵢ ℍ) x)
    ((g : ℍ ≃ᵢ ℍ) ((g : ℍ ≃ᵢ ℍ).symm ((k : ℍ ≃ᵢ ℍ) x))) = _ at he
  rw [(g : ℍ ≃ᵢ ℍ).apply_symm_apply] at he
  exact he.symm ▸ hh

/-- A finite compact ball cover and separation make the actual bounded native orbit finite. -/
theorem orbit_finite (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ) (x : ℍ) (R : ℝ) :
    {g : Γ | dist x ((g : ℍ ≃ᵢ ℍ) x) ≤ R}.Finite := by
  obtain ⟨r,hr,hsep⟩ := orbit_separation Γ h x
  have hc := isCompact_closedBall x R
  obtain ⟨s,hs⟩ := hc.elim_finite_subcover (fun y : ℍ => ball y (r/3))
    (fun _ => isOpen_ball) (fun y _ => mem_iUnion.mpr ⟨y,mem_ball_self (by positivity)⟩)
  have hf (y : ℍ) : {g : Γ | (g : ℍ ≃ᵢ ℍ) x ∈ ball y (r/3)}.Finite := by
    apply Set.Subsingleton.finite
    intro g hg k hk
    by_contra hne
    have hb := hsep g k hne
    have ht := dist_triangle ((g : ℍ ≃ᵢ ℍ) x) y ((k : ℍ ≃ᵢ ℍ) x)
    have hg' := mem_ball.mp hg
    have hk' := mem_ball.mp hk
    rw [dist_comm y] at ht
    linarith
  apply (s.finite_toSet.biUnion (fun y _ => hf y)).subset
  intro g hg
  change dist x ((g : ℍ ≃ᵢ ℍ) x) ≤ R at hg
  have hg' : (g : ℍ ≃ᵢ ℍ) x ∈ closedBall x R := by
    simpa only [mem_closedBall,dist_comm] using hg
  obtain ⟨y,hy,hgy⟩ := mem_iUnion₂.mp (hs hg')
  exact mem_iUnion₂.mpr ⟨y,hy,hgy⟩

/-- Actual bounded motions on a compact set are finite without a matrix group or lift. -/
theorem finite_motions (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ)
    (K : Set ℍ) (hK : IsCompact K) (L : ℝ) :
    {g : Γ | ∃ u∈K, dist u ((g : ℍ ≃ᵢ ℍ) u) ≤ L}.Finite := by
  obtain ⟨R,hR,hKR⟩ := hK.isBounded.subset_closedBall_lt 0 UpperHalfPlane.I
  apply (orbit_finite Γ h UpperHalfPlane.I (2*R+L)).subset
  rintro g ⟨u,hu,hgu⟩
  have ht := dist_triangle ((g : ℍ ≃ᵢ ℍ) UpperHalfPlane.I) ((g : ℍ ≃ᵢ ℍ) u) UpperHalfPlane.I
  have ht' := dist_triangle ((g : ℍ ≃ᵢ ℍ) u) u UpperHalfPlane.I
  rw [(g : ℍ ≃ᵢ ℍ).dist_eq] at ht
  have huR : dist u UpperHalfPlane.I ≤ R := hKR hu
  rw [dist_comm UpperHalfPlane.I u] at ht
  rw [dist_comm ((g : ℍ ≃ᵢ ℍ) u) u] at ht'
  change dist UpperHalfPlane.I ((g : ℍ ≃ᵢ ℍ) UpperHalfPlane.I) ≤ _
  rw [dist_comm]
  linarith

/-- Compactness of the actual quotient forces a nonidentity native motion. -/
theorem nontrivial (Γ : Subgroup (ℍ ≃ᵢ ℍ)) [CompactSpace (Ambient Γ)] :
    ∃ g : Γ, g≠1 := by
  obtain ⟨K,hK,hc⟩ := compact_orbits_exist Γ
  obtain ⟨R,hR,hKR⟩ := hK.isBounded.subset_closedBall_lt 0 UpperHalfPlane.I
  by_contra hn
  have hall : ∀ g : Γ, g=1 := by simpa only [not_exists,not_not] using hn
  let z := nativeSL2 (periodMatrix (R+1)) UpperHalfPlane.I
  obtain ⟨k,u,hu,hku⟩ := hc z
  have huz : u=z := by simpa only [hall k,OneMemClass.coe_one,IsometryEquiv.coe_one,id_eq] using hku
  have hb : dist z UpperHalfPlane.I ≤ R := hKR (huz ▸ hu)
  have hd : dist z UpperHalfPlane.I=R+1 := by
    rw [dist_comm]
    exact periodMatrix_displacement (R+1) (by linarith)
  linarith

/-- Native conjugation moves an arbitrary actual motion to the compact orbit cover. -/
theorem motion_on_cover (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (K : Set ℍ)
    (hc : ∀ z : ℍ, ∃ k : Γ, ∃ u∈K, (k : ℍ ≃ᵢ ℍ) u=z)
    (g : Γ) (hg : g≠1) (z : ℍ) :
    ∃ v : Γ, v≠1 ∧ ∃ u∈K,
      dist u ((v : ℍ ≃ᵢ ℍ) u) = dist z ((g : ℍ ≃ᵢ ℍ) z) := by
  obtain ⟨k,u,hu,hku⟩ := hc z
  let v : Γ := k⁻¹*g*k
  have hv : v≠1 := by
    intro hv
    apply hg
    calc
      g = k*v*k⁻¹ := by dsimp [v]; group
      _ = 1 := by rw [hv]; simp
  refine ⟨v,hv,u,hu,?_⟩
  have he : (k : ℍ ≃ᵢ ℍ) ((v : ℍ ≃ᵢ ℍ) u) =
      (g : ℍ ≃ᵢ ℍ) ((k : ℍ ≃ᵢ ℍ) u) := by
    change (k : ℍ ≃ᵢ ℍ) ((k : ℍ ≃ᵢ ℍ).symm ((g : ℍ ≃ᵢ ℍ) ((k : ℍ ≃ᵢ ℍ) u))) = _
    exact (k : ℍ ≃ᵢ ℍ).apply_symm_apply _
  calc
    dist u ((v : ℍ ≃ᵢ ℍ) u) = dist ((k : ℍ ≃ᵢ ℍ) u) ((k : ℍ ≃ᵢ ℍ) ((v : ℍ ≃ᵢ ℍ) u)) :=
      ((k : ℍ ≃ᵢ ℍ).dist_eq _ _).symm
    _ = dist z ((g : ℍ ≃ᵢ ℍ) z) := by rw [he,hku]

/-- A compact locally disjoint native quotient has an attained positive minimum over all motions. -/
theorem attained_minimum (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ)
    [CompactSpace (Ambient Γ)] :
    ∃ d>0, ∃ g : Γ, g≠1 ∧ ∃ z : ℍ, dist z ((g : ℍ ≃ᵢ ℍ) z)=d ∧
      ∀ k : Γ, k≠1 → ∀ u : ℍ, d ≤ dist u ((k : ℍ ≃ᵢ ℍ) u) := by
  classical
  obtain ⟨K,hK,hc⟩ := compact_orbits_exist Γ
  obtain ⟨g₀,hg₀⟩ := nontrivial Γ
  obtain ⟨k,u₀,hu₀,_⟩ := hc UpperHalfPlane.I
  let L := dist u₀ ((g₀ : ℍ ≃ᵢ ℍ) u₀)
  let S := {g : Γ | g≠1 ∧ ∃ u∈K, dist u ((g : ℍ ≃ᵢ ℍ) u) ≤ L}
  have hS : S.Finite := (finite_motions Γ h K hK L).subset (fun _ hg => hg.2)
  let T := ⋃ g∈hS.toFinset, (fun u : ℍ => dist u ((g : ℍ ≃ᵢ ℍ) u)) '' K
  have hT : IsCompact T := hS.toFinset.isCompact_biUnion (fun g _ =>
    hK.image (continuous_id.dist (g : ℍ ≃ᵢ ℍ).continuous))
  have hgS : g₀∈hS.toFinset := hS.mem_toFinset.mpr ⟨hg₀,u₀,hu₀,le_rfl⟩
  have hLT : L∈T := mem_iUnion₂.mpr ⟨g₀,hgS,u₀,hu₀,rfl⟩
  obtain ⟨d,hdT,hdmin⟩ := hT.exists_isLeast ⟨L,hLT⟩
  obtain ⟨g,hg,u,hu,hud⟩ := mem_iUnion₂.mp hdT
  have hgne := (hS.mem_toFinset.mp hg).1
  have hfix : (g : ℍ ≃ᵢ ℍ) u≠u := by
    intro he
    exact hgne (localDisjoint_free Γ h g u he)
  have hdpos : 0<d := by rw [← hud]; exact dist_pos.mpr (Ne.symm hfix)
  refine ⟨d,hdpos,g,hgne,u,hud,?_⟩
  intro v hv z
  by_cases hz : dist z ((v : ℍ ≃ᵢ ℍ) z) ≤ L
  · obtain ⟨a,ha,b,hb,he⟩ := motion_on_cover Γ K hc v hv z
    have haS : a∈hS.toFinset := hS.mem_toFinset.mpr ⟨ha,b,hb,he.trans_le hz⟩
    exact hdmin (mem_iUnion₂.mpr ⟨a,haS,b,hb,he⟩)
  · exact (hdmin hLT).trans (le_of_not_ge hz)

/-- Actual native minimum inequalities transport under every native conjugation. -/
theorem conjugated_minimum (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (e : ℍ ≃ᵢ ℍ) (d : ℝ)
    (hm : ∀ g : Γ, g≠1 → ∀ z : ℍ, d ≤ dist z ((g : ℍ ≃ᵢ ℍ) z)) :
    ∀ g : ThinPartConjugatedAction.conjugated Γ e, g≠1 → ∀ z : ℍ,
      d ≤ dist z ((g : ℍ ≃ᵢ ℍ) z) := by
  intro g hg z
  obtain ⟨k,hk⟩ := ThinPartConjugatedAction.element_lift Γ e g
  have hn : k≠1 := by
    intro hk1
    apply hg
    apply Subtype.ext
    apply IsometryEquiv.ext
    intro w
    apply e.injective
    simpa only [hk1,OneMemClass.coe_one,IsometryEquiv.coe_one,id_eq] using hk w
  have hh := hm k hn (e z)
  rw [← hk z, e.dist_eq] at hh
  exact hh

/-- Elementwise matrix representatives suffice for the attained native period normalization. -/
theorem attained_period (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ)
    [CompactSpace (Ambient Γ)]
    (rep : ∀ g : Γ, ∃ a : SL(2,ℝ), nativeSL2 a=(g : ℍ ≃ᵢ ℍ)) :
    ∃ ell>0, ∃ g : Γ, g≠1 ∧ ∃ a p : SL(2,ℝ), nativeSL2 a=(g : ℍ ≃ᵢ ℍ) ∧
      (nativeSL2 p)⁻¹*(g : ℍ ≃ᵢ ℍ)*nativeSL2 p=nativeSL2 (periodMatrix ell) ∧
      dist (nativeSL2 p UpperHalfPlane.I) ((g : ℍ ≃ᵢ ℍ) (nativeSL2 p UpperHalfPlane.I))=ell ∧
      ∀ k : Γ, k≠1 → ∀ z : ℍ, ell ≤ dist z ((k : ℍ ≃ᵢ ℍ) z) := by
  obtain ⟨d,hd,g,hg,z,hzd,hm⟩ := attained_minimum Γ h
  obtain ⟨a,ha⟩ := rep g
  have hn : nativeSL2 a≠1 := by rw [ha]; exact fun he => hg (Subtype.ext he)
  have hmem : nativeSL2 a∈Γ := by rw [ha]; exact g.property
  have ht := ThinPartCoherentLift.compact_trace Γ h a hmem hn
  obtain ⟨ell,hell,p,hp,haxis⟩ := axis_displacement a ht
  have he : ell=d := le_antisymm
    (by rw [← hzd]; simpa only [ha] using normalized_lower_bound a p ell hell hp z)
    (by simpa only [← ha,haxis] using hm g hg (nativeSL2 p UpperHalfPlane.I))
  exact ⟨ell,hell,g,hg,a,p,ha,by simpa only [ha] using hp,
    by simpa only [ha] using haxis,fun k hk z => he.symm ▸ hm k hk z⟩

/-- Genuine nonidentity cyclic actions exercise native orbit finiteness without compact quotient data. -/
theorem genuine_cyclic_finite (L : ℝ) :
    {g : periodGroup 1 | dist UpperHalfPlane.I ((g : ℍ ≃ᵢ ℍ) UpperHalfPlane.I) ≤ L}.Finite ∧
      ∃ g : periodGroup 1, g≠1 := by
  refine ⟨orbit_finite (periodGroup 1) (cyclic_localDisjoint 1) _ _,?_⟩
  refine ⟨⟨nativeSL2 (periodMatrix 1),?_⟩,?_⟩
  · rw [periodMatrix_native]
    exact (periodGroup_iff 1 _).mpr ⟨1,by simp⟩
  · intro he
    exact ThinPartCoherentLift.genuine_period.1 (congrArg Subtype.val he)

end Bolza.ThinPartNativeMinimum
