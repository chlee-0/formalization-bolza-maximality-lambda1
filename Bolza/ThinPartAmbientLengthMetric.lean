/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThinPartSubdivisionLoops
public import Mathlib.Topology.EMetricSpace.BoundedVariation
public import Mathlib.Topology.UniformSpace.HeineCantor

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Bolza.ThinPartAmbientLengthMetric
open Topology Set MeasureTheory Filter Bundle Metric
open scoped UpperHalfPlane MatrixGroups ContDiff Manifold ENNReal
open ThinPartFermi ThinPartEmbeddedCollar ThinPartAmbientCharts ThinPartFermiPaths ThinPartMinimizingAxis
local notation "P" => 𝓘(ℝ,Plane)
variable (Γ : Subgroup (ℍ ≃ᵢ ℍ))

/-- The full installed intrinsic distance equals the actual native orbit infimum. -/
theorem projection_riemannianEDist (h : LocalDisjoint Γ) (ha : AnalyticAction Γ) (z u : ℍ) :
    letI := chartedSpace Γ h
    letI := analytic_manifold Γ h ha
    letI : RiemannianBundle (fun q : Ambient Γ => TangentSpace P q) := ThinPartAmbientMetric.bundle Γ h ha
    Manifold.riemannianEDist P (ambientProjection Γ z) (ambientProjection Γ u) =
      ⨅ g : Γ, edist z ((g : ℍ ≃ᵢ ℍ) u) := by
  letI := chartedSpace Γ h
  letI := analytic_manifold Γ h ha
  letI : RiemannianBundle (fun q : Ambient Γ => TangentSpace P q) := ThinPartAmbientMetric.bundle Γ h ha
  apply le_antisymm
  · apply le_iInf
    intro g
    obtain ⟨G,hG,h0,h1,hL⟩ := ThinPartHyperbolicDistance.exists_minimizing_path z ((g : ℍ ≃ᵢ ℍ) u)
    have hp := ((projection_analytic Γ h ha).of_le (by simp)).comp (hG.of_le (by simp) : ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) 1 G)
    have hb := Manifold.riemannianEDist_le_pathELength (I := P) (γ := ambientProjection Γ ∘ G)
      (x := ambientProjection Γ z) (y := ambientProjection Γ u) hp.contMDiffOn
      (by simp [h0]) (by simp [h1,projection_invariant]) zero_le_one
    exact hb.trans_eq ((ambient_projection_length Γ h ha G (hG.of_le (by simp))).trans hL)
  · apply le_of_forall_gt
    intro r hr
    obtain ⟨gamma,h0,h1,hg,hL,_,_⟩ := Manifold.exists_lt_locally_constant_of_riemannianEDist_lt hr zero_lt_one
    obtain ⟨G,hG,hG0,hp,hlen⟩ := ambient_exists_length_lift Γ h ha gamma hg z h0.symm
    have he : ambientProjection Γ u = ambientProjection Γ (G 1) := by rw [← h1,← hp]; rfl
    obtain ⟨g,hgu⟩ := (ambientProjection_eq_iff Γ u (G 1)).mp he
    calc
      (⨅ k : Γ, edist z ((k : ℍ ≃ᵢ ℍ) u)) ≤ edist z ((g : ℍ ≃ᵢ ℍ) u) := iInf_le _ g
      _ = edist (G 0) (G 1) := by rw [hG0,hgu]
      _ ≤ conformalPathLength G := ThinPartHyperbolicDistance.edist_le_conformalPathLength G hG
      _ = Manifold.pathELength P gamma 0 1 := hlen.symm
      _ < r := hL

/-- The actual Riemannian emetric, with topology definitionally the original quotient topology. -/
def emetric (h : LocalDisjoint Γ) (ha : AnalyticAction Γ) : EMetricSpace (Ambient Γ) := by
  letI := chartedSpace Γ h
  letI := analytic_manifold Γ h ha
  letI : RiemannianBundle (fun q : Ambient Γ => TangentSpace P q) := ThinPartAmbientMetric.bundle Γ h ha
  letI := ThinPartAmbientLocalTests.ambient_t2 Γ h
  letI := ThinPartAmbientLocalTests.ambient_locallyCompact Γ h
  exact EMetricSpace.ofRiemannianMetric P (Ambient Γ)

theorem emetric_topology (h : LocalDisjoint Γ) (ha : AnalyticAction Γ) :
    let T : TopologicalSpace (Ambient Γ) := inferInstance
    letI := emetric Γ h ha
    (inferInstance : TopologicalSpace (Ambient Γ)) = T := rfl

theorem projection_edist (h : LocalDisjoint Γ) (ha : AnalyticAction Γ) (z u : ℍ) :
    letI := emetric Γ h ha
    edist (ambientProjection Γ z) (ambientProjection Γ u) = ⨅ g : Γ, edist z ((g : ℍ ≃ᵢ ℍ) u) :=
  projection_riemannianEDist Γ h ha z u

/-- Native projection is globally one-Lipschitz in the installed intrinsic metric. -/
theorem projection_lipschitz (h : LocalDisjoint Γ) (ha : AnalyticAction Γ) :
    letI := emetric Γ h ha
    LipschitzWith 1 (ambientProjection Γ) := by
  letI := emetric Γ h ha
  intro z u
  rw [projection_edist Γ h ha,ENNReal.coe_one,one_mul]
  exact (iInf_le (fun g : Γ => edist z ((g : ℍ ≃ᵢ ℍ) u)) 1).trans_eq (by simp)

/-- A genuine displacement gap makes the identity orbit alternative minimize all short motions. -/
theorem short_orbit_inf (u z : ℍ) (d : ℝ)
    (hd : ∀ g : Γ, g ≠ 1 → d ≤ dist u ((g : ℍ ≃ᵢ ℍ) u)) (hzu : dist z u ≤ d/2) :
    (⨅ g : Γ, edist z ((g : ℍ ≃ᵢ ℍ) u)) = edist z u := by
  apply le_antisymm
  · exact (iInf_le (fun g : Γ => edist z ((g : ℍ ≃ᵢ ℍ) u)) 1).trans_eq (by simp)
  · apply le_iInf
    intro g
    by_cases hg : g = 1
    · subst g; simp
    · rw [edist_dist,edist_dist]
      apply ENNReal.ofReal_le_ofReal
      have ht := dist_triangle u z ((g : ℍ ≃ᵢ ℍ) u)
      rw [dist_comm u z] at ht
      linarith [hd g hg]

/-- On every native compact set, all sufficiently short pairs retain their exact native distance. -/
theorem compact_short_pairs (h : LocalDisjoint Γ) (ha : AnalyticAction Γ)
    (K : Set ℍ) (hK : IsCompact K) :
    letI := emetric Γ h ha
    ∃ d > 0, ∀ u ∈ K, ∀ z : ℍ, dist z u ≤ d/2 →
      edist (ambientProjection Γ z) (ambientProjection Γ u) = edist z u := by
  letI := emetric Γ h ha
  obtain ⟨d,hd,hgap⟩ := ThinPartCompactDisplacement.compact_bound Γ h K hK
  refine ⟨d,hd,?_⟩
  intro u hu z hzu
  rw [projection_edist Γ h ha]
  exact short_orbit_inf Γ u z d (hgap u hu) hzu

/-- Native projection preserves every pairwise distance on an actual neighborhood of each point. -/
theorem projection_local_distance (h : LocalDisjoint Γ) (ha : AnalyticAction Γ) (x : ℍ) :
    letI := emetric Γ h ha
    ∃ r > 0, ∀ z ∈ ball x r, ∀ u ∈ ball x r,
      edist (ambientProjection Γ z) (ambientProjection Γ u) = edist z u := by
  letI := emetric Γ h ha
  obtain ⟨d,hd,hgap⟩ := ThinPartCompactDisplacement.local_bound Γ h x
  refine ⟨d/4,by linarith,?_⟩
  intro z hz u hu
  change dist z x < d/4 at hz
  change dist u x < d/4 at hu
  rw [projection_edist Γ h ha]
  apply short_orbit_inf Γ u z d
  · exact hgap u (show u ∈ ball x d from by change dist u x < d; linarith [hu])
  · have ht := dist_triangle z x u
    have hux : dist x u < d/4 := by simpa [dist_comm] using hu
    linarith [hz]

/-- Continuous native lifts have one uniform parameter scale of exact intrinsic-distance transport. -/
theorem continuous_short_pairs (h : LocalDisjoint Γ) (ha : AnalyticAction Γ) (G : C(unitInterval,ℍ)) :
    letI := emetric Γ h ha
    ∃ e > 0, ∀ s t : unitInterval, dist s t < e →
      edist (ambientProjection Γ (G s)) (ambientProjection Γ (G t)) = edist (G s) (G t) := by
  letI := emetric Γ h ha
  obtain ⟨d,hd,hgap⟩ := compact_short_pairs Γ h ha (range G) (isCompact_range G.continuous)
  have hu := (CompactSpace.uniformContinuous_of_continuous G.continuous)
  obtain ⟨e,he,hclose⟩ := Metric.uniformContinuous_iff.mp hu (d/2) (by linarith)
  exact ⟨e,he,fun s t hst => hgap (G t) (mem_range_self t) (G s) (hclose hst).le⟩

/-- The actual ambient metric variation contracts under native projection. The converse is separate. -/
theorem projection_variation_le (h : LocalDisjoint Γ) (ha : AnalyticAction Γ)
    {α : Type*} [LinearOrder α] (G : α → ℍ) (s : Set α) :
    letI := emetric Γ h ha
    eVariationOn (ambientProjection Γ ∘ G) s ≤ eVariationOn G s := by
  letI := emetric Γ h ha
  simpa using (projection_lipschitz Γ h ha).lipschitzOnWith.comp_eVariationOn_le (fun _ _ => mem_univ _)

/-- Native total variation bounds the period for every noncontractible actual ambient Path lift. -/
theorem noncontractible_lift_variation_lower (h : LocalDisjoint Γ) (ell : ℝ)
    (hmin : ∀ g : Γ, g ≠ 1 → ∀ z : ℍ, ell ≤ dist z ((g : ℍ ≃ᵢ ℍ) z))
    {x : Ambient Γ} (p : Path x x) (G : C(unitInterval,ℍ)) (hG : ambientProjection Γ ∘ G = p)
    (hn : ¬p.Homotopic (Path.refl x)) : ENNReal.ofReal ell ≤ eVariationOn G univ := by
  have hneq : G 1 ≠ G 0 := fun hc => hn ((ThinPartClosedLoops.null_iff_lift_closed Γ h p G hG).mpr hc)
  have he : ambientProjection Γ (G 0) = ambientProjection Γ (G 1) := by
    exact (congrFun hG 0).trans (p.source.trans (p.target.symm.trans (congrFun hG 1).symm))
  obtain ⟨g,hg⟩ := (ambientProjection_eq_iff Γ (G 0) (G 1)).mp he
  have hg1 : g ≠ 1 := by intro he; subst g; exact hneq (by simpa using hg.symm)
  calc
    ENNReal.ofReal ell ≤ edist (G 0) (G 1) := by rw [edist_dist,← hg]; exact ENNReal.ofReal_le_ofReal (hmin g hg1 _)
    _ ≤ eVariationOn G univ := eVariationOn.edist_le G (mem_univ _) (mem_univ _)

/-- A literal clipped uniform grid, including the final endpoint for all later indices. -/
def grid (n i : ℕ) : unitInterval := ⟨min ((i:ℝ)/(n+1)) 1,
  ⟨le_min (div_nonneg (Nat.cast_nonneg i) (by positivity)) zero_le_one,min_le_right _ _⟩⟩

theorem grid_monotone (n : ℕ) : Monotone (grid n) := by
  intro i j hij
  change min ((i:ℝ)/(n+1)) 1 ≤ min ((j:ℝ)/(n+1)) 1
  exact min_le_min_right 1 (div_le_div_of_nonneg_right (Nat.cast_le.mpr hij) (by positivity))

theorem grid_zero (n : ℕ) : grid n 0 = 0 := by apply Subtype.ext; simp [grid]

theorem grid_last (n : ℕ) : grid n (n+1) = 1 := by
  apply Subtype.ext
  simp [grid,show (n:ℝ)+1 ≠ 0 by positivity]

theorem grid_coe (n i : ℕ) (hi : i ≤ n+1) : (grid n i : ℝ) = (i:ℝ)/(n+1) := by
  change min ((i:ℝ)/(n+1)) 1 = _
  apply min_eq_left
  apply (div_le_one (by positivity : (0:ℝ)<n+1)).mpr
  exact_mod_cast hi

theorem grid_close (n i : ℕ) (hi : i < n+1) {u v : unitInterval}
    (hu : u ∈ Icc (grid n i) (grid n (i+1))) (hv : v ∈ Icc (grid n i) (grid n (i+1))) :
    dist u v ≤ 1/((n:ℝ)+1) := by
  have h0 := grid_coe n i (by omega)
  have h1 := grid_coe n (i+1) (by omega)
  have hu0 : (grid n i : ℝ) ≤ u := hu.1
  have hu1 : (u:ℝ) ≤ grid n (i+1) := hu.2
  have hv0 : (grid n i : ℝ) ≤ v := hv.1
  have hv1 : (v:ℝ) ≤ grid n (i+1) := hv.2
  rw [h0] at hu0 hv0
  rw [h1] at hu1 hv1
  have hd : ((i+1:ℕ):ℝ)/((n:ℝ)+1)-(i:ℝ)/((n:ℝ)+1) = 1/((n:ℝ)+1) := by push_cast; ring
  change dist (u:ℝ) (v:ℝ) ≤ _
  rw [Real.dist_eq,abs_le]
  constructor <;> linarith

/-- Uniformly local pairwise distance equality gives equality of whole metric variations. -/
theorem variation_eq_of_uniform_short {E F : Type*} [PseudoEMetricSpace E] [PseudoEMetricSpace F]
    (f : unitInterval → E) (g : unitInterval → F) (e : ℝ) (he : 0 < e)
    (hfg : ∀ s t : unitInterval, dist s t < e → edist (f s) (f t) = edist (g s) (g t)) :
    eVariationOn f univ = eVariationOn g univ := by
  obtain ⟨n,hn⟩ := exists_nat_gt (1/e)
  have hmesh : 1/((n:ℝ)+1) < e := by
    apply (div_lt_iff₀ (by positivity : (0:ℝ)<n+1)).mpr
    have hlarge := (div_lt_iff₀ he).mp hn
    nlinarith
  have hpiece (i : ℕ) (hi : i ∈ Finset.range (n+1)) :
      eVariationOn f (Icc (grid n i) (grid n (i+1))) = eVariationOn g (Icc (grid n i) (grid n (i+1))) := by
    unfold eVariationOn
    congr 1
    funext p
    apply Finset.sum_congr rfl
    intro j hj
    exact hfg _ _ ((grid_close n i (Finset.mem_range.mp hi) (p.2.property.2 (j+1)) (p.2.property.2 j)).trans_lt hmesh)
  have hf := eVariationOn.sum' f (grid_monotone n) (n := n+1)
  have hg := eVariationOn.sum' g (grid_monotone n) (n := n+1)
  rw [grid_zero,grid_last] at hf hg
  have hI : Icc (0:unitInterval) 1 = univ := by
    ext t
    constructor
    · intro _; trivial
    · intro _
      change (0:ℝ) ≤ (t:ℝ) ∧ (t:ℝ) ≤ 1
      exact t.property
  rw [hI] at hf hg
  rw [← hf,← hg]
  exact Finset.sum_congr rfl hpiece

/-- Every actual continuous native lift preserves full metric total variation under projection. -/
theorem projection_variation_eq (h : LocalDisjoint Γ) (ha : AnalyticAction Γ) (G : C(unitInterval,ℍ)) :
    letI := emetric Γ h ha
    eVariationOn (ambientProjection Γ ∘ G) univ = eVariationOn G univ := by
  letI := emetric Γ h ha
  obtain ⟨e,he,hclose⟩ := continuous_short_pairs Γ h ha G
  exact variation_eq_of_uniform_short _ _ e he hclose

/-- Every actual noncontractible continuous Path obeys the native minimum in metric length. -/
theorem noncontractible_variation_lower (h : LocalDisjoint Γ) (ha : AnalyticAction Γ) (ell : ℝ)
    (hmin : ∀ g : Γ, g ≠ 1 → ∀ z : ℍ, ell ≤ dist z ((g : ℍ ≃ᵢ ℍ) z))
    {x : Ambient Γ} (p : Path x x) (hn : ¬p.Homotopic (Path.refl x)) :
    letI := emetric Γ h ha
    ENNReal.ofReal ell ≤ eVariationOn p univ := by
  letI := emetric Γ h ha
  have hz : ambientProjection Γ x.out = p 0 := (Quotient.out_eq x).trans p.source.symm
  let cov := projection_covering Γ h
  let G := cov.liftPath p.toContinuousMap x.out hz.symm
  have hG : ambientProjection Γ ∘ G = p := cov.liftPath_lifts p.toContinuousMap x.out hz.symm
  have hl := noncontractible_lift_variation_lower Γ h ell hmin p G hG hn
  rw [← projection_variation_eq Γ h ha G,hG] at hl
  exact hl

/-- Metric variation of every actual global C1 curve is bounded by its installed derivative length. -/
theorem C1_variation_le (h : LocalDisjoint Γ) (ha : AnalyticAction Γ) (gamma : ℝ → Ambient Γ)
    (hg : letI := chartedSpace Γ h; ContMDiff 𝓘(ℝ,ℝ) P 1 gamma) :
    letI := chartedSpace Γ h
    letI := analytic_manifold Γ h ha
    letI : RiemannianBundle (fun q : Ambient Γ => TangentSpace P q) := ThinPartAmbientMetric.bundle Γ h ha
    letI := emetric Γ h ha
    eVariationOn (fun t : unitInterval => gamma (t:ℝ)) univ ≤ Manifold.pathELength P gamma 0 1 := by
  letI := chartedSpace Γ h
  letI := analytic_manifold Γ h ha
  letI : RiemannianBundle (fun q : Ambient Γ => TangentSpace P q) := ThinPartAmbientMetric.bundle Γ h ha
  letI := emetric Γ h ha
  unfold eVariationOn
  apply iSup_le
  rintro ⟨n,u,hu,hs⟩
  have hb (i : ℕ) : edist (gamma (u (i+1))) (gamma (u i)) ≤ Manifold.pathELength P gamma (u i) (u (i+1)) := by
    change Manifold.riemannianEDist P (gamma (u (i+1))) (gamma (u i)) ≤ _
    rw [Manifold.riemannianEDist_comm]
    exact Manifold.riemannianEDist_le_pathELength hg.contMDiffOn rfl rfl (hu (Nat.le_succ i))
  have hsum (k : ℕ) : (∑ i ∈ Finset.range k, Manifold.pathELength P gamma (u i) (u (i+1))) =
      Manifold.pathELength P gamma (u 0) (u k) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ,ih]
      exact Manifold.pathELength_add (hu (Nat.zero_le k)) (hu (Nat.le_succ k))
  calc
    _ ≤ ∑ i ∈ Finset.range n, Manifold.pathELength P gamma (u i) (u (i+1)) := Finset.sum_le_sum (fun i _ => hb i)
    _ = Manifold.pathELength P gamma (u 0) (u n) := hsum n
    _ ≤ Manifold.pathELength P gamma 0 1 := Manifold.pathELength_mono (u 0).property.1 (u n).property.2

/-- Literal finite metric lengths of all noncontractible continuous Path loops. -/
def rectifiableLoopLengths (h : LocalDisjoint Γ) (ha : AnalyticAction Γ) : Set ℝ≥0∞ := by
  letI := emetric Γ h ha
  exact {L | ∃ x : Ambient Γ, ∃ p : Path x x,
    ¬p.Homotopic (Path.refl x) ∧ eVariationOn p univ = L ∧ L < ⊤}

def rectifiableSystole (h : LocalDisjoint Γ) (ha : AnalyticAction Γ) : ℝ≥0∞ := sInf (rectifiableLoopLengths Γ h ha)

/-- A finite attained C1 native minimum also attains the full continuous rectifiable infimum. -/
theorem rectifiable_attained (h : LocalDisjoint Γ) (ha : AnalyticAction Γ) (ell : ℝ)
    (hmin : ∀ g : Γ, g ≠ 1 → ∀ z : ℍ, ell ≤ dist z ((g : ℍ ≃ᵢ ℍ) z))
    (hmem : ENNReal.ofReal ell ∈ ThinPartClosedLoops.loopLengths Γ h ha) :
    ENNReal.ofReal ell ∈ rectifiableLoopLengths Γ h ha ∧ rectifiableSystole Γ h ha = ENNReal.ofReal ell := by
  letI := chartedSpace Γ h
  letI := analytic_manifold Γ h ha
  letI : RiemannianBundle (fun q : Ambient Γ => TangentSpace P q) := ThinPartAmbientMetric.bundle Γ h ha
  letI := emetric Γ h ha
  rcases hmem with ⟨gamma,hg,hcl,hn,hL⟩
  let p := ThinPartClosedLoops.loopPath Γ gamma hg.continuous hcl
  have hup : eVariationOn p univ ≤ ENNReal.ofReal ell := (C1_variation_le Γ h ha gamma hg).trans_eq hL
  have hlo := noncontractible_variation_lower Γ h ha ell hmin p hn
  have hv : eVariationOn p univ = ENNReal.ofReal ell := le_antisymm hup hlo
  have hm : ENNReal.ofReal ell ∈ rectifiableLoopLengths Γ h ha := ⟨gamma 0,p,hn,hv,ENNReal.ofReal_lt_top⟩
  refine ⟨hm,le_antisymm (sInf_le hm) ?_⟩
  apply le_sInf
  rintro L ⟨x,q,hq,hvar,hfin⟩
  rw [← hvar]
  exact noncontractible_variation_lower Γ h ha ell hmin q hq

/-- The genuine cyclic rectifiable infimum is one, attained by an actual loop. -/
theorem genuine_cyclic_rectifiable :
    rectifiableSystole (periodGroup 1) (cyclic_localDisjoint 1) (cyclic_analytic 1) = 1 ∧
    1 ∈ rectifiableLoopLengths (periodGroup 1) (cyclic_localDisjoint 1) (cyclic_analytic 1) := by
  have hh := rectifiable_attained (periodGroup 1) (cyclic_localDisjoint 1) (cyclic_analytic 1) 1
    (ThinPartClosedLoops.cyclic_motion_lower 1 (by norm_num))
    (ThinPartClosedLoops.period_mem_loopLengths (periodGroup 1) 1 le_rfl (cyclic_localDisjoint 1) (cyclic_analytic 1) (by norm_num))
  simpa using hh.symm

/-- The specified compact source has the same positive attained infimum for all rectifiable loops. -/
theorem source_rectifiable_attained (Λ : Subgroup SL(2,ℝ))
    [DiscreteTopology Λ] [IsMulTorsionFree Λ]
    [CompactSpace (Ambient (ThinPartUniformizingAction.nativeGroup Λ))] :
    ∃ ell > 0,
      rectifiableSystole (ThinPartUniformizingAction.nativeGroup Λ) (ThinPartUniformizingAction.nativeGroup_localDisjoint Λ)
        (ThinPartUniformizingAction.nativeGroup_analytic Λ) = ENNReal.ofReal ell ∧
      ENNReal.ofReal ell ∈ rectifiableLoopLengths (ThinPartUniformizingAction.nativeGroup Λ)
        (ThinPartUniformizingAction.nativeGroup_localDisjoint Λ) (ThinPartUniformizingAction.nativeGroup_analytic Λ) ∧
      ThinPartClosedLoops.c1Systole (ThinPartUniformizingAction.nativeGroup Λ)
        (ThinPartUniformizingAction.nativeGroup_localDisjoint Λ) (ThinPartUniformizingAction.nativeGroup_analytic Λ) = ENNReal.ofReal ell := by
  obtain ⟨ell,hell,g,hg,p,hroot,hp,hΓ,hmin,hd,hvol⟩ := ThinPartAttainedDisplacement.attained_primitive_period Λ
  letI : NeZero ell := ⟨ne_of_gt hell⟩
  let Γ := ThinPartUniformizingAction.nativeGroup Λ
  let h := ThinPartUniformizingAction.nativeGroup_localDisjoint Λ
  let ha := ThinPartUniformizingAction.nativeGroup_analytic Λ
  have hmn : ∀ k : Γ, k ≠ 1 → ∀ z : ℍ, ell ≤ dist z ((k : ℍ ≃ᵢ ℍ) z) := by
    intro k hk z
    obtain ⟨a,ha,he⟩ := k.property
    have hne : a ≠ 1 := by
      intro ha1
      apply hk
      apply Subtype.ext
      rw [← he,ha1,map_one]
      simp only [OneMemClass.coe_one]
    have hb := hmin ⟨a,ha⟩ (fun heq => hne (congrArg Subtype.val heq)) z
    simpa only [he] using hb
  have hc : ThinPartClosedLoops.c1Systole Γ h ha = ENNReal.ofReal ell := by
    rw [← ThinPartCompactThin.normalized_systole Λ p]
    exact ThinPartClosedLoops.c1Systole_eq_period _ ell hΓ _ _ hell (ThinPartMinimizingAxis.normalized_minimum Λ p ell hmin)
  obtain ⟨a,ha0,g0,hg0,p0,hr0,hp0,hsys,hmem⟩ := ThinPartClosedLoops.source_systolic_period Λ
  have hmem' : ENNReal.ofReal ell ∈ ThinPartClosedLoops.loopLengths Γ h ha := by rw [← hc,hsys]; exact hmem
  have hr := rectifiable_attained Γ h ha ell hmn hmem'
  exact ⟨ell,hell,hr.2,hr.1,hc⟩

theorem source_rectifiable_eq_C1 (Λ : Subgroup SL(2,ℝ))
    [DiscreteTopology Λ] [IsMulTorsionFree Λ]
    [CompactSpace (Ambient (ThinPartUniformizingAction.nativeGroup Λ))] :
    rectifiableSystole (ThinPartUniformizingAction.nativeGroup Λ) (ThinPartUniformizingAction.nativeGroup_localDisjoint Λ)
      (ThinPartUniformizingAction.nativeGroup_analytic Λ) =
    ThinPartClosedLoops.c1Systole (ThinPartUniformizingAction.nativeGroup Λ) (ThinPartUniformizingAction.nativeGroup_localDisjoint Λ)
      (ThinPartUniformizingAction.nativeGroup_analytic Λ) := by
  obtain ⟨ell,hell,hr,hm,hc⟩ := source_rectifiable_attained Λ
  exact hr.trans hc.symm

/-- The actual compact-source thin endpoint accepts the full continuous rectifiable Path domain. -/
theorem source_rectifiable_thin_endpoint (Λ : Subgroup SL(2,ℝ))
    [DiscreteTopology Λ] [IsMulTorsionFree Λ]
    [CompactSpace (Ambient (ThinPartUniformizingAction.nativeGroup Λ))]
    (A : ThinPartAmbientL2.Cover (ThinPartUniformizingAction.nativeGroup Λ)
      (ThinPartUniformizingAction.nativeGroup_localDisjoint Λ))
    (hsys : rectifiableSystole (ThinPartUniformizingAction.nativeGroup Λ)
      (ThinPartUniformizingAction.nativeGroup_localDisjoint Λ) (ThinPartUniformizingAction.nativeGroup_analytic Λ) ≤ ENNReal.ofReal (31/20))
    (harea : (ThinPartAmbientVolume.metricVolume (ThinPartUniformizingAction.nativeGroup Λ)
      (ThinPartUniformizingAction.nativeGroup_localDisjoint Λ)).real univ = 4*Real.pi)
    (lambda : ℝ) (hlambda : 0 ≤ lambda) :
    letI := chartedSpace (ThinPartUniformizingAction.nativeGroup Λ) (ThinPartUniformizingAction.nativeGroup_localDisjoint Λ)
    letI := analytic_manifold (ThinPartUniformizingAction.nativeGroup Λ) (ThinPartUniformizingAction.nativeGroup_localDisjoint Λ)
      (ThinPartUniformizingAction.nativeGroup_analytic Λ)
    letI : RiemannianBundle (fun q : Ambient (ThinPartUniformizingAction.nativeGroup Λ) => TangentSpace P q) :=
      ThinPartAmbientMetric.bundle _ (ThinPartUniformizingAction.nativeGroup_localDisjoint Λ) (ThinPartUniformizingAction.nativeGroup_analytic Λ)
    (∀ u : ThinPartAmbientScalarH1.ScalarH1 A (ThinPartUniformizingAction.nativeGroup_analytic Λ),
      (∫ q, ThinPartAmbientScalarH1.value A (ThinPartUniformizingAction.nativeGroup_analytic Λ) u q
        ∂ThinPartAmbientVolume.metricVolume _ (ThinPartUniformizingAction.nativeGroup_localDisjoint Λ)) = 0 →
      lambda*‖ThinPartAmbientScalarH1.value A (ThinPartUniformizingAction.nativeGroup_analytic Λ) u‖^2 ≤
        ∫ q, @norm (TangentSpace P q) _ (ThinPartAmbientScalarH1.gradient A (ThinPartUniformizingAction.nativeGroup_analytic Λ) u q)^2
          ∂ThinPartAmbientVolume.metricVolume _ (ThinPartUniformizingAction.nativeGroup_localDisjoint Λ)) →
      lambda < 3823719/1000000 := by
  rw [source_rectifiable_eq_C1] at hsys
  exact ThinPartCompactThin.source_thin_endpoint Λ A hsys harea lambda hlambda

end Bolza.ThinPartAmbientLengthMetric
