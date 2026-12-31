/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module
public import Bolza.ThinPartCayleySchwarz
public import Bolza.ThinPartClosedLoops
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
namespace Bolza.WPDiskEmbedding
open Topology Set Metric
/-- A displacement bound at the center suffices for the full open half-radius ball. -/
theorem translate_ball_disjoint {X : Type*} [MetricSpace X]
    (Γ : Subgroup (X ≃ᵢ X)) (x : X) (d r : ℝ)
    (hgap : ∀ g : Γ, g ≠ 1 → d ≤ dist x ((g : X ≃ᵢ X) x)) (hr : 2*r ≤ d)
    (g : Γ) (hg : g ≠ 1) :
    Disjoint ((g : X ≃ᵢ X) '' ball x r) (ball x r) := by
  apply Set.disjoint_left.mpr
  rintro y ⟨u,hu,rfl⟩ hy
  have htri := dist_triangle x ((g : X ≃ᵢ X) u) ((g : X ≃ᵢ X) x)
  rw [(g : X ≃ᵢ X).dist_eq] at htri
  have hx : dist x ((g : X ≃ᵢ X) u) < r := by simpa only [mem_ball,dist_comm] using hy
  have hu' : dist u x < r := hu
  linarith [hgap g hg]

theorem projection_ball_injOn {X Y : Type*} [MetricSpace X]
    (Γ : Subgroup (X ≃ᵢ X)) (q : X → Y)
    (hq : ∀ u v, q u=q v ↔ ∃ g : Γ, (g : X ≃ᵢ X) u=v)
    (x : X) (d r : ℝ)
    (hgap : ∀ g : Γ, g ≠ 1 → d ≤ dist x ((g : X ≃ᵢ X) x)) (hr : 2*r ≤ d) :
    InjOn q (ball x r) := by
  intro u hu v hv he
  obtain ⟨g,hg⟩ := (hq u v).mp he
  by_cases h1 : g=1
  · simpa only [h1,OneMemClass.coe_one,IsometryEquiv.coe_one,id_eq] using hg
  · exact False.elim (Set.disjoint_left.mp (translate_ball_disjoint Γ x d r hgap hr g h1) ⟨u,hu,hg⟩ hv)

def ballProjection {X Y : Type*} [MetricSpace X] (q : X → Y) (x : X) (r : ℝ) : ball x r → Y :=
  fun u => q u.val

theorem ballProjection_openEmbedding {X Y : Type*} [MetricSpace X] [TopologicalSpace Y]
    (Γ : Subgroup (X ≃ᵢ X)) (q : X → Y) (hc : Continuous q) (ho : IsOpenMap q)
    (hq : ∀ u v, q u=q v ↔ ∃ g : Γ, (g : X ≃ᵢ X) u=v)
    (x : X) (d r : ℝ)
    (hgap : ∀ g : Γ, g ≠ 1 → d ≤ dist x ((g : X ≃ᵢ X) x)) (hr : 2*r ≤ d) :
    IsOpenEmbedding (ballProjection q x r) := by
  apply IsOpenEmbedding.of_continuous_injective_isOpenMap
  · exact hc.comp continuous_subtypeVal
  · intro u v he
    exact Subtype.ext (projection_ball_injOn Γ q hq x d r hgap hr u.property v.property he)
  · exact ho.comp isOpen_ball.isOpenMap_subtypeVal

theorem tanh_lt_tanh_iff (a b : ℝ) : Real.tanh a < Real.tanh b ↔ a<b := by
  have h := Real.artanh_lt_artanh_iff
    (show Real.tanh a ∈ Ioo (-1) 1 from ⟨Real.neg_one_lt_tanh _,Real.tanh_lt_one _⟩)
    (show Real.tanh b ∈ Ioo (-1) 1 from ⟨Real.neg_one_lt_tanh _,Real.tanh_lt_one _⟩)
  simpa only [Real.artanh_tanh] using h.symm

open scoped UpperHalfPlane ComplexConjugate ContDiff Manifold ENNReal
open ThinPartEmbeddedCollar ThinPartAmbientCharts ThinPartCayleySchwarz
local notation "C" => 𝓘(ℂ,ℂ)

/-- Positive native motion gives the existing covering-disjointness premise. -/
theorem gap_localDisjoint (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (d : ℝ) (hd : 0<d)
    (hgap : ∀ g : Γ, g ≠ 1 → ∀ z : ℍ, d ≤ dist z ((g : ℍ ≃ᵢ ℍ) z)) :
    LocalDisjoint Γ := by
  intro z
  refine ⟨ball z (d/2), ball_mem_nhds z (by linarith), ?_⟩
  intro g hi
  by_contra hg
  obtain ⟨y,hy,hz⟩ := hi
  exact Set.disjoint_left.mp
    (translate_ball_disjoint Γ z d (d/2) (fun g hg => hgap g hg z) (by linarith) g hg) hy hz

/-- The actual quotient projection embeds the open native half-radius ball. -/
theorem native_ball_openEmbedding (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (z : ℍ) (d r : ℝ)
    (hgap : ∀ g : Γ, g ≠ 1 → d ≤ dist z ((g : ℍ ≃ᵢ ℍ) z)) (hr : 2*r ≤ d) :
    IsOpenEmbedding (ballProjection (ambientProjection Γ) z r) :=
  ballProjection_openEmbedding Γ (ambientProjection Γ) (ambientProjection_continuous Γ)
    (ambientProjection_open Γ) (ambientProjection_eq_iff Γ) z d r hgap hr

/-- The reverse Cayley identity is proved only on its genuine unit disk. -/
theorem toDisk_fromDisk (z : ℍ) (u : ℂ) (hu : ‖u‖<1) :
    toDisk z (fromDisk z u)=u := by
  apply (div_eq_iff (denominator_ne z (fromDisk z u))).mpr
  rw [fromDisk_coe z u hu]
  unfold inverseExpr
  field_simp [one_sub_ne u hu]
  <;> ring

theorem toDisk_ball_iff (z w : ℍ) (s : ℝ) :
    ‖toDisk z w‖ < Real.tanh (s/2) ↔ w ∈ ball z s := by
  rw [toDisk_norm,tanh_lt_tanh_iff]
  change dist w z/2 < s/2 ↔ dist w z<s
  constructor <;> intro h <;> linarith

theorem fromDisk_ball_iff (z : ℍ) (u : ℂ) (hu : ‖u‖<1) (s : ℝ) :
    fromDisk z u ∈ ball z s ↔ ‖u‖ < Real.tanh (s/2) := by
  rw [← toDisk_ball_iff,toDisk_fromDisk z u hu]

/-- Actual rational Cayley coordinates identify the open Euclidean and hyperbolic balls. -/
def diskBallHomeomorph (z : ℍ) (s : ℝ) :
    ball (0:ℂ) (Real.tanh (s/2)) ≃ₜ ball z s where
  toFun u := ⟨fromDisk z u, (fromDisk_ball_iff z u
    (lt_trans (by simpa only [mem_ball,dist_zero_right] using u.property) (Real.tanh_lt_one (s/2))) s).mpr
    (by simpa only [mem_ball,dist_zero_right] using u.property)⟩
  invFun w := ⟨toDisk z w,(by simpa only [mem_ball,dist_zero_right] using
    (toDisk_ball_iff z w s).mpr w.property)⟩
  left_inv u := Subtype.ext (toDisk_fromDisk z u
    (lt_trans (by simpa only [mem_ball,dist_zero_right] using u.property) (Real.tanh_lt_one (s/2))))
  right_inv w := Subtype.ext (fromDisk_toDisk z w)
  continuous_toFun := by
    have hc : Continuous (fun u : ball (0:ℂ) (Real.tanh (s/2)) => fromDisk z (u:ℂ)) := by
      apply continuous_iff_continuousAt.mpr
      intro u
      have hu : ‖(u:ℂ)‖<1 := lt_trans
        (show ‖(u:ℂ)‖<Real.tanh (s/2) from by simpa only [mem_ball,dist_zero_right] using u.property)
        (Real.tanh_lt_one (s/2))
      exact (fromDisk_analyticAt z u hu).continuousAt.comp continuous_subtypeVal.continuousAt
    exact hc.subtype_mk _
  continuous_invFun := ((toDisk_analytic z).continuous.comp continuous_subtypeVal).subtype_mk _

/-- The actual source-valued disk map; no chart is chosen from a norm radius. -/
def diskProjection (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (z : ℍ) (s : ℝ) :
    ball (0:ℂ) (Real.tanh (s/2)) → Ambient Γ :=
  fun u => ambientProjection Γ (fromDisk z u)

theorem diskProjection_openEmbedding (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (z : ℍ) (d s : ℝ)
    (hgap : ∀ g : Γ, g ≠ 1 → d ≤ dist z ((g : ℍ ≃ᵢ ℍ) z)) (hs : 2*s ≤ d) :
    IsOpenEmbedding (diskProjection Γ z s) :=
  (native_ball_openEmbedding Γ z d s hgap hs).comp (diskBallHomeomorph z s).isOpenEmbedding

theorem diskProjection_range (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (z : ℍ) (s : ℝ) :
    range (diskProjection Γ z s) = ambientProjection Γ '' ball z s := by
  ext q
  constructor
  · rintro ⟨u,rfl⟩
    exact ⟨(diskBallHomeomorph z s u).val,(diskBallHomeomorph z s u).property,rfl⟩
  · rintro ⟨w,hw,rfl⟩
    refine ⟨(diskBallHomeomorph z s).symm ⟨w,hw⟩,?_⟩
    exact congrArg (ambientProjection Γ ∘ Subtype.val) ((diskBallHomeomorph z s).apply_symm_apply ⟨w,hw⟩)

/-- Transfer to the supplied original source homeomorphism, retaining the same quotient map. -/
theorem source_disk_openEmbedding {M : Type*} [TopologicalSpace M]
    (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (e : Ambient Γ ≃ₜ M) (z : ℍ) (d s : ℝ)
    (hgap : ∀ g : Γ, g ≠ 1 → d ≤ dist z ((g : ℍ ≃ᵢ ℍ) z)) (hs : 2*s ≤ d) :
    IsOpenEmbedding (e ∘ diskProjection Γ z s) :=
  e.isOpenEmbedding.comp (diskProjection_openEmbedding Γ z d s hgap hs)

/-- Genuine complex covering regularity supplies the complex disk regularity independently of metrics. -/
theorem source_disk_analyticAt {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
    (pr : ℍ → M) (hpr : ContMDiff C C ω pr) (z : ℍ) (u : ℂ) (hu : ‖u‖<1) :
    ContMDiffAt C C ω (pr ∘ fromDisk z) u :=
  (hpr (fromDisk z u)).comp u (fromDisk_analyticAt z u hu)

/-- A projected minimizing segment is a genuine noncontractible loop of its displacement length. -/
theorem displacement_mem_loopLengths (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ)
    (ha : AnalyticAction Γ) (g : Γ) (hg : g ≠ 1) (z : ℍ) :
    ENNReal.ofReal (dist z ((g : ℍ ≃ᵢ ℍ) z)) ∈ ThinPartClosedLoops.loopLengths Γ h ha := by
  letI := chartedSpace Γ h
  letI := analytic_manifold Γ h ha
  letI := ThinPartAmbientMetric.bundle Γ h ha
  obtain ⟨G,hG,h0,h1,hL⟩ := ThinPartHyperbolicDistance.exists_minimizing_path z ((g : ℍ ≃ᵢ ℍ) z)
  have hc : (ambientProjection Γ ∘ G) 1=(ambientProjection Γ ∘ G) 0 := by
    simp only [Function.comp_apply,h0,h1,projection_invariant]
  have hp := ((projection_analytic Γ h ha).of_le (by simp)).comp (hG.of_le (by simp) : ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) 1 G)
  refine ⟨ambientProjection Γ ∘ G,hp,hc,?_,?_⟩
  · intro hn
    have he := (ThinPartClosedLoops.real_null_iff_lift_closed Γ h (ambientProjection Γ ∘ G)
      hp.continuous hc ⟨G,hG.continuous⟩ rfl).mp hn
    change G 1=G 0 at he
    rw [h0,h1] at he
    exact hg (localDisjoint_free Γ h g z he)
  · simpa only [edist_dist] using
      (ThinPartMinimizingAxis.ambient_projection_length Γ h ha G (hG.of_le (by simp))).trans hL

/-- A genuine C1 systole lower bound gives every-point native motion, without a motion premise. -/
theorem systole_displacement (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ)
    (ha : AnalyticAction Γ) (sys : ℝ)
    (hsys : ENNReal.ofReal sys ≤ ThinPartClosedLoops.c1Systole Γ h ha)
    (g : Γ) (hg : g ≠ 1) (z : ℍ) : sys ≤ dist z ((g : ℍ ≃ᵢ ℍ) z) := by
  have hh := hsys.trans (sInf_le (displacement_mem_loopLengths Γ h ha g hg z))
  exact (ENNReal.ofReal_le_ofReal_iff dist_nonneg).mp hh

/-- The open physical half-systole disk is constructed from the actual native C1 systole. -/
theorem systole_disk_openEmbedding (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ)
    (ha : AnalyticAction Γ) (sys : ℝ)
    (hsys : ENNReal.ofReal sys ≤ ThinPartClosedLoops.c1Systole Γ h ha) (z : ℍ) :
    IsOpenEmbedding (diskProjection Γ z (sys/2)) := by
  apply diskProjection_openEmbedding Γ z sys (sys/2) _ (by linarith)
  exact fun g hg => systole_displacement Γ h ha sys hsys g hg z
end Bolza.WPDiskEmbedding

run_cmd do
  for n in [
      ``Bolza.WPDiskEmbedding.translate_ball_disjoint,
      ``Bolza.WPDiskEmbedding.projection_ball_injOn,
      ``Bolza.WPDiskEmbedding.ballProjection,
      ``Bolza.WPDiskEmbedding.ballProjection_openEmbedding,
      ``Bolza.WPDiskEmbedding.tanh_lt_tanh_iff,
      ``Bolza.WPDiskEmbedding.gap_localDisjoint,
      ``Bolza.WPDiskEmbedding.native_ball_openEmbedding,
      ``Bolza.WPDiskEmbedding.toDisk_fromDisk,
      ``Bolza.WPDiskEmbedding.toDisk_ball_iff,
      ``Bolza.WPDiskEmbedding.fromDisk_ball_iff,
      ``Bolza.WPDiskEmbedding.diskBallHomeomorph,
      ``Bolza.WPDiskEmbedding.diskProjection,
      ``Bolza.WPDiskEmbedding.diskProjection_openEmbedding,
      ``Bolza.WPDiskEmbedding.diskProjection_range,
      ``Bolza.WPDiskEmbedding.source_disk_openEmbedding,
      ``Bolza.WPDiskEmbedding.source_disk_analyticAt,
      ``Bolza.WPDiskEmbedding.displacement_mem_loopLengths,
      ``Bolza.WPDiskEmbedding.systole_displacement,
      ``Bolza.WPDiskEmbedding.systole_disk_openEmbedding] do
    let info ← Lean.getConstInfo n
    if info.type.hasSorry then Lean.throwError m!"{n}: recovery in type"
    if let some value := info.value? then
      if value.hasSorry then Lean.throwError m!"{n}: recovery in value"

#print Bolza.WPDiskEmbedding.translate_ball_disjoint
#print axioms Bolza.WPDiskEmbedding.translate_ball_disjoint
#print Bolza.WPDiskEmbedding.projection_ball_injOn
#print axioms Bolza.WPDiskEmbedding.projection_ball_injOn
#print Bolza.WPDiskEmbedding.ballProjection
#print axioms Bolza.WPDiskEmbedding.ballProjection
#print Bolza.WPDiskEmbedding.ballProjection_openEmbedding
#print axioms Bolza.WPDiskEmbedding.ballProjection_openEmbedding
#print Bolza.WPDiskEmbedding.tanh_lt_tanh_iff
#print axioms Bolza.WPDiskEmbedding.tanh_lt_tanh_iff
#print Bolza.WPDiskEmbedding.gap_localDisjoint
#print axioms Bolza.WPDiskEmbedding.gap_localDisjoint
#print Bolza.WPDiskEmbedding.native_ball_openEmbedding
#print axioms Bolza.WPDiskEmbedding.native_ball_openEmbedding
#print Bolza.WPDiskEmbedding.toDisk_fromDisk
#print axioms Bolza.WPDiskEmbedding.toDisk_fromDisk
#print Bolza.WPDiskEmbedding.toDisk_ball_iff
#print axioms Bolza.WPDiskEmbedding.toDisk_ball_iff
#print Bolza.WPDiskEmbedding.fromDisk_ball_iff
#print axioms Bolza.WPDiskEmbedding.fromDisk_ball_iff
#print Bolza.WPDiskEmbedding.diskBallHomeomorph
#print axioms Bolza.WPDiskEmbedding.diskBallHomeomorph
#print Bolza.WPDiskEmbedding.diskProjection
#print axioms Bolza.WPDiskEmbedding.diskProjection
#print Bolza.WPDiskEmbedding.diskProjection_openEmbedding
#print axioms Bolza.WPDiskEmbedding.diskProjection_openEmbedding
#print Bolza.WPDiskEmbedding.diskProjection_range
#print axioms Bolza.WPDiskEmbedding.diskProjection_range
#print Bolza.WPDiskEmbedding.source_disk_openEmbedding
#print axioms Bolza.WPDiskEmbedding.source_disk_openEmbedding
#print Bolza.WPDiskEmbedding.source_disk_analyticAt
#print axioms Bolza.WPDiskEmbedding.source_disk_analyticAt
#print Bolza.WPDiskEmbedding.displacement_mem_loopLengths
#print axioms Bolza.WPDiskEmbedding.displacement_mem_loopLengths
#print Bolza.WPDiskEmbedding.systole_displacement
#print axioms Bolza.WPDiskEmbedding.systole_displacement
#print Bolza.WPDiskEmbedding.systole_disk_openEmbedding
#print axioms Bolza.WPDiskEmbedding.systole_disk_openEmbedding
