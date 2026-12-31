/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.CutMeshExistLocalCuffLine
public import Bolza.PaperSkeleton.BersDraft.CutMeshExistAffineBankAngle
public import Bolza.PaperSkeleton.BersDraft.CutMeshExistSignedLiftCover
import all Bolza.PaperSkeleton.BersDraft.CutMeshExistSignedNeighborhood
import Bolza.PaperSkeleton.BersDraft.CutTopologyTubeCoordinates
import Bolza.ThinPartCellRadial
import Mathlib.Analysis.Convex.Topology
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.CutMeshExistSignedAffineBank

open Set Filter Metric Topology Model Geodesics ClosedGeodesicsLoops
open HyperbolicPolygons.Lines HyperbolicPolygons.Hexagon
open CutTopologyCuffCylinder CutTopologyHalfPatches CutTopologySignedEdgeCopies
open CutTopologySignedTubeExtension CutTopologyTubeCoordinates
open CutMeshExistSignedNeighborhood CutMeshExistSignedLiftCover CutMeshExistLocalCuffLine
open CutMeshExistAffineBankAngle CutMeshExistNativeStarRegion
open ThinPartFermi (Plane)
open ThinPartNativeHalfspaces ThinPartCellRadial
open scoped UpperHalfPlane

private theorem convex_score_side (L : GeodesicLine) (d : ℝ) :
    Convex ℝ {p : Plane | 0 < d * affineScore L p} := by
  intro p hp q hq a b ha hb hab
  change 0 < d * affineScore L p at hp
  change 0 < d * affineScore L q at hq
  change 0 < d * affineScore L (a • p + b • q)
  have he : a = 1 - b := by linarith
  rw [he, score_affine_two, ← he, mul_add, mul_left_comm d a, mul_left_comm d b]
  by_cases h : a = 0
  · have hb' : 0 < b := by linarith
    simpa only [h, zero_mul, zero_add] using mul_pos hb' hq
  · exact add_pos_of_pos_of_nonneg (mul_pos (lt_of_le_of_ne ha (Ne.symm h)) hp) (mul_nonneg hb hq.le)

private theorem sign_constant_on_score_side (L : GeodesicLine) (x : Plane)
    {r : ℝ} {V : Set Plane} (hV : ball x r ⊆ V) (F : V → ℝ) (hF : Continuous F)
    (hzero : ∀ p : V, p.val ∈ ball x r → (F p = 0 ↔ affineScore L p.val = 0))
    (d : ℝ) :
    let U := {p : V | p.val ∈ ball x r ∧ 0 < d * affineScore L p.val}
    MapsTo F U (Ioi 0) ∨ MapsTo F U (Iio 0) := by
  let U := {p : V | p.val ∈ ball x r ∧ 0 < d * affineScore L p.val}
  have hU : IsPreconnected U := by
    apply IsInducing.subtypeVal.isPreconnected_image.mp
    have he : Subtype.val '' U = ball x r ∩ {p : Plane | 0 < d * affineScore L p} := by
      ext p
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact hy
      · intro hp
        exact ⟨⟨p, hV hp.1⟩, hp, rfl⟩
    rw [he]
    exact ((convex_ball x r).inter (convex_score_side L d)).isPreconnected
  exact hU.mapsTo_Ioi_or_Iio hF.continuousOn (fun p hp h =>
    (ne_of_gt hp.2) (by rw [(hzero p hp.1).mp h, mul_zero]))

private theorem sign_agrees_with_score (L : GeodesicLine) (x : Plane)
    {r : ℝ} {V : Set Plane} (hV : ball x r ⊆ V) (F : V → ℝ) (hF : Continuous F)
    (hzero : ∀ p : V, p.val ∈ ball x r → (F p = 0 ↔ affineScore L p.val = 0))
    (p q : V) (hp : p.val ∈ ball x r) (hq : q.val ∈ ball x r)
    (hpos : 0 < F p) (hneg : F q < 0) :
    ∃ d : ℝ, d ≠ 0 ∧ ∀ w : V, w.val ∈ ball x r →
      (0 ≤ F w ↔ 0 ≤ d * affineScore L w.val) := by
  have hp' : affineScore L p.val ≠ 0 := fun h => hpos.ne' ((hzero p hp).mpr h)
  have hq' : affineScore L q.val ≠ 0 := fun h => hneg.ne ((hzero q hq).mpr h)
  let d := affineScore L p.val
  have hpp : 0 < d * affineScore L p.val := mul_self_pos.mpr hp'
  rcases sign_constant_on_score_side L x hV F hF hzero d with hP | hP
  · have hqn : d * affineScore L q.val < 0 := by
      by_contra! h
      have h' := lt_of_le_of_ne h (Ne.symm (mul_ne_zero hp' hq'))
      have hqpos : 0 < F q := hP (show q.val ∈ ball x r ∧ 0 < d * affineScore L q.val from ⟨hq, h'⟩)
      exact (not_lt_of_ge hqpos.le) hneg
    have hqn' : 0 < (-d) * affineScore L q.val := by rwa [neg_mul, neg_pos]
    rcases sign_constant_on_score_side L x hV F hF hzero (-d) with hN | hN
    · have hqpos : 0 < F q := hN (show q.val ∈ ball x r ∧ 0 < (-d) * affineScore L q.val from ⟨hq, hqn'⟩)
      exact ((not_lt_of_ge hqpos.le) hneg).elim
    · refine ⟨d, hp', fun w hw => ?_⟩
      rcases lt_trichotomy (d * affineScore L w.val) 0 with h | h | h
      · have h' : 0 < (-d) * affineScore L w.val := by rwa [neg_mul, neg_pos]
        have hwn : F w < 0 := hN (show w.val ∈ ball x r ∧ 0 < (-d) * affineScore L w.val from ⟨hw, h'⟩)
        exact iff_of_false (not_le_of_gt hwn) (not_le_of_gt h)
      · rw [(hzero w hw).mpr ((mul_eq_zero.mp h).resolve_left hp'), h]
      · have hwp : 0 < F w := hP (show w.val ∈ ball x r ∧ 0 < d * affineScore L w.val from ⟨hw, h⟩)
        exact iff_of_true hwp.le h.le
  · exact ((not_lt_of_ge hpos.le)
      (hP (show p.val ∈ ball x r ∧ 0 < d * affineScore L p.val from ⟨hp, hpp⟩))).elim

variable {X : Surface} {c : Fin 3 → SimpleGeodesic X}

private theorem exists_radial_sign (D : CuffCollars c) (b : Fin 3 × Bool)
    {U : Set ℍ} (hU : IsOpen U) {z : ℍ} (hz : z ∈ U) (hc : X.projection z ∈ range (c b.1).path) :
    ∃ u ∈ U, ∃ ht : X.projection u ∈ D.tube b.1,
      0 < signedValue b.2 (tubeRadius D b.1 ⟨X.projection u, ht⟩) := by
  have hV := (projection_covering X).isOpenMap _ hU
  have hzV : X.projection z ∈ X.projection '' U := mem_image_of_mem _ hz
  obtain ⟨_, _, _, hv, _, y, hy, hyS⟩ :=
    exists_signed_neighborhood D b hc (hV.mem_nhds hzV)
  obtain ⟨u, hu, huY⟩ := hv hy
  obtain ⟨p, hp, hpY⟩ := hyS
  have he : (D.chart b.1 p).val = X.projection u := hpY.trans huY.symm
  let ht := he ▸ (D.chart b.1 p).property
  have he' : (⟨X.projection u, ht⟩ : D.tube b.1) = D.chart b.1 p := Subtype.ext he.symm
  refine ⟨u, hu, ht, ?_⟩
  rw [he']
  change 0 < signedValue b.2 ((D.chart b.1).symm (D.chart b.1 p)).1.val
  rw [(D.chart b.1).symm_apply_apply]
  exact hp.1

/-- The actual collar sign agrees locally with the half-plane of the
lifted cuff in the native angle chart. -/
theorem signedLiftDomain_eq_starRegion_near (D : CuffCollars c) (b : Fin 3 × Bool)
    (z : ℍ) (hz : X.projection z ∈ range (c b.1).path) :
    ∃ (ν : Real.Angle) (s : ℝ), 0 < s ∧ ∀ u ∈ ball z s,
      u ∈ signedLiftDomain D b ↔ u ∈ starRegion z (some ν) := by
  obtain ⟨L, r, hr, hzL, hline⟩ := exists_local_cuff_line (c b.1) z hz
  let V := tubeCoordinates D b.1
  let O := ball z r ∩ X.projection ⁻¹' D.tube b.1
  have hO : IsOpen O := isOpen_ball.inter ((D.openTube b.1).preimage (projection_continuous X))
  have hzO : z ∈ O := ⟨mem_ball_self hr, cuff_subset_tube D b.1 hz⟩
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp
    (coordinates_openMap O hO) (coordinates z) (mem_image_of_mem _ hzO)
  have hV : ball (coordinates z) ε ⊆ V := by
    intro p hp
    obtain ⟨u, hu, rfl⟩ := hball hp
    exact mem_image_of_mem coordinates hu.2
  let F (p : V) := signedValue b.2 (tubeRadius D b.1 (tubeProjection D b.1 p))
  have hF : Continuous F := by
    have h := (tubeRadius_continuous D b.1).comp (tubeProjection_continuous D b.1)
    cases hb : b.2
    · simpa [F, signedValue, hb, Function.comp_def] using h.neg
    · simpa [F, signedValue, hb, Function.comp_def] using h
  have hcoords (p : V) : coordinates (tubeLift D b.1 p) = p.val := coordinates_tubeLift D b.1 p
  have hzero (p : V) (hp : p.val ∈ ball (coordinates z) ε) :
      F p = 0 ↔ affineScore L p.val = 0 := by
    obtain ⟨u, hu, he⟩ := hball hp
    have ht : tubeLift D b.1 p = u := coordinates_injective ((hcoords p).trans he.symm)
    have hfr : F p = 0 ↔ tubeRadius D b.1 (tubeProjection D b.1 p) = 0 := by
      cases hb : b.2 <;> simp [F, signedValue, hb]
    rw [hfr, tubeRadius_eq_zero_iff]
    change X.projection (tubeLift D b.1 p) ∈ range (c b.1).path ↔ _
    rw [ht, hline u hu.1, ← he]
    exact carrier_iff_equation L u
  let U := coordinates ⁻¹' ball (coordinates z) ε
  have hU : IsOpen U := isOpen_ball.preimage coordinates_continuous
  have hzU : z ∈ U := mem_ball_self hε
  obtain ⟨p, hp, ht, hpos⟩ := exists_radial_sign D b hU hzU hz
  obtain ⟨q, hq, ht', hneg⟩ := exists_radial_sign D (b.1, !b.2) hU hzU hz
  let lift (u : U) : V := ⟨coordinates u.val, hV u.property⟩
  have hval (u : U) (h : X.projection u.val ∈ D.tube b.1) :
      tubeProjection D b.1 (lift u) = ⟨X.projection u.val, h⟩ :=
    Subtype.ext (congrArg X.projection (coordinates_injective (hcoords (lift u))))
  have hp' : 0 < F (lift ⟨p, hp⟩) := by
    change 0 < signedValue b.2 (tubeRadius D b.1 (tubeProjection D b.1 (lift ⟨p, hp⟩)))
    rw [hval _ ht]
    exact hpos
  have hq' : F (lift ⟨q, hq⟩) < 0 := by
    change signedValue b.2 (tubeRadius D b.1 (tubeProjection D b.1 (lift ⟨q, hq⟩))) < 0
    rw [hval _ ht']
    cases hb : b.2 <;> simp [signedValue, hb] at hneg ⊢ <;> linarith only [hneg]
  obtain ⟨d, hd, hsign⟩ := sign_agrees_with_score L (coordinates z) hV F hF hzero
    (lift ⟨p, hp⟩) (lift ⟨q, hq⟩) hp hq hp' hq'
  obtain ⟨ν, hν⟩ := exists_starRegion_eq_affineBank L z hzL d hd
  obtain ⟨s, hs, hsub⟩ := Metric.isOpen_iff.mp hU z hzU
  refine ⟨ν, s, hs, fun u hu => ?_⟩
  have hUu := hsub hu
  let w := lift ⟨u, hUu⟩
  have htube : X.projection u ∈ D.tube b.1 := by
    obtain ⟨v, hv, he⟩ := hball hUu
    exact (coordinates_injective he) ▸ hv.2
  have hS : u ∈ signedLiftDomain D b ↔ 0 ≤ F w := by
    change u ∈ signedLiftDomain D b ↔
      0 ≤ signedValue b.2 (tubeRadius D b.1 (tubeProjection D b.1 (lift ⟨u, hUu⟩)))
    rw [hval _ htube]
    exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨htube, h⟩⟩
  exact hS.trans ((hsign w hUu).trans (hν u).symm)

end Bolza.PaperSkeleton.BersDraft.CutMeshExistSignedAffineBank
