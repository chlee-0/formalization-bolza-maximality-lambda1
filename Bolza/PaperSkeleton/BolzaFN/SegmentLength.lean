/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BolzaFN.Segments
public import Bolza.PaperSkeleton.FNDraft.ModelMetric
import Bolza.PaperSkeleton.FNDraft.Radial
import Bolza.HyperbolicPants.Segments
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Bolza.PaperSkeleton.BolzaFN.SegmentLength

open Filter Set Topology
open scoped ENNReal NNReal unitInterval
open FNDraft.ModelMetric (inclClosed inclClosed_dist_near)
open FNDraft.Radial (d reach_one)
open HyperbolicPants.Gluing
open HyperbolicPolygons.Hexagon (RightAngledHexagon)
open Model (intrinsicPseudoMetric)
open Segments (endpoint len put put_cont Segment H Y)
open Theta (Lengths Triple)
open ThetaFamily.DoubleAtlasBall (pieceInclusion pieceInclusion_isometry)
open ThetaFamily.OrbitSurface.ClosedDouble (closedDoubleSurface)
open ThetaFamily.OrbitSurface.ConcreteAtlas (thetaHexagon)
open HyperbolicPants.Segments
  (segmentPoint segmentPoint_dist segmentPoint_zero segmentPoint_one)

private theorem image_endpoints_le (l : Lengths) (t : Triple) (side : Bool)
    {K : ℝ≥0} (γ : ℝ → Pants (thetaHexagon l)) (hγ : LipschitzWith K γ) :
    d (closedDoubleSurface l t) (inclClosed l t side (γ 0)) (inclClosed l t side (γ 1)) ≤
      (K : ℝ≥0∞) := by
  let X := closedDoubleSurface l t
  let f := inclClosed l t side ∘ γ
  have hreach : d X (f 0) (f 1) ≤ (K : ℝ≥0∞) * ENNReal.ofReal 1 := by
    apply reach_one (fun u => d X (f 0) (f u) ≤ (K : ℝ≥0∞) * ENNReal.ofReal u)
    · rw [ENNReal.ofReal_zero, mul_zero]
      exact le_of_eq ((intrinsicPseudoMetric X).edist_self (f 0))
    intro c
    obtain ⟨U, hlocal, hU, hc⟩ :=
      mem_nhds_iff.mp (inclClosed_dist_near l t side (γ c))
    refine ⟨γ ⁻¹' U, hU.preimage hγ.continuous, hc, ?_⟩
    intro a b ha hab hends hstart
    have hdist : d X (f a) (f b) = edist (γ a) (γ b) := by
      rcases hends with ⟨rfl, hb⟩ | ⟨rfl, ha'⟩
      · exact (hlocal hb).trans (edist_dist _ _).symm
      · calc
          d X (f a) (f b) = d X (f b) (f a) :=
            (intrinsicPseudoMetric X).edist_comm _ _
          _ = edist (γ b) (γ a) := (hlocal ha').trans (edist_dist _ _).symm
          _ = _ := edist_comm _ _
    have hseg : edist (γ a) (γ b) ≤ (K : ℝ≥0∞) * ENNReal.ofReal (b - a) := by
      simpa only [edist_dist a b, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hab),
        neg_sub] using hγ.edist_le_mul a b
    calc
      _ ≤ d X (f 0) (f a) + d X (f a) (f b) := (intrinsicPseudoMetric X).edist_triangle _ _ _
      _ ≤ (K : ℝ≥0∞) * ENNReal.ofReal a + (K : ℝ≥0∞) * ENNReal.ofReal (b - a) :=
        add_le_add hstart (hdist.trans_le hseg)
      _ = _ := by
        rw [← mul_add, ← ENNReal.ofReal_add ha (sub_nonneg.mpr hab), show a + (b - a) = b by ring]
  simpa only [X, f, Function.comp_apply, ENNReal.ofReal_one, mul_one] using hreach

private theorem segmentPoint_lipschitz {hex : RightAngledHexagon} (p q : Piece hex) :
    LipschitzWith (⟨dist p q, dist_nonneg⟩ : ℝ≥0) (segmentPoint hex p q) := by
  apply LipschitzWith.of_dist_le_mul
  intro v w
  change dist (segmentPoint hex p q v) (segmentPoint hex p q w) ≤
    dist p q * dist (v : ℝ) (w : ℝ)
  rw [segmentPoint_dist, Real.dist_eq]

private theorem same_piece_edist_le (l : Lengths) (t : Triple) (side piece : Bool)
    (p q : Piece (thetaHexagon l)) :
    d (closedDoubleSurface l t)
      (inclClosed l t side (pieceInclusion (thetaHexagon l) piece p))
      (inclClosed l t side (pieceInclusion (thetaHexagon l) piece q)) ≤ edist p q := by
  let γ := segmentPoint (thetaHexagon l) p q
  let K : ℝ≥0 := ⟨dist p q, dist_nonneg⟩
  have hγ : LipschitzWith K γ := segmentPoint_lipschitz p q
  have h0 : γ 0 = p := segmentPoint_zero _ _ _
  have h1 : γ 1 = q := segmentPoint_one _ _ _
  let η := pieceInclusion (thetaHexagon l) piece ∘ γ ∘ projIcc 0 1 zero_le_one
  have hη : LipschitzWith K η := by
    simpa only [one_mul, mul_one, Function.comp_assoc] using
      ((pieceInclusion_isometry (thetaHexagon l) piece).lipschitzWith.comp
        (hγ.comp (LipschitzWith.projIcc (zero_le_one : (0 : ℝ) ≤ 1))))
  have e0 : η 0 = pieceInclusion (thetaHexagon l) piece p := by
    change pieceInclusion _ _ (γ (projIcc 0 1 zero_le_one 0)) = _
    rw [projIcc_of_mem zero_le_one (left_mem_Icc.mpr (zero_le_one : (0 : ℝ) ≤ 1))]
    exact congrArg (pieceInclusion _ _) h0
  have e1 : η 1 = pieceInclusion (thetaHexagon l) piece q := by
    change pieceInclusion _ _ (γ (projIcc 0 1 zero_le_one 1)) = _
    rw [projIcc_of_mem zero_le_one (right_mem_Icc.mpr (zero_le_one : (0 : ℝ) ≤ 1))]
    exact congrArg (pieceInclusion _ _) h1
  have hK : (K : ℝ≥0∞) = edist p q := by
    rw [← ENNReal.ofReal_coe_nnreal, edist_dist] <;> rfl
  simpa only [e0, e1, hK] using image_endpoints_le l t side η hη

/-- Each inclusion into the sewn surface is nonexpanding with respect to
the pants metric, including across the seams between its two hexagons. -/
theorem inclClosed_edist_le (l : Lengths) (t : Triple) (side : Bool)
    (p q : Pants (thetaHexagon l)) :
    @edist _ (intrinsicPseudoMetric (closedDoubleSurface l t)).toEDist
      (inclClosed l t side p) (inclClosed l t side q) ≤ edist p q := by
  let H := thetaHexagon l
  let X := closedDoubleSurface l t
  let f := inclClosed l t side
  have hcross (x y : Piece H) : d X (f (left H x)) (f (right H y)) ≤ edist (left H x) (right H y) := by
    obtain ⟨z, hz⟩ := dist_across H x y
    have hseam := seam_identified H z.val z.property
    calc
      _ ≤ d X (f (left H x)) (f (left H z.val)) + d X (f (left H z.val)) (f (right H y)) :=
        (intrinsicPseudoMetric X).edist_triangle _ _ _
      _ ≤ edist x z.val + edist z.val y := by
        apply add_le_add
        · exact same_piece_edist_le l t side false x z.val
        · rw [hseam]
          exact same_piece_edist_le l t side true z.val y
      _ = _ := by
        rw [edist_dist (left H x) (right H y), hz, dist_comm y z.val,
          ENNReal.ofReal_add dist_nonneg dist_nonneg, edist_dist x z.val, edist_dist z.val y]
  have hpieces (v : Pants H) : v ∈ range (left H) ∪ range (right H) := by
    rw [range_left_union_right]
    exact mem_univ v
  rcases hpieces p with ⟨x, rfl⟩ | ⟨x, rfl⟩ <;>
    rcases hpieces q with ⟨y, rfl⟩ | ⟨y, rfl⟩
  · rw [left_isometry H x y]
    exact same_piece_edist_le l t side false x y
  · exact hcross x y
  · rw [(intrinsicPseudoMetric X).edist_comm (f (right H x)) (f (left H y)),
      edist_comm (right H x) (left H y)]
    exact hcross y x
  · rw [right_isometry H x y]
    exact same_piece_edist_le l t side true x y

/-- Transfer the variation bound of a path in one model pants to either
copy of that path in the uncut native closed double. -/
theorem len_put_map_le (r : Triple) (side : Bool) {p q : Pants H} (γ : Path p q) :
    len (Y r) (γ.map (put_cont r side)) ≤ eVariationOn γ univ := by
  letI : PseudoEMetricSpace (Y r).carrier := intrinsicPseudoMetric (Y r)
  have hput : put r side = inclClosed lengths (twice r) side := rfl
  have hf : LipschitzWith 1 (put r side) := by
    intro x y
    rw [hput, ENNReal.coe_one, one_mul]
    exact inclClosed_edist_le lengths (twice r) side x y
  have hmap : (⇑(γ.map (put_cont r side))) = put r side ∘ γ := rfl
  unfold len
  rw [hmap]
  simpa only [ENNReal.coe_one, one_mul] using
    hf.lipschitzOnWith.comp_eVariationOn_le (mapsTo_univ γ univ)

private theorem lipschitz_path_variation_le {M : Type*} [PseudoEMetricSpace M]
    {p q : M} (γ : Path p q)
    (K : ℝ≥0) (hγ : LipschitzWith K γ) : eVariationOn γ univ ≤ (K : ℝ≥0∞) := by
  let f := γ ∘ projIcc 0 1 zero_le_one
  have hf : LipschitzWith K f := by
    simpa only [mul_one] using hγ.comp (LipschitzWith.projIcc (zero_le_one : (0 : ℝ) ≤ 1))
  have hI : eVariationOn f (Icc (0 : ℝ) 1) ≤ (K : ℝ≥0∞) := by
    simpa only [Function.comp_id, eVariationOn_id_Icc, sub_zero, ENNReal.ofReal_one, mul_one] using
      (hf.lipschitzOnWith.comp_eVariationOn_le (mapsTo_id (Icc (0 : ℝ) 1)))
  have hcomp := eVariationOn.comp_le_of_monotoneOn (s := Icc (0 : ℝ) 1)
    (t := univ) f (fun x : unitInterval => (x : ℝ))
    (fun _ _ _ _ h => h) (fun x _ => x.property)
  have he : (f ∘ fun x : unitInterval => (x : ℝ)) = γ := by
    funext x
    change γ (projIcc 0 1 zero_le_one (x : ℝ)) = γ x
    rw [projIcc_of_mem zero_le_one x.property]
  rw [he] at hcomp
  exact hcomp.trans hI

private theorem lipschitz_path_symm {M : Type*} [PseudoEMetricSpace M] {p q : M}
    (γ : Path p q) {K : ℝ≥0} (hγ : LipschitzWith K γ) :
    LipschitzWith K γ.symm := by
  have hrefl : LipschitzWith 1 unitInterval.symm := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    change dist (1 - (x : ℝ)) (1 - (y : ℝ)) ≤ (1 : ℝ) * dist (x : ℝ) (y : ℝ)
    rw [one_mul, Real.dist_eq, Real.dist_eq,
      show 1 - (x : ℝ) - (1 - (y : ℝ)) = (y : ℝ) - x by ring, abs_sub_comm]
  change LipschitzWith K ((⇑γ) ∘ unitInterval.symm)
  simpa only [mul_one] using hγ.comp hrefl

private theorem piece_path_variation {hex : RightAngledHexagon} (piece : Bool) (x y : Piece hex) :
    ∃ γ : Path (pieceInclusion hex piece x) (pieceInclusion hex piece y),
      eVariationOn γ univ ≤ edist x y ∧ eVariationOn γ.symm univ ≤ edist x y := by
  let g : Path x y := {
    toFun := segmentPoint hex x y
    continuous_toFun := (segmentPoint_lipschitz x y).continuous
    source' := segmentPoint_zero hex x y
    target' := segmentPoint_one hex x y }
  let iso := pieceInclusion_isometry hex piece
  let γ := g.map iso.continuous
  let K : ℝ≥0 := ⟨dist x y, dist_nonneg⟩
  have hg : LipschitzWith K g := segmentPoint_lipschitz x y
  have hγ : LipschitzWith K γ := by
    change LipschitzWith K (pieceInclusion hex piece ∘ g)
    simpa only [one_mul] using iso.lipschitzWith.comp hg
  have hK : (K : ℝ≥0∞) = edist x y := by
    rw [← ENNReal.ofReal_coe_nnreal, edist_dist] <;> rfl
  refine ⟨γ, ?_, ?_⟩
  · rw [← hK]
    exact lipschitz_path_variation_le γ K hγ
  · rw [← hK]
    exact lipschitz_path_variation_le γ.symm K (lipschitz_path_symm γ hγ)

/-- In the gluing metric any two points can be joined with no excess
variation, even when the path must cross a seam. -/
theorem exists_pants_path {hex : RightAngledHexagon} (p q : Pants hex) :
    ∃ γ : Path p q, eVariationOn γ univ ≤ edist p q ∧ eVariationOn γ.symm univ ≤ edist p q := by
  have hcross (x y : Piece hex) :
      ∃ γ : Path (left hex x) (right hex y),
        eVariationOn γ univ ≤ edist (left hex x) (right hex y) ∧
        eVariationOn γ.symm univ ≤ edist (left hex x) (right hex y) := by
    obtain ⟨z, hz⟩ := dist_across hex x y
    have hseam := seam_identified hex z.val z.property
    obtain ⟨g, hg, hgs⟩ := piece_path_variation false x z.val
    obtain ⟨h, hh, hhs⟩ := piece_path_variation true z.val y
    let h' := h.cast hseam rfl
    have he : edist x z.val + edist z.val y = edist (left hex x) (right hex y) := by
      rw [edist_dist (left hex x) (right hex y), hz, dist_comm y z.val,
        ENNReal.ofReal_add dist_nonneg dist_nonneg, edist_dist x z.val, edist_dist z.val y]
    refine ⟨g.trans h', ?_, ?_⟩
    · rw [← he]
      exact (Segments.variation_trans g h').trans (add_le_add hg hh)
    · have hrev : (g.trans h').symm = h'.symm.trans g.symm := Path.trans_symm g h'
      rw [hrev, ← he, add_comm]
      exact (Segments.variation_trans h'.symm g.symm).trans (add_le_add hhs hgs)
  have hpieces (v : Pants hex) : v ∈ range (left hex) ∪ range (right hex) := by
    rw [range_left_union_right]
    exact mem_univ v
  rcases hpieces p with ⟨x, rfl⟩ | ⟨x, rfl⟩ <;>
    rcases hpieces q with ⟨y, rfl⟩ | ⟨y, rfl⟩
  · rw [left_isometry hex x y]
    exact piece_path_variation false x y
  · exact hcross x y
  · obtain ⟨γ, hγ, hγs⟩ := hcross y x
    refine ⟨γ.symm, ?_, ?_⟩
    · rwa [edist_comm (right hex x) (left hex y)]
    · rw [Path.symm_symm, edist_comm (right hex x) (left hex y)]
      exact hγ
  · rw [right_isometry hex x y]
    exact piece_path_variation true x y

/-- It suffices to bound the distance between the chosen fixed endpoints in
the metric of one pants. Both native variation obligations then follow. -/
theorem segment_of_cosh_dist {r : Triple} {i j : Fin 3} {U : ℝ} (n m : ℤ)
    (hU : Real.cosh (dist (endpoint r i n) (endpoint r j m)) ≤ U) : Segment r i j U := by
  obtain ⟨γ, hf, hb⟩ := exists_pants_path (endpoint r i n) (endpoint r j m)
  refine ⟨n, m, γ, _, dist_nonneg, hU, ?_, ?_⟩
  · rw [← edist_dist]
    exact (len_put_map_le r false γ).trans hf
  · rw [← edist_dist]
    exact (len_put_map_le r true γ.symm).trans hb

#print axioms inclClosed_edist_le
#print axioms len_put_map_le
#print axioms exists_pants_path
#print axioms segment_of_cosh_dist

end Bolza.PaperSkeleton.BolzaFN.SegmentLength
