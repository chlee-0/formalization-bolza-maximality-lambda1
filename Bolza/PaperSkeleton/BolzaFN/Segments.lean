/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BolzaFN.Identification
public import Bolza.ThetaFamily.DoubleTopology
import Mathlib.Topology.EMetricSpace.BoundedVariation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! A smaller model target for the systolic route. Only one path inside
one equilateral pair of pants has to be constructed for each test.
Its two images use the actual native distances of the closed double. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BolzaFN.Segments

open Set Topology
open scoped ENNReal
open Model (Surface intrinsicPseudoMetric)
open Theta (Triple)
open Reference (BolzaWitness)
open HyperbolicPants.Gluing (Pants)
open ThetaFamily.CuffCircle (period period_eq cuffParam)
open ThetaFamily.Double (incl paired glue_eq)
open ThetaFamily.DoubleTopology (incl_continuous)
open ThetaFamily.Fold (fold fold_add_period fold_coe)
open ThetaFamily.OrbitSurface.ConcreteAtlas (thetaHexagon)
open ThetaFamily.OrbitSurface.ClosedDouble (closedDoubleHomeomorph)
open ThetaFamily.Symmetry.ClosedDoubleFamily (closedDoubleFamily)
open ThetaFamily.DoubleDecomposition.SewnSides (closure_sewnSide incl_cuff_mem sewnCuff)
open ThetaFamily.DoubleDecomposition.CuffCurve (closedDoubleCuff closedDoubleCuff_range)
open ThetaFamily.DoubleDecomposition.ThetaDecomposition
  (closedDoubleBalancedCut closedDoubleSide)

theorem variation_trans {M : Type*} [PseudoEMetricSpace M] {z w v : M}
    (p : Path z w) (q : Path w v) :
    eVariationOn (p.trans q) univ ≤ eVariationOn p univ + eVariationOn q univ := by
  let m : unitInterval := ⟨1/2, by constructor <;> norm_num⟩
  have h := eVariationOn.union (p.trans q) (isGreatest_Iic (a := m)) (isLeast_Ici (a := m))
  rw [Iic_union_Ici] at h
  rw [h]
  apply add_le_add
  · let φ : unitInterval → unitInterval := fun t => projIcc 0 1 zero_le_one (2 * (t : ℝ))
    have he : EqOn (p.trans q) (p ∘ φ) (Iic m) := by
      intro t ht
      exact ((p.trans q).extend_extends' t).symm.trans
        (p.extend_trans_of_le_half q (t := (t : ℝ)) ht)
    rw [eVariationOn.congr he]
    apply eVariationOn.comp_le_of_monotoneOn p φ
    · intro b _ c _ hbc
      exact monotone_projIcc zero_le_one
        (mul_le_mul_of_nonneg_left (show (b : ℝ) ≤ (c : ℝ) from hbc) (by norm_num))
    · exact fun _ _ => mem_univ _
  · let φ : unitInterval → unitInterval := fun t => projIcc 0 1 zero_le_one (2 * (t : ℝ) - 1)
    have he : EqOn (p.trans q) (q ∘ φ) (Ici m) := by
      intro t ht
      exact ((p.trans q).extend_extends' t).symm.trans
        (p.extend_trans_of_half_le q (t := (t : ℝ)) ht)
    rw [eVariationOn.congr he]
    apply eVariationOn.comp_le_of_monotoneOn q φ
    · intro b _ c _ hbc
      exact monotone_projIcc zero_le_one (sub_le_sub
        (mul_le_mul_of_nonneg_left (show (b : ℝ) ≤ (c : ℝ) from hbc) (by norm_num)) le_rfl)
    · exact fun _ _ => mem_univ _

/-- Variation for non-closed native paths. -/
def len (Y : Surface) {z w : Y.carrier} (p : Path z w) : ℝ≥0∞ :=
  let d := intrinsicPseudoMetric Y
  @eVariationOn unitInterval inferInstance Y.carrier d.toUniformSpace.toTopologicalSpace
    (@PseudoEMetricSpace.toWeakPseudoEMetricSpace Y.carrier d) p univ

theorem round_trip {Y : Surface} {z w : Y.carrier} (p : Path z w) (q : Path w z)
    {d : ℝ} (hd : 0 ≤ d)
    (hp : len Y p ≤ ENNReal.ofReal d) (hq : len Y q ≤ ENNReal.ofReal d) :
    ClosedGeodesics.variation Y (p.trans q) ≤ ENNReal.ofReal (2 * d) := by
  letI : PseudoEMetricSpace Y.carrier := intrinsicPseudoMetric Y
  rw [two_mul, ENNReal.ofReal_add hd hd]
  exact (variation_trans p q).trans (add_le_add hp hq)

abbrev H := thetaHexagon lengths
abbrev Y (r : Triple) := (closedDoubleFamily lengths (twice r)).val

def put (r : Triple) (b : Bool) : Pants H → (Y r).carrier :=
  (closedDoubleHomeomorph lengths (twice r)).symm ∘ incl H (twice r) b

theorem put_cont (r : Triple) (b : Bool) : Continuous (put r b) :=
  (closedDoubleHomeomorph lengths (twice r)).symm.continuous.comp (incl_continuous _ _ _)

theorem put_mem (r : Triple) (b : Bool) (z : Pants H) :
    put r b z ∈ closure ((closedDoubleBalancedCut lengths (twice r)).side b) := by
  change put r b z ∈ closure (closedDoubleSide lengths (twice r) b)
  rw [closedDoubleSide, ← (closedDoubleHomeomorph lengths (twice r)).preimage_closure,
    closure_sewnSide]
  exact ⟨z, ((closedDoubleHomeomorph lengths (twice r)).apply_symm_apply _).symm⟩

/-- rᵢ + n a selects an endpoint with either choice of the seam foot. -/
def endpoint (r : Triple) (i : Fin 3) (n : ℤ) : Pants H :=
  cuffParam H i ((r i + (n : ℝ) * a : ℝ) : AddCircle (period H i))

theorem identified (r : Triple) (i : Fin 3) (n : ℤ) :
    put r false (endpoint r i n) = put r true (endpoint r i n) := by
  let u := r i + (n : ℝ) * a
  have hp : period H i = 2 * a := period_eq lengths.val lengths.property i
  have hfix : fold (period H i) (twice r i) (u : AddCircle (period H i)) = u := by
    have he : u + u = twice r i + (n : ℝ) * period H i := by
      rw [hp]
      dsimp only [u, twice]
      ring
    have hh : fold (period H i) (u + u) = fold (period H i) (twice r i) := by
      rw [he, fold_add_period]
    rw [← hh, fold_coe, add_sub_cancel_right]
  have hg := glue_eq H (twice r) i (u : AddCircle (period H i))
  rw [paired, hfix] at hg
  exact congrArg (closedDoubleHomeomorph lengths (twice r)).symm hg

theorem endpoint_mem (r : Triple) (i : Fin 3) (n : ℤ) :
    put r false (endpoint r i n) ∈ cuffTraceSet (closedDoubleBalancedCut lengths (twice r)) i := by
  change _ ∈ range (closedDoubleCuff lengths (twice r) i).path
  rw [closedDoubleCuff_range]
  let e := closedDoubleHomeomorph lengths (twice r)
  change e (e.symm (incl H (twice r) false (endpoint r i n))) ∈ sewnCuff H (twice r) i
  rw [e.apply_symm_apply]
  exact incl_cuff_mem _ _ _ _ _

/-- Both copies of the same path. The two occurrences of n and m
are shared even when a segment meets another seam. -/
def Segment (r : Triple) (i j : Fin 3) (U : ℝ) : Prop :=
  ∃ (n m : ℤ) (p : Path (endpoint r i n) (endpoint r j m)) (d : ℝ),
    0 ≤ d ∧ Real.cosh d ≤ U ∧
    len (Y r) (p.map (put_cont r false)) ≤ ENNReal.ofReal d ∧
    len (Y r) (p.symm.map (put_cont r true)) ≤ ENNReal.ofReal d

theorem arcs_of_segment {r : Triple} {i j : Fin 3} {U : ℝ} (h : Segment r i j U) :
    Arcs (closedDoubleBalancedCut lengths (twice r)) i j U := by
  obtain ⟨n, m, g, d, hd, hu, hf, ht⟩ := h
  let p := g.map (put_cont r false)
  let q := (g.symm.map (put_cont r true)).cast (identified r j m) (identified r i n)
  refine ⟨_, endpoint_mem r i n, _, endpoint_mem r j m, p, q, d, ?_, ?_, hd,
    round_trip (Y := Y r) p q hd hf ht, hu⟩
  · rintro _ ⟨t, rfl⟩
    exact put_mem r false (g t)
  · rintro _ ⟨t, rfl⟩
    exact put_mem r true (g.symm t)

/-- Remaining target in the equilateral model alone. -/
def DevelopSegments : Prop :=
  ∀ r : Triple, Centered r → ∀ i j : Fin 3, i ≠ j → ∀ k, Shift (r j) k →
    Segment r i j (F (r i) (r j + k))

theorem modelArcs (h : DevelopSegments) : AllModelArcs := by
  intro r hr i j hij k hk
  exact arcs_of_segment (h r hr i j hij k hk)

theorem of_segments {B : BolzaWitness} (hc : EqualCuffs B) (h : DevelopSegments) :
    C7 B := of_equal_cuffs hc (modelArcs h)

end Bolza.PaperSkeleton.BolzaFN.Segments
