/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.Model
public import Bolza.PaperSkeleton.Constants

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.Geodesics
open Model Constants Topology MeasureTheory
open scoped ENNReal BigOperators

/-- Actual based parametrization of a simple closed geodesic at constant speed. -/
structure SimpleGeodesic (X : Surface) where
  base : X.carrier
  path : Path base base
  length : ℝ
  positive : 0 < length
  essential : ¬path.Homotopic (Path.refl base)
  simple : Set.InjOn path {t | (t : ℝ) < 1}
  periodicExtension : ℝ → X.carrier
  periodic : Function.Periodic periodicExtension 1
  agrees : ∀ t : unitInterval, periodicExtension t = path t
  locallyGeodesic : ∀ s : ℝ, ∃ r > 0, ∀ t u : ℝ, |t - s| < r → |u - s| < r →
    @edist X.carrier (intrinsicPseudoMetric X).toEDist
        (periodicExtension t) (periodicExtension u) =
      ENNReal.ofReal (length * |t - u|)
  variation :
    @eVariationOn unitInterval inferInstance X.carrier
      (intrinsicPseudoMetric X).toUniformSpace.toTopologicalSpace
      (@PseudoEMetricSpace.toWeakPseudoEMetricSpace X.carrier (intrinsicPseudoMetric X))
      path Set.univ = ENNReal.ofReal length

theorem systole_le_length {X : Surface} (c : SimpleGeodesic X) :
    systole X ≤ ENNReal.ofReal c.length :=
  sInf_le ⟨c.base, c.path, c.essential, c.variation, ENNReal.ofReal_lt_top⟩

/-- A balanced cut consists of either one separating geodesic or three
disjoint geodesics. Both components have the whole cut as boundary. -/
structure BalancedCut (X : Surface) where
  count : ℕ
  count_eq : count = 1 ∨ count = 3
  curves : Fin count → SimpleGeodesic X
  disjoint : Pairwise (fun i j => Disjoint (Set.range (curves i).path)
    (Set.range (curves j).path))
  side : Bool → Set X.carrier
  sides_disjoint : Disjoint (side false) (side true)
  openSide : ∀ b, IsOpen (side b)
  connectedSide : ∀ b, IsConnected (side b)
  complement : side false ∪ side true = (⋃ i, Set.range (curves i).path)ᶜ
  boundsEachSide : ∀ b, frontier (side b) = ⋃ i, Set.range (curves i).path
  halfArea : ∀ b, (Model.volume X).real (side b) = 2 * Real.pi

def BalancedCut.total {X : Surface} (c : BalancedCut X) : ℝ :=
  ∑ i, (c.curves i).length

/-- The balanced-cut estimate for the thin parts. -/
def ThinParts : Prop :=
  ∀ (X : GenusTwo) (c : BalancedCut X.val), c.total ≤ cutLength →
    lambda1 X.val ≤ cutBound

end Bolza.PaperSkeleton.Geodesics
