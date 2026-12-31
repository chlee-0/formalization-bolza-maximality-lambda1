/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.TorusTwoHoledGeomMinimum
public import Bolza.PaperSkeleton.BersDraft.CutTopologyCoreEuler
public import Bolza.PaperSkeleton.BersDraft.CutTopologyTruncation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Logic.Equiv.Sum
import Mathlib.SetTheory.Cardinal.Finite

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.TorusTwoHoledCutPieces

open Set Topology
open PaperSkeleton.Model PaperSkeleton.Geodesics
open PaperSkeleton.BersDraft.CutTopologyCuffCylinder (Radial center)
open PaperSkeleton.BersDraft.CutTopologyTruncation (signedRadius)
open PaperSkeleton.BersDraft.CutTopologyCoreEuler (eulerCount)
open TorusTwoHoledGeomMinimum
open scoped BigOperators

variable {S : GenusTwo}

def trace (c₀ α : SimpleGeodesic S.val) : Fin 2 → Set S.val.carrier :=
  ![range c₀.path, range α.path]

/-- Two collars with the original closed geodesics as their centers. -/
structure TwoCollars (c₀ α : SimpleGeodesic S.val) where
  tube : Fin 2 → Set S.val.carrier
  chart : ∀ i, (Radial × UnitAddCircle) ≃ₜ tube i
  openTube : ∀ i, IsOpen (tube i)
  disjointTube : Pairwise (fun i j => Disjoint (tube i) (tube j))
  centerTrace : ∀ i, range (fun θ : UnitAddCircle => (chart i (center, θ)).val) = trace c₀ α i

variable {c₀ α : SimpleGeodesic S.val}

def core (A : TwoCollars c₀ α) : Set S.val.carrier :=
  (⋃ i, (fun u : Radial × UnitAddCircle => (A.chart i u).val) ''
    {u | |u.1.val| < 1})ᶜ

def bank (A : TwoCollars c₀ α) (q : Fin 2 × Bool) : Set S.val.carrier :=
  range (fun θ : UnitAddCircle => (A.chart q.1 (signedRadius q.2, θ)).val)

def boundaryCount {n : ℕ} (incident : Fin 2 × Bool → Fin n) (k : Fin n) : ℕ :=
  Nat.card {q : Fin 2 × Bool // incident q = k}

/-- The four signed banks count once each. -/
theorem boundaryCount_sum {n : ℕ} (incident : Fin 2 × Bool → Fin n) :
    (∑ k, boundaryCount incident k) = 4 := by
  classical
  simpa [boundaryCount, Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_bool] using
    Fintype.card_congr (Equiv.sigmaFiberEquiv incident)

/-- Open components and their compact collar truncations, with the Euler
data used in the double-cut argument. -/
structure EulerPieces (c₀ α : SimpleGeodesic S.val) where
  collars : TwoCollars c₀ α
  count : ℕ
  piece : Fin count → Set S.val.carrier
  side : Fin count → Set S.val.carrier
  incident : Fin 2 × Bool → Fin count
  compactCover : (⋃ k, piece k) = core collars
  pieceDisjoint : Pairwise (fun k j => Disjoint (piece k) (piece j))
  pieceCompact : ∀ k, IsCompact (piece k)
  pieceConnected : ∀ k, IsConnected (piece k)
  sideOpen : ∀ k, IsOpen (side k)
  sideConnected : ∀ k, IsConnected (side k)
  sideDisjoint : Pairwise (fun k j => Disjoint (side k) (side j))
  cover : (⋃ k, side k) = (range c₀.path ∪ range α.path)ᶜ
  compress : ∀ k, ↥(side k) ≃ₜ ↥(interior (piece k))
  pieceBoundary : ∀ k, piece k \ interior (piece k) =
    ⋃ q : {q : Fin 2 × Bool // incident q = k}, bank collars q.val
  sideFrontier : ∀ k, frontier (side k) =
    ⋃ q : {q : Fin 2 × Bool // incident q = k}, trace c₀ α q.val.1
  cw : ∀ k, CWComplex (univ : Set (piece k))
  finiteCells : ∀ k n, Finite ((cw k).cell n)
  dimension : ∀ k n, IsEmpty ((cw k).cell (n + 3))
  genus : Fin count → ℕ
  eulerSum : (∑ k, eulerCount (cw k)) = -2
  eulerFormula : ∀ k, eulerCount (cw k) =
    2 - 2 * (genus k : ℤ) - (boundaryCount incident k : ℤ)
  eulerNegative : ∀ k, eulerCount (cw k) < 0
  boundaryPositive : ∀ k, 0 < boundaryCount incident k

/-- The two-cuff version of the cut-core and compatible Euler inputs.
This supplies the pieces, with no assertion on how many there are. -/
def TwoCutEulerData : Prop :=
  ∀ (S : GenusTwo) (c₀ α : SimpleGeodesic S.val),
    α ∈ alphaFamily c₀ → Nonempty (EulerPieces c₀ α)

end Bolza.TorusTwoHoledCutPieces
