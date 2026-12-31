/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.CutTopologyTruncation
import Mathlib.Data.Fintype.Prod
import Mathlib.Logic.Equiv.Sum
import Mathlib.SetTheory.Cardinal.Finite

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.TorusTwoHoledCutIndexedCore

open Set Topology
open PaperSkeleton.Model PaperSkeleton.Geodesics
open PaperSkeleton.BersDraft.CutTopologyCuffCylinder (Radial center)
open PaperSkeleton.BersDraft.CutTopologyTruncation (signedRadius)
open scoped BigOperators

variable {X : Surface} {n : ℕ}

/-- Cuff labels are used only for the actual cuts that are made. Each
cuff supplies two signed banks, including when both lie on one piece. -/
structure Collars (c : Fin n → SimpleGeodesic X) where
  tube : Fin n → Set X.carrier
  chart : ∀ i, (Radial × UnitAddCircle) ≃ₜ tube i
  openTube : ∀ i, IsOpen (tube i)
  disjointTube : Pairwise (fun i j => Disjoint (tube i) (tube j))
  centerTrace : ∀ i, range (fun θ : UnitAddCircle => (chart i (center, θ)).val) =
    range (c i).path

variable {c : Fin n → SimpleGeodesic X}

def truncatedCore (A : Collars c) : Set X.carrier :=
  (⋃ i, (fun u : Radial × UnitAddCircle => (A.chart i u).val) ''
    {u | |u.1.val| < 1})ᶜ

def bank (A : Collars c) (q : Fin n × Bool) : Set X.carrier :=
  range (fun θ : UnitAddCircle => (A.chart q.1 (signedRadius q.2, θ)).val)

def boundaryCount {m : ℕ} (incident : Fin n × Bool → Fin m) (k : Fin m) : ℕ :=
  Nat.card {q : Fin n × Bool // incident q = k}

theorem boundaryCount_sum {m : ℕ} (incident : Fin n × Bool → Fin m) :
    (∑ k, boundaryCount incident k) = n * 2 := by
  classical
  simpa [boundaryCount, Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_bool] using
    Fintype.card_congr (Equiv.sigmaFiberEquiv incident)

/-- The open pieces and the corresponding compact collar truncations. -/
structure Core (A : Collars c) where
  count : ℕ
  piece : Fin count → Set X.carrier
  side : Fin count → Set X.carrier
  incident : Fin n × Bool → Fin count
  compactCover : (⋃ k, piece k) = truncatedCore A
  pieceDisjoint : Pairwise (fun k j => Disjoint (piece k) (piece j))
  pieceCompact : ∀ k, IsCompact (piece k)
  pieceConnected : ∀ k, IsConnected (piece k)
  sideOpen : ∀ k, IsOpen (side k)
  sideConnected : ∀ k, IsConnected (side k)
  sideDisjoint : Pairwise (fun k j => Disjoint (side k) (side j))
  cover : (⋃ k, side k) = (⋃ i, range (c i).path)ᶜ
  compress : ∀ k, ↥(side k) ≃ₜ ↥(interior (piece k))
  pieceBoundary : ∀ k, piece k \ interior (piece k) =
    ⋃ q : {q : Fin n × Bool // incident q = k}, bank A q.val
  sideFrontier : ∀ k, frontier (side k) =
    ⋃ q : {q : Fin n × Bool // incident q = k}, range (c q.val.1).path

end Bolza.TorusTwoHoledCutIndexedCore
