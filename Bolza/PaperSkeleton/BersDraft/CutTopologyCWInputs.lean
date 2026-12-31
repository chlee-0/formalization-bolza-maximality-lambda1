/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.CutTopologyCoreEuler
public import Bolza.PaperSkeleton.BersDraft.CutTopologyAnnulusExclusion
public import Bolza.PaperSkeleton.Theta
public import Mathlib.Topology.Homotopy.Contractible

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.CutTopologyCWInputs

open Set Topology Model Geodesics Theta
open CutTopologyCuffCylinder CutTopologyCutCore CutTopologyCoreEuler CutTopologyAnnulusExclusion
open scoped BigOperators

/-- A compatible relative cell count for restoring the three annular strips. -/
structure CompatibleCW {X : GenusTwo} {c : Fin 3 → SimpleGeodesic X.val}
    {A : CuffCollars c} (C : CutCore A) where
  ambient : CWComplex (univ : Set X.val.carrier)
  piece : ∀ k, CWComplex (univ : Set (C.piece k))
  ambientFinite : ∀ n, Finite (ambient.cell n)
  ambientDim : ∀ n, IsEmpty (ambient.cell (n + 3))
  pieceFinite : ∀ k n, Finite ((piece k).cell n)
  pieceDim : ∀ k n, IsEmpty ((piece k).cell (n + 3))
  extra : ℕ
  vertices : Nat.card (ambient.cell 0) = ∑ k, Nat.card ((piece k).cell 0)
  edges : Nat.card (ambient.cell 1) = (∑ k, Nat.card ((piece k).cell 1)) + extra
  faces : Nat.card (ambient.cell 2) = (∑ k, Nat.card ((piece k).cell 2)) + extra

/-- The remaining CW existence input for the actual cut pieces. -/
def CompatibleCWExistence : Prop :=
  ∀ {X : GenusTwo} {c : Fin 3 → SimpleGeodesic X.val} {A : CuffCollars c} (C : CutCore A),
    Nonempty (CompatibleCW C)

variable {X : Surface} {c : Fin 3 → SimpleGeodesic X} {A : CuffCollars c}

/-- Finite two-dimensional CW data on one actual labelled component. -/
structure PieceCW (C : CutCore A) (k : Fin C.count) where
  complex : CWComplex (univ : Set (C.piece k))
  finite : ∀ n, Finite (complex.cell n)
  dim : ∀ n, IsEmpty (complex.cell (n + 3))

def CoreGenusFormula : Prop :=
  ∀ {X : Surface} {c : Fin 3 → SimpleGeodesic X} {A : CuffCollars c}
    (C : CutCore A) (k : Fin C.count) (K : PieceCW C k),
    ∃ g : ℕ, eulerCount K.complex = 2 - 2 * (g : ℤ) - (C.boundaryCount k : ℤ)

def CoreDiskClassification : Prop :=
  ∀ {X : Surface} {c : Fin 3 → SimpleGeodesic X} {A : CuffCollars c}
    (C : CutCore A) (k : Fin C.count) (K : PieceCW C k),
    eulerCount K.complex = 1 → C.boundaryCount k = 1 → ContractibleSpace (C.piece k)

def CoreAnnulusClassification : Prop :=
  ∀ {X : Surface} {c : Fin 3 → SimpleGeodesic X} {A : CuffCollars c}
    (C : CutCore A) (k : Fin C.count) (K : PieceCW C k),
    eulerCount K.complex = 0 → C.boundaryCount k = 2 → AnnulusModel C k

def CorePantsClassification : Prop :=
  ∀ {X : Surface} {c : Fin 3 → SimpleGeodesic X} {A : CuffCollars c}
    (C : CutCore A) (k : Fin C.count) (K : PieceCW C k),
    eulerCount K.complex = -1 → C.boundaryCount k = 3 →
      Nonempty (C.interior k ≃ₜ interior pantsRegion)

namespace CompatibleCW

def component {Y : GenusTwo} {d : Fin 3 → SimpleGeodesic Y.val} {B : CuffCollars d}
    {C : CutCore B} (K : CompatibleCW C) (k : Fin C.count) : PieceCW C k :=
  ⟨K.piece k, K.pieceFinite k, K.pieceDim k⟩

/-- Cutting and restoring the annular strips leaves the Euler sum at −2. -/
theorem eulerSum {Y : GenusTwo} {d : Fin 3 → SimpleGeodesic Y.val} {B : CuffCollars d}
    {C : CutCore B} (K : CompatibleCW C) : (∑ k, eulerCount (K.component k).complex) = -2 :=
  coreEulerSum_of_compatible_counts C K.ambient K.piece K.ambientFinite K.ambientDim
    K.extra K.vertices K.edges K.faces

end CompatibleCW

end Bolza.PaperSkeleton.BersDraft.CutTopologyCWInputs
