/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.MetricPants.ActualLiftedSeamChambers
public import Bolza.PaperSkeleton.MetricPants.CompressedJordanWalks
public import Bolza.PaperSkeleton.MetricPants.PlanarCuffs

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.MetricPants.ActualCutInputs

open Set Topology Model Theta
open MetricPants.ActualCollars MetricPants.EndComparison MetricPants.CutCollarLift
open MetricPants.SeamLiftData MetricPants.ProjectedSeamDisjoint MetricPants.LabelledSeamWalk
open MetricPants.SignedCuffPeriodCut MetricPants.PlanarCuffs
open MetricPants.ActualLiftedSeamChambers MetricPants.CompressedJordanWalks
open scoped UpperHalfPlane

variable {X : GenusTwo} {l : Lengths}

/-- Inputs of the actual two-hexagon construction for one side of a pants decomposition. -/
structure CutInputs (D : PantsDecomposition X l) (b : Bool) where
  A : Collars D
  z : ℍ
  hz : X.val.projection z ∈ D.side b
  q : Fin 3 ≃ Adjacent A b
  T : ∀ c : Adjacent A b, InwardLift hz c
  R : Width
  hR : R.val < A.width
  e : D.side b ≃ₜ interior pantsRegion
  S : Fin 3 → SeamLift A b z
  s : Fin 3 → ℝ
  t : Fin 3 → ℝ
  hst : ∀ i, s i < t i
  hts : ∀ i, t i < s i + 1
  hStart : ∀ i, cuffLabel hz (S i).startAxis = q i
  hEnd : ∀ i, cuffLabel hz (S i).endAxis = q (i + 1)
  hs : ∀ i, boundaryAt (T (q i)) (s i) = incoming S i
  ht : ∀ i, boundaryAt (T (q i)) (t i) = outgoing S i
  he : ∀ i, IsEmbedding (projectedSegment (S i))
  hd : Pairwise (fun i j => Disjoint (range (projectedSegment (S i)))
    (range (projectedSegment (S j))))
  f : Adjacent A b ≃ Fin 3
  H : PlanarCuffRegions T R hR e f

/-- Choose the collar, seam, period and planar data on the same side of `D`. -/
theorem exists_cutInputs (D : PantsDecomposition X l) (b : Bool) : Nonempty (CutInputs D b) := by
  obtain ⟨A⟩ := collars_exist D
  obtain ⟨x, hx⟩ := (D.connectedSide b).nonempty
  obtain ⟨z, hzx⟩ := projection_surjective X.val x
  have hz : X.val.projection z ∈ D.side b := hzx.symm ▸ hx
  obtain ⟨e⟩ := D.pants b
  let T (c : Adjacent A b) : InwardLift hz c := Classical.choice (inwardLift_exists hz c)
  obtain ⟨q, S, hLabels, hd, _, _⟩ := exists_signed_seam_chambers A b z hz
  have hStart (i : Fin 3) : cuffLabel hz (S i).startAxis = q i := (hLabels i).1
  have hEnd (i : Fin 3) : cuffLabel hz (S i).endAxis = q (i + 1) := (hLabels i).2.1
  have he (i : Fin 3) : IsEmbedding (projectedSegment (S i)) := (hLabels i).2.2
  obtain ⟨R, hR, s, t, hFeet, _⟩ := exists_compressed_jordan_walks q T e S he hd hStart hEnd
  obtain ⟨f, H⟩ := exists_planarCuffRegions T R hR e
  exact ⟨{
    A := A
    z := z
    hz := hz
    q := q
    T := T
    R := R
    hR := hR
    e := e
    S := S
    s := s
    t := t
    hst := fun i => (hFeet i).1
    hts := fun i => (hFeet i).2.1
    hStart := hStart
    hEnd := hEnd
    hs := fun i => (hFeet i).2.2.1
    ht := fun i => (hFeet i).2.2.2
    he := he
    hd := hd
    f := f
    H := H }⟩

end Bolza.PaperSkeleton.MetricPants.ActualCutInputs
