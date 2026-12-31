/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.MetricPants.ActualCutInputs

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.ThetaFamily.Dumbbell.RealizeCutInputs

open Set Topology PaperSkeleton.Model PaperSkeleton.Theta
open PaperSkeleton.MetricPants.ActualCollars
open PaperSkeleton.MetricPants.CutCollarLift
open PaperSkeleton.MetricPants.ActualLiftedSeamChambers
open PaperSkeleton.MetricPants.CompressedJordanWalks
open PaperSkeleton.MetricPants.PlanarCuffs
open PaperSkeleton.MetricPants.ActualCutInputs

/-- Choose the actual cut inputs using the specified collars, so the signed
end labels agree with the collars used in the incidence hypothesis. -/
theorem exists_cutInputs_with_collars {X : GenusTwo} {l : Lengths}
    (D : PantsDecomposition X l) (A : Collars D) (b : Bool) :
    ∃ I : CutInputs D b, I.A = A := by
  obtain ⟨x, hx⟩ := (D.connectedSide b).nonempty
  obtain ⟨z, hzx⟩ := projection_surjective X.val x
  have hz : X.val.projection z ∈ D.side b := hzx.symm ▸ hx
  obtain ⟨e⟩ := D.pants b
  let T (c : Adjacent A b) : InwardLift hz c := Classical.choice (inwardLift_exists hz c)
  obtain ⟨q, S, hLabels, hd, _, _⟩ := exists_signed_seam_chambers A b z hz
  have he := fun i => (hLabels i).2.2
  have hStart := fun i => (hLabels i).1
  have hEnd := fun i => (hLabels i).2.1
  obtain ⟨R, hR, s, t, hFeet, _⟩ :=
    exists_compressed_jordan_walks q T e S he hd hStart hEnd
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
    H := H }, rfl⟩

end Bolza.ThetaFamily.Dumbbell.RealizeCutInputs
