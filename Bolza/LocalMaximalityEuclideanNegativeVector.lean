/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module
public import Bolza.LocalMaximalityEuclideanNegative
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency false
namespace Bolza.LocalMaximalityEuclideanNegativeVector
open Topology MeasureTheory Filter
open ThinPartFermi ThinPartEuclideanSmoothing
open scoped ContDiff ENNReal

/-- A compact test support has a compact C1 cutoff equal to one in a neighborhood,
so the actual derivative vanishes on the original compact set. -/
theorem exists_plateau (K U : Set Plane) (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ (a : Plane → ℝ),ContDiff ℝ 1 a ∧ HasCompactSupport a ∧ tsupport a ⊆ U ∧
      ∀ p ∈ K,a p=1 ∧ fderiv ℝ a p=0 := by
  obtain ⟨O,hO,hKO,hOc⟩ := exists_isOpen_superset_and_isCompact_closure hK
  obtain ⟨B,hB,hKB,hBU⟩ := hK.exists_isOpen_closure_subset
    ((hU.inter hO).mem_nhdsSet.mpr (Set.subset_inter hKU hKO))
  have hL : IsCompact (closure B) := hOc.of_isClosed_subset isClosed_closure
    (hBU.trans (Set.inter_subset_right.trans subset_closure))
  obtain ⟨a,ha,hc,hs,h1⟩ := ThinPartEuclideanH1.compact_cutoff (closure B) U hL hU
    (hBU.trans Set.inter_subset_left)
  refine ⟨a,ha,hc,hs,?_⟩
  intro p hp
  have he : a=ᶠ[nhds p] (fun _ => (1:ℝ)) := by
    filter_upwards [hB.mem_nhds (hKB hp)] with q hq
    exact h1 q (subset_closure hq)
  refine ⟨h1 p (subset_closure (hKB hp)),?_⟩
  simpa using he.fderiv_eq

theorem negative_vector (f g1 g2 : L2)
    (hw1 : ∀ ψ : Plane → ℝ,ContDiff ℝ 1 ψ → HasCompactSupport ψ →
      (∫ x,f x*fderiv ℝ ψ x (1,0))=-(∫ x,g1 x*ψ x))
    (hw2 : ∀ ψ : Plane → ℝ,ContDiff ℝ 1 ψ → HasCompactSupport ψ →
      (∫ x,f x*fderiv ℝ ψ x (0,1))=-(∫ x,g2 x*ψ x))
    (V : Plane → Plane) (hV : ContDiff ℝ 1 V) (hc : HasCompactSupport V) :
    Integrable (fun x => min (f x) 0*ThinPartWeightedDivergence.divergence V x) volume ∧
    Integrable (fun x => (if f x<0 then g1 x else 0)*(V x).1+
      (if f x<0 then g2 x else 0)*(V x).2) volume ∧
    (∫ x,min (f x) 0*ThinPartWeightedDivergence.divergence V x)=
      -(∫ x,(if f x<0 then g1 x else 0)*(V x).1+
        (if f x<0 then g2 x else 0)*(V x).2) := by
  let ψ1 := fun x => (V x).1
  let ψ2 := fun x => (V x).2
  have h1 := (LocalMaximalityEuclideanNegative.negative_chain f g1 (1,0) hw1).2.2
    ψ1 (contDiff_fst.comp hV) (hc.comp_left (g := Prod.fst) rfl)
  have h2 := (LocalMaximalityEuclideanNegative.negative_chain f g2 (0,1) hw2).2.2
    ψ2 (contDiff_snd.comp hV) (hc.comp_left (g := Prod.snd) rfl)
  have he : (fun x => min (f x) 0*ThinPartWeightedDivergence.divergence V x)=
      (fun x => min (f x) 0*fderiv ℝ ψ1 x (1,0)+
        min (f x) 0*fderiv ℝ ψ2 x (0,1)) := by
    funext x
    unfold ThinPartWeightedDivergence.divergence
    dsimp [ψ1,ψ2]
    ring
  refine ⟨?_,h1.2.1.add h2.2.1,?_⟩
  · rw [he]
    exact h1.1.add h2.1
  · rw [he,integral_add h1.1 h2.1,integral_add h1.2.1 h2.2.1,h1.2.2,h2.2.2]
    ring
end Bolza.LocalMaximalityEuclideanNegativeVector

run_cmd do
  for n in [``Bolza.LocalMaximalityEuclideanNegativeVector.exists_plateau,
      ``Bolza.LocalMaximalityEuclideanNegativeVector.negative_vector] do
    let i ← Lean.getConstInfo n
    if i.type.hasSorry then Lean.throwError m!"{n}: recovery in type"
    if let some e := i.value? then
      if e.hasSorry then Lean.throwError m!"{n}: recovery in body"
