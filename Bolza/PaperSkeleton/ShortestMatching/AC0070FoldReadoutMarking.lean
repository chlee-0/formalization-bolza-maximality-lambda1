/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.ShortestMatching.AC0070FoldReadoutIsometry
import Bolza.PaperSkeleton.ShortestMatching.MatchedPants
import Bolza.PaperSkeleton.ShortestMatching.CenteredMarkedDouble
import Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientThetaModelCuffs
import Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientSphereTransport
import Batteries.Tactic.OpenPrivate

/-! Transport one marked shortest double. The involution, cover square,
lifted cuffs and quotient slits are carried by the same isometry. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Bolza.PaperSkeleton.ShortestMatching.AC0070FoldReadoutMarking

open Set Topology Model Theta
open BersDraft.Hyperelliptic BersDraft.HyperellipticQuotientBasic
open BersDraft.HyperellipticQuotientThetaSwapModel (thetaHyperelliptic)
open BersDraft.HyperellipticQuotientThetaModelCuffs (thetaHyperelliptic_cuffs)
open ThetaFamily.CuffCircle (period)
open ThetaFamily.OrbitSurface.ConcreteAtlas (thetaHexagon)
open HyperbolicPants.Gluing (cuffIndex)
open private exists_space_of_conj from Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientSphereTransport
open ThetaFamily.DoubleDecomposition.CuffCurve (closedDoubleCuff)
open ThetaFamily.Symmetry.ClosedDoubleFamily (closedDoubleFamily)
open AC0070FoldReadoutIsometry (SurfaceIso isoEquiv exists_marked_signed_permutation)
open MatchedPants (Slits slitLengths)

variable {X : GenusTwo} {h : Hyperelliptic X}
  {ends : Fin 3 × Fin 2 ≃ ↥(fixedPoints h)} {slits : Slits h ends}

/-- The target FN model retains the labelled traces of the given slit matching. -/
structure Marking (slits : Slits h ends) (t : Triple) where
  iso : SurfaceIso X (closedDoubleFamily (slitLengths slits) t)
  quotient : Space h ≃ₜ Space (thetaHyperelliptic (slitLengths slits) t)
  conjugates : ∀ x, isoEquiv iso (h.ι x) =
    (thetaHyperelliptic (slitLengths slits) t).ι (isoEquiv iso x)
  square : ∀ x, quotient (project h x) =
    project (thetaHyperelliptic (slitLengths slits) t) (isoEquiv iso x)
  cuff : ∀ i, isoEquiv iso '' (project h ⁻¹' range (slits i).path) =
    range (closedDoubleCuff (slitLengths slits) t i).path
  trace : ∀ i, quotient '' range (slits i).path =
    project (thetaHyperelliptic (slitLengths slits) t) ''
      range (closedDoubleCuff (slitLengths slits) t i).path

private theorem mem_cuff_of_project {l : Lengths} {t : Triple} {i : Fin 3}
    {x : (closedDoubleFamily l t).val.carrier}
    (hx : project (thetaHyperelliptic l t) x ∈
      project (thetaHyperelliptic l t) '' range (closedDoubleCuff l t i).path) :
    x ∈ range (closedDoubleCuff l t i).path := by
  obtain ⟨y, hy, hproj⟩ := hx
  rcases (project_eq (thetaHyperelliptic l t) y x).mp hproj with rfl | rfl
  · exact hy
  · rw [← (thetaHyperelliptic_cuffs l t).1 i]
    exact mem_image_of_mem _ hy

private theorem cuff_of_trace {u : Triple}
    (G : SurfaceIso X (closedDoubleFamily (slitLengths slits) u))
    (S : Space h ≃ₜ Space (thetaHyperelliptic (slitLengths slits) u))
    (hS : ∀ x, S (project h x) =
      project (thetaHyperelliptic (slitLengths slits) u) (isoEquiv G x))
    (i : Fin 3)
    (hi : S '' range (slits i).path =
      project (thetaHyperelliptic (slitLengths slits) u) ''
        range (closedDoubleCuff (slitLengths slits) u i).path) :
    isoEquiv G '' (project h ⁻¹' range (slits i).path) =
      range (closedDoubleCuff (slitLengths slits) u i).path := by
  ext y
  obtain ⟨x, rfl⟩ := (isoEquiv G).surjective y
  rw [(isoEquiv G).injective.mem_set_image]
  change project h x ∈ range (slits i).path ↔
    isoEquiv G x ∈ range (closedDoubleCuff (slitLengths slits) u i).path
  constructor
  · intro hx
    apply mem_cuff_of_project
    rw [← hS, ← hi]
    exact mem_image_of_mem _ hx
  · intro hx
    have hmem : S (project h x) ∈ S '' range (slits i).path := by
      rw [hi, hS]
      exact mem_image_of_mem _ hx
    exact S.injective.mem_set_image.mp hmem

private theorem transport {t u : Triple} (M : Marking slits t)
    (F : SurfaceIso (closedDoubleFamily (slitLengths slits) t)
        (closedDoubleFamily (slitLengths slits) u))
    (R : Space (thetaHyperelliptic (slitLengths slits) t) ≃ₜ
        Space (thetaHyperelliptic (slitLengths slits) u))
    (hF : ∀ x, isoEquiv F ((thetaHyperelliptic (slitLengths slits) t).ι x) =
      (thetaHyperelliptic (slitLengths slits) u).ι (isoEquiv F x))
    (hR : ∀ x, R (project (thetaHyperelliptic (slitLengths slits) t) x) =
      project (thetaHyperelliptic (slitLengths slits) u) (isoEquiv F x))
    (hc : ∀ i, R '' (project (thetaHyperelliptic (slitLengths slits) t) ''
      range (closedDoubleCuff (slitLengths slits) t i).path) =
      project (thetaHyperelliptic (slitLengths slits) u) ''
        range (closedDoubleCuff (slitLengths slits) u i).path) :
    Nonempty (Marking slits u) := by
  let l := slitLengths slits
  let G : SurfaceIso X (closedDoubleFamily l u) :=
    @IsometryEquiv.trans _ _ _ (intrinsicPseudoMetric X.val)
      (intrinsicPseudoMetric (closedDoubleFamily l t).val)
      (intrinsicPseudoMetric (closedDoubleFamily l u).val) M.iso F
  have hG (x : X.val.carrier) : isoEquiv G x = isoEquiv F (isoEquiv M.iso x) := rfl
  let S := M.quotient.trans R
  have hS (x : X.val.carrier) : S (project h x) =
      project (thetaHyperelliptic l u) (isoEquiv G x) := by
    change R (M.quotient (project h x)) = _
    rw [M.square, hR, hG]
  have htrace (i : Fin 3) : S '' range (slits i).path =
      project (thetaHyperelliptic l u) '' range (closedDoubleCuff l u i).path := by
    change (fun x => R (M.quotient x)) '' range (slits i).path = _
    rw [← image_image, M.trace]
    exact hc i
  refine ⟨⟨G, S, ?_, hS, fun i => cuff_of_trace G S hS i (htrace i), htrace⟩⟩
  intro x
  rw [hG, hG, M.conjugates, hF]

/-- The accepted period transport supplies the same representative for the
centered native marking and the developed seam costs. -/
theorem Marking.exists_centered {t : Triple} (M : Marking slits t) :
    let l := slitLengths slits
    ∃ r : Triple,
      (∀ i, ((2 * r i : ℝ) : AddCircle (period (thetaHexagon l) i)) =
        (t i : AddCircle (period (thetaHexagon l) i))) ∧
      (∀ i, |r i| ≤ (thetaHexagon l).length (cuffIndex i) / 2) ∧
      Nonempty (Marking slits (fun i => 2 * r i)) := by
  obtain ⟨r, ht, hcap, F, R, hF, hR, hc⟩ :=
    CenteredMarkedDouble.exists_centered_marked_double (slitLengths slits) t
  exact ⟨r, ht, hcap, transport M F R hF hR hc⟩

theorem Marking.mirror {t : Triple} (M : Marking slits t) :
    Nonempty (Marking slits (fun i => -t i)) := by
  let l := slitLengths slits
  have ht : (fun i : Fin 3 => -t i) = (fun i => (-1 : ℝ) * t i) := by
    funext i
    rw [neg_one_mul]
  rw [ht]
  obtain ⟨F, hF, hc⟩ := exists_marked_signed_permutation l t (Equiv.refl _) (-1) (Or.inr rfl)
  let u : Triple := fun i => (-1 : ℝ) * t i
  let f : (closedDoubleFamily l t).val.carrier ≃ₜ (closedDoubleFamily l u).val.carrier :=
    @IsometryEquiv.toHomeomorph _ _ (intrinsicPseudoMetric (closedDoubleFamily l t).val)
      (intrinsicPseudoMetric (closedDoubleFamily l u).val) F
  obtain ⟨R, hR⟩ := exists_space_of_conj (thetaHyperelliptic l t) (thetaHyperelliptic l u) f hF
  refine transport M F R hF hR (fun i => ?_)
  have hci : isoEquiv F '' range (closedDoubleCuff l t i).path =
      range (closedDoubleCuff l u i).path := hc i
  rw [image_image]
  change (fun x => R (project (thetaHyperelliptic l t) x)) '' range (closedDoubleCuff l t i).path = _
  rw [show (fun x => R (project (thetaHyperelliptic l t) x)) =
      (fun x => project (thetaHyperelliptic l u) (isoEquiv F x)) from funext hR,
    ← image_image]
  exact congrArg (image (project (thetaHyperelliptic l u))) hci

end Bolza.PaperSkeleton.ShortestMatching.AC0070FoldReadoutMarking
