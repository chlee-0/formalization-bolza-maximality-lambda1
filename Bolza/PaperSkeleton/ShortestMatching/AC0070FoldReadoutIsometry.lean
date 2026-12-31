/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.ShortestMatching.MarkedIntegerTwists
import Bolza.ThetaFamily.Symmetry.SignedCharts
import Bolza.ThetaFamily.Symmetry.DoubleDescent
import Bolza.ThetaFamily.Symmetry.MarkedPantsCongruence
import Bolza.ThetaFamily.Symmetry.SignedFolds
import Mathlib.Tactic.FieldSimp

/-! Marked signed permutations of the physical closed double. The same
pants map acts on both copies, so it preserves the copy-exchange marking. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Bolza.PaperSkeleton.ShortestMatching.AC0070FoldReadoutIsometry

open Set Model Theta
open BersDraft.HyperellipticQuotientThetaSwapModel
open HyperbolicPants.Gluing
open ThetaFamily.CuffCircle ThetaFamily.Double ThetaFamily.DoubleSwap
open ThetaFamily.DoubleDecomposition.CuffCurve (closedDoubleCuff closedDoubleCuff_range)
open ThetaFamily.DoubleDecomposition.SewnSides (sewnCuff)
open ThetaFamily.OrbitSurface.ClosedDouble
open ThetaFamily.OrbitSurface.ConcreteAtlas
open ThetaFamily.OrbitSurface.DoubleIntrinsic
open ThetaFamily.Symmetry.ChainTransfer (chainDist_eq)
open ThetaFamily.Symmetry.ClosedDoubleFamily (closedDoubleFamily)
open ThetaFamily.Symmetry.DoubleDescent (descend descend_incl)
open ThetaFamily.Symmetry.MarkedPantsCongruence (exists_marked_pants_congruence)
open ThetaFamily.Symmetry.SignedCharts (locallyChartIsometric_of_pieces)
open ThetaFamily.Symmetry.SignedFolds

abbrev SurfaceIso (X Y : GenusTwo) :=
  @IsometryEquiv X.val.carrier Y.val.carrier
    (intrinsicPseudoMetric X.val) (intrinsicPseudoMetric Y.val)

abbrev isoEquiv {X Y : GenusTwo} (E : SurfaceIso X Y) : X.val.carrier ≃ Y.val.carrier :=
  @IsometryEquiv.toEquiv _ _ (intrinsicPseudoMetric X.val) (intrinsicPseudoMetric Y.val) E

private theorem sewn_image (l : Lengths) (t : Triple) (σ : Equiv.Perm (Fin 3))
    (s : ℝ) (hs : s ≠ 0) (a : Triple)
    (e : Pants (thetaHexagon l) ≃ₜ Pants (thetaHexagon (permute l σ)))
    (he : ∀ (i : Fin 3) (r : ℝ),
      e (cuffParam (thetaHexagon l) (σ i) (r : AddCircle (period (thetaHexagon l) (σ i)))) =
        cuffParam (thetaHexagon (permute l σ)) i
          ((a i + s * r : ℝ) : AddCircle (period (thetaHexagon (permute l σ)) i)))
    (F : Double (thetaHexagon l) t ≃ₜ Double (thetaHexagon (permute l σ)) (fun i => s * t (σ i)))
    (hF : ∀ b p, F (incl (thetaHexagon l) t b p) =
      incl (thetaHexagon (permute l σ)) (fun i => s * t (σ i)) b (e p))
    (i : Fin 3) :
    F '' sewnCuff (thetaHexagon l) t (σ i) =
      sewnCuff (thetaHexagon (permute l σ)) (fun i => s * t (σ i)) i := by
  ext y
  constructor
  · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
    obtain ⟨r, rfl⟩ := QuotientAddGroup.mk_surjective x
    exact ⟨((a i + s * r : ℝ) : AddCircle (period (thetaHexagon (permute l σ)) i)),
      by simp only [Function.comp_apply, hF, he]⟩
  · rintro ⟨x, rfl⟩
    obtain ⟨r, rfl⟩ := QuotientAddGroup.mk_surjective x
    let q := (r - a i) / s
    have hq : a i + s * q = r := by
      dsimp [q]
      field_simp [hs] <;> ring
    exact ⟨_, ⟨(q : AddCircle (period (thetaHexagon l) (σ i))), rfl⟩,
      by simp only [Function.comp_apply, hF, he, hq]⟩

/-- The signed FN symmetry intertwines the deck maps and matches cuff
`σ i` with cuff `i`. -/
theorem exists_marked_signed_permutation (l : Lengths) (t : Triple)
    (σ : Equiv.Perm (Fin 3)) (s : ℝ) (hs : s = 1 ∨ s = -1) :
    let m := permute l σ
    let u : Triple := fun i => s * t (σ i)
    ∃ E : SurfaceIso (closedDoubleFamily l t) (closedDoubleFamily m u),
      (∀ x, isoEquiv E ((thetaHyperelliptic l t).ι x) =
        (thetaHyperelliptic m u).ι (isoEquiv E x)) ∧
      ∀ i, (isoEquiv E) '' range (closedDoubleCuff l t (σ i)).path =
        range (closedDoubleCuff m u i).path := by
  let m := permute l σ
  let H := thetaHexagon l
  let K := thetaHexagon m
  let u : Triple := fun i => s * t (σ i)
  obtain ⟨flip, f, E, e, a, hE, hp, ha, he⟩ := exists_marked_pants_congruence l σ s hs
  have ha' (i : Fin 3) : a i = 0 ∨ a i = period K i / 2 := by
    have hperiod : period K i = m.val i := period_eq m.val m.property i
    rw [hperiod]
    exact ha i
  have hne : s ≠ 0 := by
    rcases hs with rfl | rfl <;> norm_num
  let e₀ := e.toHomeomorph
  have he₀ (i : Fin 3) (r : ℝ) :
      e₀ (cuffParam H (σ i) (r : AddCircle (period H (σ i)))) =
        cuffParam K i ((a i + s * r : ℝ) : AddCircle (period K i)) := he i r
  let hf := respects_folds e₀ σ t s a ha' he₀
  let hi := symm_respects_folds e₀ σ t s a hne ha' he₀
  let F : Double H t ≃ₜ Double K u := descend e₀ hf hi
  have hF (b : Bool) (p : Pants H) : F (incl H t b p) = incl K u b (e₀ p) :=
    descend_incl e₀ hf hi b p
  have hmetric := locallyChartIsometric_of_pieces F flip f E hE
    (fun b c p => (hF b _).trans (congrArg (incl K u b) (hp c p)))
  let A := closedDoubleHomeomorph l t
  let B := closedDoubleHomeomorph m u
  let G := A.trans (F.trans B.symm)
  have hB (x : (closedDoubleSurface l t).carrier) : B (G x) = F (A x) :=
    B.apply_symm_apply _
  let I : SurfaceIso (closedDoubleFamily l t) (closedDoubleFamily m u) :=
    @IsometryEquiv.mk _ _ (intrinsicPseudoMetric (closedDoubleSurface l t))
      (intrinsicPseudoMetric (closedDoubleSurface m u)) G.toEquiv (fun x y => by
        change @edist _ (intrinsicPseudoMetric (closedDoubleSurface m u)).toEDist (G x) (G y) =
          @edist _ (intrinsicPseudoMetric (closedDoubleSurface l t)).toEDist x y
        rw [closedDouble_intrinsic_eq m u, closedDouble_intrinsic_eq l t, hB, hB,
          chainDist_eq F hmetric])
  refine ⟨I, ?_, ?_⟩
  · intro x
    change G (thetaSwap l t x) = thetaSwap m u (G x)
    apply B.injective
    rw [hB, thetaSwap_conj, thetaSwap_conj, hB]
    obtain ⟨⟨b, p⟩, hb⟩ := (proj_quotient H t).surjective (A x)
    rw [← hb]
    change F (swap H t (incl H t b p)) = swap K u (F (incl H t b p))
    rw [swap_incl, hF, hF, swap_incl]
  · intro i
    have hsewn := sewn_image l t σ s hne a e₀ he₀ F hF i
    have hmem (x : (closedDoubleSurface l t).carrier) :
        x ∈ range (closedDoubleCuff l t (σ i)).path ↔
          G x ∈ range (closedDoubleCuff m u i).path := by
      rw [closedDoubleCuff_range, closedDoubleCuff_range]
      change A x ∈ sewnCuff H t (σ i) ↔ B (G x) ∈ sewnCuff K u i
      rw [hB, ← hsewn]
      exact F.injective.mem_set_image.symm
    change G '' range (closedDoubleCuff l t (σ i)).path = range (closedDoubleCuff m u i).path
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact (hmem x).mp hx
    · intro hy
      obtain ⟨x, rfl⟩ := G.surjective y
      exact ⟨x, (hmem x).mpr hy, rfl⟩

end Bolza.PaperSkeleton.ShortestMatching.AC0070FoldReadoutIsometry
