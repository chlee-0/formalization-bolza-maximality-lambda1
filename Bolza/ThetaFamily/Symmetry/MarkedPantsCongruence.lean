/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThetaFamily.Symmetry.HexagonCongruence
public import Bolza.ThetaFamily.Symmetry.MarkedArclength

@[expose] public section

namespace Bolza.ThetaFamily.Symmetry.MarkedPantsCongruence

open scoped UpperHalfPlane
open HyperbolicPolygons.Hexagon
open HyperbolicPants.Gluing HyperbolicPants.CuffPath
open PaperSkeleton.Theta (Lengths permute)
open ThetaFamily.CuffCircle
open ThetaFamily.DoubleAtlasBall (pieceInclusion)
open ThetaFamily.OrbitSurface.ConcreteAtlas (thetaHexagon)
open ThetaFamily.Symmetry.HexagonCongruence (exists_permuted_hexagon)
open ThetaFamily.Symmetry.HexagonRelabel
open ThetaFamily.Symmetry.PantsCongruence
open ThetaFamily.Symmetry.HalfTransport
open ThetaFamily.Symmetry.MarkedArclength

private theorem permute_initial_foot {H K : RightAngledHexagon} (σ : Equiv.Perm (Fin 3))
    (a : Fin 3) (backwards : Bool) (f : ℍ ≃ᵢ ℍ)
    (hRegion : ∀ z, f z ∈ HyperbolicPolygons.Area.region K ↔ z ∈ HyperbolicPolygons.Area.region H)
    (hLabel : ∀ i, cuffLabel a backwards i = σ i)
    (hVertex : ∀ j, f (H.vertex (vertexIndex a backwards j)) = K.vertex j) (i : Fin 3) :
    restrictPiece f hRegion (start H (σ i)) = if backwards then finish K i else start K i := by
  have he := hVertex (if backwards then cuffIndex i + 1 else cuffIndex i)
  rw [initial_vertexIndex, sideIndex_cuff, hLabel] at he
  apply Subtype.ext
  cases backwards
  · exact he
  · exact he

private theorem hexagon_length_permute (l : Lengths) (σ : Equiv.Perm (Fin 3)) (i : Fin 3) :
    (thetaHexagon l).length (cuffIndex (σ i)) =
      (thetaHexagon (permute l σ)).length (cuffIndex i) :=
  (HyperbolicPants.Lengths.hexagon_length l.val l.property (σ i)).trans
    (HyperbolicPants.Lengths.hexagon_length (permute l σ).val (permute l σ).property i).symm

/-- The pants congruence induced by a hexagon isometry carries cuff
`σ i` to cuff `i`, with a prescribed sign in marked arclength. The
offset records which of the two seam feet is the new origin. -/
theorem exists_marked_pants_congruence (l : Lengths) (σ : Equiv.Perm (Fin 3))
    (s : ℝ) (hs : s = 1 ∨ s = -1) :
    let H := thetaHexagon l
    let K := thetaHexagon (permute l σ)
    ∃ (flip : Bool) (f : ℍ ≃ᵢ ℍ) (E : Piece H ≃ᵢ Piece K) (e : Pants H ≃ᵢ Pants K)
      (a : Fin 3 → ℝ),
      (∀ p, (E p).val = f p.val) ∧
      (∀ b p, e (pieceInclusion H b p) = pieceInclusion K (sheet flip b) (E p)) ∧
      (∀ i, a i = 0 ∨ a i = l.val (σ i) / 2) ∧
      ∀ (i : Fin 3) (r : ℝ),
        e (cuffParam H (σ i) (r : AddCircle (period H (σ i)))) =
          cuffParam K i ((a i + s * r : ℝ) : AddCircle (period K i)) := by
  dsimp only
  let H := thetaHexagon l
  let K := thetaHexagon (permute l σ)
  obtain ⟨k, backwards, f, hlabel, hvertex, hregion, hfaces⟩ := exists_permuted_hexagon l σ
  obtain ⟨flip, hflip⟩ := exists_sheet_sign backwards s hs
  let E : Piece H ≃ᵢ Piece K := restrictPiece f hregion
  have hS : ∀ p, E p ∈ seamSet K ↔ p ∈ seamSet H :=
    map_seamSet E k backwards (fun j p => hfaces j p.val)
  let e := liftPiece E hS flip
  let a := fun i => footOffset backwards (K.length (cuffIndex i))
  have he := liftPiece_incl E hS flip
  refine ⟨flip, f, E, e, a, restrictPiece_val f hregion, he, ?_, ?_⟩
  · intro i
    have hl := HyperbolicPants.Lengths.hexagon_length (permute l σ).val (permute l σ).property i
    change K.length (cuffIndex i) = l.val (σ i) / 2 at hl
    change footOffset backwards (K.length (cuffIndex i)) = 0 ∨
      footOffset backwards (K.length (cuffIndex i)) = l.val (σ i) / 2
    cases backwards
    · exact Or.inl rfl
    · exact Or.inr hl
  · intro i r
    have hl := hexagon_length_permute l σ i
    have hside (p : Piece H) (hp : p.val ∈ H.side (cuffIndex (σ i))) :
        (E p).val ∈ K.side (cuffIndex i) := by
      have h := hfaces (cuffIndex i) p.val
      rw [sideIndex_cuff, hlabel] at h
      exact h.mpr hp
    have hstart := permute_initial_foot σ k backwards f hregion hlabel hvertex i
    have hhalf := map_half (σ i) i backwards E hl hside hstart
    simpa only [a, hflip] using
      map_cuffParam_coe (σ i) i backwards flip E e he hhalf hl r

end Bolza.ThetaFamily.Symmetry.MarkedPantsCongruence
