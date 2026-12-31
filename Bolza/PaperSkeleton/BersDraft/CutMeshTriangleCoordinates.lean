/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThinPartTriangleSquare
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.CutMeshTriangleCoordinates

open Set Topology
open ThinPartFermi (Plane)
open ThinPartNativeHalfspaces ThinPartFanTriangles ThinPartTriangleSquare
open scoped UpperHalfPlane

/-- Affine coordinates of a triangle, with the first vertex carrying the
remaining weight \(1-t_1-t_2\). -/
def faceAffine (z p q : ℍ) (t : Plane) : Plane :=
  (1 - t.1 - t.2) • coordinates z + t.1 • coordinates p + t.2 • coordinates q

def faceWeights (z p q : ℍ) (r : Plane) : Plane :=
  let A := coordinates p - coordinates z
  let B := coordinates q - coordinates z
  let U := r - coordinates z
  ((U.1 * B.2 - U.2 * B.1) / determinant z p q,
    (A.1 * U.2 - A.2 * U.1) / determinant z p q)

theorem faceWeights_affine (z p q : ℍ) (hd : determinant z p q ≠ 0) (t : Plane) :
    faceWeights z p q (faceAffine z p q t) = t := by
  apply Prod.ext <;>
    simp only [faceWeights, faceAffine, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add,
      Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;>
    apply (div_eq_iff hd).mpr <;> unfold determinant <;> ring

theorem faceAffine_weights (z p q : ℍ) (hd : determinant z p q ≠ 0) (r : Plane) :
    faceAffine z p q (faceWeights z p q r) = r := by
  apply Prod.ext <;>
    simp only [faceWeights, faceAffine, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add,
      Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;>
    field_simp [hd] <;> unfold determinant <;> ring

theorem continuous_faceAffine (z p q : ℍ) : Continuous (faceAffine z p q) :=
  ((((continuous_const.sub continuous_fst).sub continuous_snd).smul continuous_const).add
    (continuous_fst.smul continuous_const)).add (continuous_snd.smul continuous_const)

theorem continuous_faceWeights (z p q : ℍ) : Continuous (faceWeights z p q) := by
  let d (r : Plane) := r - coordinates z
  have hd : Continuous d := continuous_id.sub continuous_const
  exact (((hd.fst.mul continuous_const).sub (hd.snd.mul continuous_const)).div_const _).prodMk
    (((continuous_const.mul hd.snd).sub (continuous_const.mul hd.fst)).div_const _)

def faceCoordinateHomeomorph (z p q : ℍ) (hd : determinant z p q ≠ 0) : Plane ≃ₜ Plane where
  toFun := faceAffine z p q
  invFun := faceWeights z p q
  left_inv := faceWeights_affine z p q hd
  right_inv := faceAffine_weights z p q hd
  continuous_toFun := continuous_faceAffine z p q
  continuous_invFun := continuous_faceWeights z p q

end Bolza.PaperSkeleton.BersDraft.CutMeshTriangleCoordinates
