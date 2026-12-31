/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.ClosedGeodesicsHomotopy

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PeakTriple.BoundaryWalk

open Set Bolza.PaperSkeleton.Model Bolza.PaperSkeleton.ClosedGeodesicsHomotopy

/-- Read the four successive arcs of the boundary of the thickened
two-loop spine. This association agrees with the based deck product. -/
def walk {T : Type*} [TopologicalSpace T] {p₀ p₁ p₂ p₃ : T}
    (a : Path p₀ p₁) (b : Path p₁ p₂) (c : Path p₂ p₃) (d : Path p₃ p₀) : Path p₀ p₀ :=
  ((a.trans b).trans c).trans d

private theorem trans_values {T U : Type*} [TopologicalSpace T] [TopologicalSpace U]
    {p₀ p₁ p₂ : T} {q₀ q₁ q₂ : U} (f : T → U)
    (a : Path p₀ p₁) (b : Path p₁ p₂) (c : Path q₀ q₁) (d : Path q₁ q₂)
    (ha : ∀ t, f (a t) = c t) (hb : ∀ t, f (b t) = d t) :
    ∀ t, f ((a.trans b) t) = (c.trans d) t := by
  intro t
  rw [congrArg f (Path.trans_apply a b t), Path.trans_apply c d t]
  split_ifs
  · exact ha _
  · exact hb _

/-- A contraction of the disk and bands sends the four marked boundary
arcs to the two based generator paths and their reversals, in order.
The resulting homotopy allows the boundary basepoint to move to the
intersection of the generators. -/
theorem freeHomotopic_commutator {X : Surface} {N : Set X.carrier} {p₀ p₁ p₂ p₃ : N}
    (u : Path p₀ p₁) (v : Path p₁ p₂) (w : Path p₂ p₃) (q : Path p₃ p₀)
    {x : X.carrier} (a b : Path x x) (H : C(unitInterval × N, X.carrier))
    (h₀ : ∀ z : N, H (0, z) = z.val)
    (hu : ∀ t, H (1, u t) = a t) (hv : ∀ t, H (1, v t) = b t)
    (hw : ∀ t, H (1, w t) = a.symm t) (hq : ∀ t, H (1, q t) = b.symm t) :
    FreeHomotopic X ((walk u v w q).map continuous_subtypeVal) (walk a b a.symm b.symm) := by
  let P := walk u v w q
  let f (z : N) := H (1, z)
  refine ⟨{
    toFun := fun z => H (z.1, P z.2)
    continuous_toFun := H.continuous.comp (continuous_fst.prodMk (P.continuous.comp continuous_snd))
    map_zero_left := fun t => h₀ (P t)
    map_one_left := ?_
    prop' := fun s => congrArg (fun z : N => H (s, z)) (P.target.trans P.source.symm) }⟩
  exact trans_values f ((u.trans v).trans w) q ((a.trans b).trans a.symm) b.symm
    (trans_values f (u.trans v) w (a.trans b) a.symm
      (trans_values f u v a b hu hv) hw) hq

end Bolza.PeakTriple.BoundaryWalk
