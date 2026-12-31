/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.IntegratedChart.TrialSquare.Base

/-! Integration over the four open squares, with integrability against
restricted planar Lebesgue measure for every use of additivity. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.IntegratedChart.TrialSquare.Integral

open TrialRows (Piece Plane)
open LengthMap (openSq)
open MeasureTheory
open Base

theorem int4_congr {f g : Piece → Plane → ℝ}
    (h : ∀ s, f s =ᵐ[volume.restrict openSq] g s) :
    Int4 f = Int4 g :=
  Finset.sum_congr rfl fun s _ => integral_congr_ae (h s)

theorem int4_add {f g : Piece → Plane → ℝ}
    (hf : ∀ s, IntegrableOn (f s) openSq) (hg : ∀ s, IntegrableOn (g s) openSq) :
    Int4 (fun s x => f s x + g s x) = Int4 f + Int4 g := by
  unfold Int4
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun s _ => integral_add (hf s) (hg s)

theorem int4_sub {f g : Piece → Plane → ℝ}
    (hf : ∀ s, IntegrableOn (f s) openSq) (hg : ∀ s, IntegrableOn (g s) openSq) :
    Int4 (fun s x => f s x - g s x) = Int4 f - Int4 g := by
  unfold Int4
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun s _ => integral_sub (hf s) (hg s)

theorem int4_mul (a : ℝ) (f : Piece → Plane → ℝ) :
    Int4 (fun s x => a * f s x) = a * Int4 f := by
  unfold Int4
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun s _ => integral_const_mul a (f s)

theorem int4_sum {ι : Type*} [Fintype ι] (f : ι → Piece → Plane → ℝ)
    (hf : ∀ i s, IntegrableOn (f i s) openSq) :
    Int4 (fun s x => ∑ i, f i s x) = ∑ i, Int4 (f i) := by
  unfold Int4
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun s _ => integral_finsetSum _ fun i _ => hf i s

end Bolza.PaperSkeleton.IntegratedChart.TrialSquare.Integral
