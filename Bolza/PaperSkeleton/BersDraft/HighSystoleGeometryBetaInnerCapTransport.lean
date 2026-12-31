/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.HighSystoleGeometryBetaCapAlign
public import Bolza.PaperSkeleton.BersDraft.HighSystoleGeometryBetaCapResizeInside
import all Bolza.CutMeshPlanarNormalCapRounding
import Mathlib.Tactic.Choose

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.HighSystoleGeometryBetaInnerCapTransport

open Set Metric Topology
open HighSystoleGeometryBetaCapAlign HighSystoleGeometryBetaCapResizeInside
open HighSystoleGeometryBetaCapMotion (exists_small_disk_images)
open CutMeshPlanarNormalCapRounding (closed_ball_in_interior)

variable {ι : Type*} [Finite ι]

private theorem centers_injective (A : ι → Set ℂ) (c : ι → ℂ)
    (hi : ∀ i, c i ∈ interior (A i)) (hd : Pairwise fun i j => Disjoint (A i) (A j)) :
    Function.Injective c := by
  intro i j he
  by_contra hn
  exact disjoint_left.mp (hd hn) (interior_subset (hi i)) (he.symm ▸ interior_subset (hi j))

/-- Match two finite convex cap configurations inside a common open
region. The outer cap is fixed because the map fixes the exterior
of the region. -/
theorem exists_inner_cap_transport {U : Set ℂ} (ho : IsOpen U) (hU : IsPreconnected U)
    (hn : U.Nonempty) (A B : ι → Set ℂ)
    (hcA : ∀ i, IsCompact (A i)) (hcB : ∀ i, IsCompact (B i))
    (hvA : ∀ i, Convex ℝ (A i)) (hvB : ∀ i, Convex ℝ (B i))
    (hiA : ∀ i, (interior (A i)).Nonempty) (hiB : ∀ i, (interior (B i)).Nonempty)
    (hdA : Pairwise fun i j => Disjoint (A i) (A j)) (hdB : Pairwise fun i j => Disjoint (B i) (B j))
    (hAU : ∀ i, A i ⊆ U) (hBU : ∀ i, B i ⊆ U) :
    ∃ H : ℂ ≃ₜ ℂ, (∀ i, H '' A i = B i) ∧ ∀ x ∉ U, H x = x := by
  classical
  choose c hc using hiA
  choose d hd using hiB
  obtain ⟨G, gfix, hG⟩ := exists_align_centers ho hU hn c d (centers_injective A c hc hdA)
    (centers_injective B d hd hdB) (fun i => hAU i (interior_subset (hc i)))
    (fun i => hBU i (interior_subset (hd i)))
  choose a ha hsubA using fun i => closed_ball_in_interior (hc i)
  choose b hb hsubB using fun i => closed_ball_in_interior (hd i)
  choose δ hδ hδG using fun i => exists_small_disk_images G (hG i).1 (hG i).2
  let r (i : ι) := min (a i) (min (b i) (δ i / 2))
  have hr (i : ι) : 0 < r i := lt_min (ha i) (lt_min (hb i) (half_pos (hδ i)))
  have hra (i : ι) : r i ≤ a i := min_le_left _ _
  have hrb (i : ι) : r i ≤ b i := (min_le_right _ _).trans (min_le_left _ _)
  have hrd (i : ι) : r i < δ i :=
    ((min_le_right _ _).trans (min_le_right _ _)).trans_lt (half_lt_self (hδ i))
  obtain ⟨L, hL, lfix⟩ := exists_resize_caps_inside ho A c r hcA hvA hc hdA hAU hr
    (fun i => (closedBall_subset_closedBall (hra i)).trans (hsubA i))
  obtain ⟨R, hR, rfix⟩ := exists_resize_caps_inside ho B d r hcB hvB hd hdB hBU hr
    (fun i => (closedBall_subset_closedBall (hrb i)).trans (hsubB i))
  refine ⟨L.trans (G.trans R.symm), fun i => ?_, fun x hx => ?_⟩
  · change ((R.symm ∘ G) ∘ L) '' A i = _
    rw [image_comp, image_comp, hL, hδG i _ (hrd i), ← hR] <;>
      simp [image_image, Function.comp_def]
  · change R.symm (G (L x)) = x
    rw [lfix x hx, gfix x hx]
    exact R.symm_apply_eq.mpr (rfix x hx).symm

end Bolza.PaperSkeleton.BersDraft.HighSystoleGeometryBetaInnerCapTransport
