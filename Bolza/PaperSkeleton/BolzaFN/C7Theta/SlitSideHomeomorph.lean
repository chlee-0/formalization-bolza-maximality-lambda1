/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.BolzaFN.C7Theta.SlitSideSets
import Bolza.PaperSkeleton.BolzaFN.C7Theta.SlitConnectedness

noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BolzaFN.C7Theta.SlitSideHomeomorph

open Set Topology
open BranchMarks (quotientMap)
open SlitSideSets (uncutPreimage Trivialization side mem_side_iff)
open SlitComplement (uncut)

/-- On each open sheet the first coordinate of the trivialization is a
homeomorphism to the entire slit complement. -/
def sideHomeomorph (E : Trivialization) (b : Bool) : side E b ≃ₜ uncut := by
  let pIn (p : side E b) : uncutPreimage := ⟨p.val, ((mem_side_iff E b).mp p.property).choose⟩
  have hp (p : side E b) : (E (pIn p)).2 = b :=
    ((mem_side_iff E b).mp p.property).choose_spec
  let qIn (q : uncut) := E.symm (q, b)
  let inverse (q : uncut) : side E b :=
    ⟨(qIn q).val, (mem_side_iff E b).mpr ⟨(qIn q).property,
      congrArg Prod.snd (E.apply_symm_apply (q, b))⟩⟩
  have hpIn : Continuous pIn := continuous_subtypeVal.subtype_mk _
  have hqIn : Continuous qIn := E.symm.continuous.comp (continuous_id.prodMk continuous_const)
  refine ⟨⟨fun p => (E (pIn p)).1, inverse, ?_, ?_⟩,
    continuous_fst.comp (E.continuous.comp hpIn),
    (continuous_subtypeVal.comp hqIn).subtype_mk _⟩
  · intro p
    have he : ((E (pIn p)).1, b) = E (pIn p) := Prod.ext rfl (hp p).symm
    apply Subtype.ext
    change (E.symm ((E (pIn p)).1, b)).val = p.val
    exact congrArg (fun a : uncutPreimage => a.val)
      ((congrArg E.symm he).trans (E.symm_apply_apply (pIn p)))
  · intro q
    change (E (E.symm (q, b))).1 = q
    exact congrArg Prod.fst (E.apply_symm_apply (q, b))

theorem sideHomeomorph_val (E : Trivialization)
    (hE : ∀ p : uncutPreimage, (E p).1.val = quotientMap p.val)
    (b : Bool) (p : side E b) :
    (sideHomeomorph E b p).val = quotientMap p.val :=
  hE ⟨p.val, ((mem_side_iff E b).mp p.property).choose⟩

theorem connectedSide_iff (E : Trivialization) (b : Bool) :
    IsConnected (side E b) ↔ IsConnected uncut := by
  rw [isConnected_iff_connectedSpace, isConnected_iff_connectedSpace]
  constructor
  · intro h
    letI sideConnected : ConnectedSpace (side E b) := h
    exact (sideHomeomorph E b).surjective.connectedSpace (sideHomeomorph E b).continuous
  · intro h
    letI baseConnected : ConnectedSpace uncut := h
    exact (sideHomeomorph E b).symm.surjective.connectedSpace (sideHomeomorph E b).symm.continuous

theorem side_connected (E : Trivialization) (b : Bool) : IsConnected (side E b) :=
  (connectedSide_iff E b).mpr SlitConnectedness.uncut_connected

end Bolza.PaperSkeleton.BolzaFN.C7Theta.SlitSideHomeomorph
