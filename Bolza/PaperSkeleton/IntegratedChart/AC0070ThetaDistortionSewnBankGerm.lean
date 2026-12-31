/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.IntegratedChart.AC0070ThetaDistortionCutPantsReflection
import Bolza.PaperSkeleton.IntegratedChart.LengthTileDomain
import Bolza.ThetaFamily.DoubleDecomposition.SewnSides
import Bolza.ThetaFamily.OrbitSurface.ClosedDouble

noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.IntegratedChart.AC0070ThetaDistortionSewnBankGerm

open Set Filter Topology Model Theta
open HyperbolicPolygons.Area (region)
open HyperbolicPants.Gluing (Pants Piece left right range_left_union_right)
open HyperbolicPants.Topology (region_compact)
open MetricPants.ActualCutInputs (CutInputs)
open ThetaFamily.Double (incl)
open ThetaFamily.DoubleTopology (incl_closedEmbedding)
open ThetaFamily.DoubleAtlasBall (pieceInclusion)
open ThetaFamily.DoubleDecomposition.PantsInterior (pantsCuffs)
open ThetaFamily.DoubleDecomposition.SewnSides (sewnSide sewnSide_open)
open ThetaFamily.Dumbbell.RealizeCutPants (CutPants)
open ThetaFamily.OrbitSurface.ClosedDouble
open ThetaFamily.OrbitSurface.ConcreteAtlas (thetaHexagon pieceCover)
open ThetaFamily.OrbitSurface.DoublePieces (pieceMap)
open AC0070ThetaDistortionCutPantsReflection (openPlacement openPlacement_val)
open AC0070ThetaDistortionCutArea (projectPant)
open AC0070ThetaDistortionPlacedPieces (development projection_development)
open AC0070ThetaDistortionNativeTransition (native_transition_germ)
open LengthTileDomain (motion)
open scoped UpperHalfPlane MatrixGroups

local notation "K" => thetaHexagon BolzaFN.lengths

variable {X : GenusTwo} {l : Lengths} {D : PantsDecomposition X l}
variable {b : Bool} {cut : CutInputs D b}

def nativeSide (t : Triple) (j : Bool) : Set (closedDoubleSurface BolzaFN.lengths t).carrier :=
  closedDoubleHomeomorph BolzaFN.lengths t ⁻¹' sewnSide K t j

/-- Place the fixed model pant on one open sheet of an arbitrary reference-length
double, using only its closed double placement. -/
def sewnBankPlacement (P : CutPants cut) (m : ℍ ≃ᵢ ℍ)
    (hm : ∀ i, m ((K).vertex i) = P.G₀.hexagon.vertex i) (t : Triple) (j : Bool) :
    D.side b ≃ₜ nativeSide t j :=
  (openPlacement P m hm).symm.trans
    (((incl_closedEmbedding K t j).isEmbedding.homeomorphImage (pantsCuffs K)ᶜ).trans
      (((closedDoubleHomeomorph BolzaFN.lengths t).symm).subtype (fun x => by
        change x ∈ sewnSide K t j ↔
          closedDoubleHomeomorph BolzaFN.lengths t
            ((closedDoubleHomeomorph BolzaFN.lengths t).symm x) ∈ sewnSide K t j
        rw [Homeomorph.apply_symm_apply])))

theorem sewnBankPlacement_openPlacement (P : CutPants cut) (m : ℍ ≃ᵢ ℍ)
    (hm : ∀ i, m ((K).vertex i) = P.G₀.hexagon.vertex i)
    (t : Triple) (j : Bool) (x : ↥((pantsCuffs K)ᶜ)) :
    (sewnBankPlacement P m hm t j (openPlacement P m hm x)).val =
      (closedDoubleHomeomorph BolzaFN.lengths t).symm (incl K t j x.val) := by
  change (closedDoubleHomeomorph BolzaFN.lengths t).symm
    (incl K t j ((openPlacement P m hm).symm (openPlacement P m hm x)).val) = _
  rw [Homeomorph.symm_apply_apply]

private theorem hasPiece (x : Pants K) : ∃ c p, pieceInclusion K c p = x := by
  have h : x ∈ range (left K) ∪ range (right K) := by
    rw [range_left_union_right]
    exact mem_univ _
  rcases h with ⟨p, hp⟩ | ⟨p, hp⟩
  · exact ⟨false, p, hp⟩
  · exact ⟨true, p, hp⟩

/-- The fixed-cut physical chart transfers to each open sewn sheet by
one local native motion. The target placement can be supplied by the
same length lift used in the energy calculation. -/
theorem sewnBankPlacement_native_germ (P : CutPants cut) (m : ℍ ≃ᵢ ℍ)
    (hm : ∀ i, m ((K).vertex i) = P.G₀.hexagon.vertex i)
    (t : Triple) (j : Bool) (a : Bool × Bool → SL(2, ℝ))
    (ha : ∀ i (p : Piece K), (pieceCover K t).pr (motion a i p.val) = pieceMap K t i p)
    (z : ℍ) (hz : X.val.projection z ∈ D.side b) :
    ∃ A : ℍ ≃ᵢ ℍ, ∀ᶠ v in 𝓝 z, ∃ hv : X.val.projection v ∈ D.side b,
      (sewnBankPlacement P m hm t j ⟨X.val.projection v, hv⟩).val =
        (closedDoubleSurface BolzaFN.lengths t).projection (A v) := by
  have hV : IsOpen (nativeSide t j) :=
    (sewnSide_open K t j).preimage (closedDoubleHomeomorph BolzaFN.lengths t).continuous
  apply native_transition_germ X.val (closedDoubleSurface BolzaFN.lengths t)
    (D.openSide b) hV (sewnBankPlacement P m hm t j) (fun _ : Bool => region K)
    (fun _ => region_compact K) (development P m) (fun c => motion a (j, c)) _ z hz
  intro x
  obtain ⟨y, hy⟩ := (openPlacement P m hm).surjective x
  obtain ⟨c, p, hp⟩ := hasPiece y.val
  refine ⟨c, p.val, p.property, ?_, ?_⟩
  · rw [← projection_development P m hm c p, hp, ← hy]
    exact (openPlacement_val P m hm y).symm
  · apply (closedDoubleHomeomorph BolzaFN.lengths t).injective
    rw [closedDoubleHomeomorph_projection, ha (j, c) p, ← hy,
      sewnBankPlacement_openPlacement, Homeomorph.apply_symm_apply]
    change incl K t j (pieceInclusion K c p) = incl K t j y.val
    rw [hp]

#print axioms sewnBankPlacement_native_germ

end Bolza.PaperSkeleton.IntegratedChart.AC0070ThetaDistortionSewnBankGerm
