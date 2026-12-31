/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThetaFamily.DoubleTopology
public import Bolza.ThetaFamily.Symmetry.RealizeDescentBijective
public import Bolza.ThetaFamily.Symmetry.RealizeDescentContinuous
public import Bolza.ThetaFamily.Symmetry.RealizeDescentCuffs
public import Bolza.ThetaFamily.Symmetry.RealizeDescentPieces

/-!
The converse for the theta family uses the topological descent on the
sewn model and the sign convention for cuff reflection.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.ThetaFamily.Symmetry.RealizeDescent

open Set Topology
open HyperbolicPolygons.Hexagon HyperbolicPants.Gluing
open HyperbolicPants.Lengths (hexagon)
open PaperSkeleton.Model (GenusTwo)
open PaperSkeleton.Theta (Lengths ThetaDecomposition Triple)
open ThetaFamily.CuffCircle ThetaFamily.Double
open ThetaFamily.Symmetry.RealizeDescentData
open ThetaFamily.Symmetry.RealizeDescentBijective
open ThetaFamily.Symmetry.RealizeDescentContinuous
open ThetaFamily.Symmetry.RealizeDescentCuffs
open ThetaFamily.Symmetry.RealizeDescentPieces

section Hausdorff

variable {H : RightAngledHexagon} {t : Fin 3 → ℝ} {Y : Type*}
  [TopologicalSpace Y] [T2Space Y]

/-- Embedded pieces which cover a Hausdorff space and have exactly the
prescribed cuff identifications realize the sewn double. -/
@[no_expose] def homeomorph (f : Bool → Pants H → Y) (hf : ∀ b, IsEmbedding (f b))
    (hcover : range (f false) ∪ range (f true) = univ)
    (hcross : ∀ p q, f false p = f true q ↔ Cross H t p q) : Double H t ≃ₜ Y :=
  let hc := descend_continuous f hcross (fun b => (hf b).continuous)
  (Equiv.ofBijective (descend f hcross)
    (descend_bijective f hcross (fun b => (hf b).injective) hcover))
    |>.toHomeomorphOfContinuousClosed hc hc.isClosedMap

theorem homeomorph_incl (f : Bool → Pants H → Y) (hf : ∀ b, IsEmbedding (f b))
    (hcover : range (f false) ∪ range (f true) = univ)
    (hcross : ∀ p q, f false p = f true q ↔ Cross H t p q) (b : Bool) (p : Pants H) :
    homeomorph f hf hcover hcross (incl H t b p) = f b p := by
  unfold homeomorph
  exact descend_incl f hcross b p

end Hausdorff

section Theta

variable {X : GenusTwo} {l : Lengths} {t : Triple}
variable (d : ThetaDecomposition X l)
variable (e : ∀ b : Bool, Pants (hexagon l.val l.property) ≃ₜ closure (d.cut.side b))

private theorem pieces_cover : range (pieceMap d e false) ∪ range (pieceMap d e true) = univ := by
  simpa only [pieceMap_range] using closures_cover d

private theorem pieces_inter :
    range (pieceMap d e false) ∩ range (pieceMap d e true) = ⋃ i, cuffTrace d i := by
  simpa only [pieceMap_range] using closures_inter d

/-- Realize the supplied theta surface on its original carrier. The first
piece parametrizes each actual labelled cuff, and the two parametrizations
agree under the arclength fold in `Double.paired`. -/
@[no_expose] def thetaHomeomorph
    (hlabel : ∀ i, range (fun s => pieceMap d e false (cuffParam (hexagon l.val l.property) i s)) =
      cuffTrace d i)
    (hsew : ∀ i s, pieceMap d e false (cuffParam (hexagon l.val l.property) i s) =
      pieceMap d e true (paired (hexagon l.val l.property) t i s)) :
    Double (hexagon l.val l.property) t ≃ₜ X.val.carrier :=
  homeomorph (pieceMap d e) (pieceMap_embedding d e) (pieces_cover d e)
    (mixed_eq_iff_of_cuffs (pieceMap d e) (fun b => (pieceMap_embedding d e b).injective)
      (cuffTrace d) (pieces_inter d e) hlabel hsew)

theorem thetaHomeomorph_incl
    (hlabel : ∀ i, range (fun s => pieceMap d e false (cuffParam (hexagon l.val l.property) i s)) =
      cuffTrace d i)
    (hsew : ∀ i s, pieceMap d e false (cuffParam (hexagon l.val l.property) i s) =
      pieceMap d e true (paired (hexagon l.val l.property) t i s))
    (b : Bool) (p : Pants (hexagon l.val l.property)) :
    thetaHomeomorph d e hlabel hsew (incl (hexagon l.val l.property) t b p) = (e b p).val := by
  simp only [thetaHomeomorph, homeomorph_incl, pieceMap]

end Theta

end Bolza.ThetaFamily.Symmetry.RealizeDescent
