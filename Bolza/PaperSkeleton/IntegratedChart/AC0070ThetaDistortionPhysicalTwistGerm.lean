/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.IntegratedChart.AC0070ThetaDistortionBankPlane
import Bolza.PaperSkeleton.IntegratedChart.AC0070ThetaDistortionSewnBankGerm
import Bolza.PaperSkeleton.IntegratedChart.AC0070ThetaDistortionPantsBandReflection

noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.IntegratedChart.AC0070ThetaDistortionPhysicalTwistGerm

open Set Filter Model Theta
open HyperbolicPants.Gluing (Pants Piece)
open MetricPants.ActualCutInputs (CutInputs)
open ThetaFamily.CuffCircle (period period_pos)
open ThetaFamily.Double (Double incl)
open ThetaFamily.DoubleDecomposition.PantsInterior (pantsCuffs)
open ThetaFamily.Dumbbell.RealizeCutPants (CutPants)
open ThetaFamily.OrbitSurface.ClosedDouble (closedDoubleSurface closedDoubleHomeomorph)
open ThetaFamily.OrbitSurface.ConcreteAtlas (thetaHexagon pieceCover)
open ThetaFamily.OrbitSurface.DoublePieces (pieceMap)
open AC0070ThetaDistortionCutPantsReflection (openPlacement openPlacement_val)
open AC0070ThetaDistortionFixedCut (BankWidth)
open AC0070ThetaDistortionFermiFrame (liftedShear halfTwist_hasFDerivAt)
open AC0070ThetaDistortionLength (intermediate)
open AC0070ThetaDistortionLiftGerm (eventually_eq_deck_of_projection)
open AC0070ThetaDistortionPantsBandCoordinates (bandCoordinates)
open AC0070ThetaDistortionPantsBandReflection (band_positive_off_cuffs)
open AC0070ThetaDistortionReferenceBands (band)
open AC0070ThetaDistortionSewing (halfTwist)
open AC0070ThetaDistortionSewnBankGerm
open AC0070ThetaDistortionBankPlane
open LengthTileDomain (motion)
open ThinPartFermi (Plane)
open scoped UpperHalfPlane MatrixGroups Topology unitInterval

local notation "K" => thetaHexagon BolzaFN.lengths
local notation "w" => (9 / 16 : ℝ)

variable {X : GenusTwo} {l : Lengths} {D : PantsDecomposition X l}
variable {b : Bool} {cut : CutInputs D b}

/-- The actual band point on real Fermi parameters, before the last sewing. -/
def planeBank (P : CutPants cut) (hL : ∀ j, l.val j = WPLeaf.bolzaLength)
    (m : ℍ ≃ᵢ ℍ) (hm : ∀ j, m ((K).vertex j) = P.G₀.hexagon.vertex j)
    (i : Fin 3) (hw : BankWidth cut i) (q : Plane) : Pants K :=
  band P hL m hm i hw (bandCoordinates (period_pos K i) w (periodPoint q))

/-- Use the fixed cut to read the Fermi coordinates on the actual sheet
of any reference-length double. The target tile placements are supplied
by the chosen length lift when this is used on the intermediate double. -/
theorem native_planeBank_germ (P : CutPants cut) (hL : ∀ j, l.val j = WPLeaf.bolzaLength)
    (m : ℍ ≃ᵢ ℍ) (hm : ∀ j, m ((K).vertex j) = P.G₀.hexagon.vertex j)
    (i : Fin 3) (hw : BankWidth cut i) (t : Triple) (j : Bool)
    (a : Bool × Bool → SL(2, ℝ))
    (ha : ∀ k (v : Piece K), (pieceCover K t).pr (motion a k v.val) = pieceMap K t k v)
    {q : Plane} (hq : q ∈ openBankPlane) :
    ∃ A : ℍ ≃ᵢ ℍ, ∀ᶠ v in 𝓝 q,
      (closedDoubleSurface BolzaFN.lengths t).projection (A (fixedBankPlane P i v)) =
        (closedDoubleHomeomorph BolzaFN.lengths t).symm
          (incl K t j (planeBank P hL m hm i hw v)) := by
  let f := fixedBankPlane P i
  let E := planeBank P hL m hm i hw
  have hAt (v : Plane) (hv : v ∈ openBankPlane) :
      ∃ y : ↥((pantsCuffs K)ᶜ), y.val = E v ∧
        (openPlacement P m hm y).val = X.val.projection (f v) := by
    let u := bandCoordinates (period_pos K i) w (periodPoint v)
    have hE := band_positive_off_cuffs P hL m hm i hw u.1 u.2
      (plane_band_radius_pos (period_pos K i) hv)
    refine ⟨⟨E v, hE⟩, rfl, ?_⟩
    rw [openPlacement_val]
    exact (fixedBankPlane_projects P hL m hm i hw hv).symm
  obtain ⟨y, _, hy⟩ := hAt q hq
  have hq' : X.val.projection (f q) ∈ D.side b := hy ▸ (openPlacement P m hm y).property
  obtain ⟨A, hA⟩ := sewnBankPlacement_native_germ P m hm t j a ha (f q) hq'
  have hAf : ∀ᶠ v in 𝓝 q, ∃ hv : X.val.projection (f v) ∈ D.side b,
      (sewnBankPlacement P m hm t j ⟨X.val.projection (f v), hv⟩).val =
        (closedDoubleSurface BolzaFN.lengths t).projection (A (f v)) :=
    (fixedBankPlane_continuous P i).continuousAt hA
  refine ⟨A, ?_⟩
  filter_upwards [hAf, openBankPlane_isOpen.mem_nhds hq] with v ⟨hv, hAv⟩ hv'
  obtain ⟨y', hy', hPy⟩ := hAt v hv'
  have he : (⟨X.val.projection (f v), hv⟩ : D.side b) = openPlacement P m hm y' :=
    Subtype.ext hPy.symm
  rw [he, sewnBankPlacement_openPlacement, hy'] at hAv
  exact hAv.symm

/-- A local real Fermi formula for the actual sewn twist lift. The
source and target motions read their respective placed pants, while
the target deck correction is fixed on the whole neighborhood. -/
theorem sewn_twist_fermi_germ (P : CutPants cut) (hL : ∀ j, l.val j = WPLeaf.bolzaLength)
    (m : ℍ ≃ᵢ ℍ) (hm : ∀ j, m ((K).vertex j) = P.G₀.hexagon.vertex j)
    (p : Point) (i : Fin 3) (hw : BankWidth cut i) (j : Bool)
    (a a' : Bool × Bool → SL(2, ℝ))
    (ha : ∀ k (v : Piece K),
      (pieceCover K (twist BolzaFN.point)).pr (motion a k v.val) = pieceMap K (twist BolzaFN.point) k v)
    (ha' : ∀ k (v : Piece K),
      (pieceCover K (twist (intermediate p))).pr (motion a' k v.val) =
        pieceMap K (twist (intermediate p)) k v)
    (Q : Pants K ≃ₜ Pants K)
    (hQ : ∀ v : AddCircle (period K i) × unitInterval,
      Q (band P hL m hm i hw v) =
        band P hL m hm i hw (TwistHalfBand.shear (period K i) w (halfTwist p i) v))
    (F : Double K (twist BolzaFN.point) ≃ₜ Double K (twist (intermediate p))) (T : ℍ ≃ₜ ℍ)
    (hF : ∀ k v, F (incl K (twist BolzaFN.point) k v) =
      incl K (twist (intermediate p)) k (Q v))
    (hT : ∀ v, (closedDoubleSurface BolzaFN.lengths (twist (intermediate p))).projection (T v) =
      (closedDoubleHomeomorph BolzaFN.lengths (twist (intermediate p))).symm
        (F (closedDoubleHomeomorph BolzaFN.lengths (twist BolzaFN.point)
          ((closedDoubleSurface BolzaFN.lengths (twist BolzaFN.point)).projection v))))
    {q : Plane} (hq : q ∈ openBankPlane) :
    ∃ A B : ℍ ≃ᵢ ℍ, ∃ k : (closedDoubleSurface BolzaFN.lengths (twist (intermediate p))).group,
      (fun v => (k : ℍ ≃ᵢ ℍ) (T (A (fixedBankPlane P i v)))) =ᶠ[𝓝 q]
        fun v => B (fixedBankPlane P i (liftedShear (period K i) w (halfTwist p i) v)) := by
  let V := liftedShear (period K i) w (halfTwist p i)
  let f := fixedBankPlane P i
  let E := planeBank P hL m hm i hw
  let Y := closedDoubleSurface BolzaFN.lengths (twist (intermediate p))
  obtain ⟨A, hA⟩ := native_planeBank_germ P hL m hm i hw (twist BolzaFN.point) j a ha hq
  obtain ⟨B, hB⟩ := native_planeBank_germ P hL m hm i hw (twist (intermediate p)) j a' ha'
    (plane_shear_mem _ _ hq)
  have hV : ContinuousAt V q := (halfTwist_hasFDerivAt (period K i) p i q).continuousAt
  have hBV := hV hB
  have hProj : (fun v => Y.projection (T (A (f v)))) =ᶠ[𝓝 q]
      fun v => Y.projection (B (f (V v))) := by
    filter_upwards [hA, hBV, openBankPlane_isOpen.mem_nhds hq] with v hv hv' hvPlane
    change Y.projection (T (A (f v))) = Y.projection (B (f (V v)))
    rw [hT, hv, Homeomorph.apply_symm_apply, hF, hv']
    have h := hQ (bandCoordinates (period_pos K i) w (periodPoint v))
    rw [← plane_shear_band (period K i) (halfTwist p i) (period_pos K i) hvPlane] at h
    exact congrArg (fun x => (closedDoubleHomeomorph BolzaFN.lengths (twist (intermediate p))).symm
      (incl K (twist (intermediate p)) j x)) h
  have hf := (fixedBankPlane_continuous P i).continuousAt (x := q)
  have h₁ : ContinuousAt (fun v => T (A (f v))) q :=
    T.continuous.continuousAt.comp (A.continuous.continuousAt.comp hf)
  have h₂ : ContinuousAt (fun v => B (f (V v))) q :=
    B.continuous.continuousAt.comp ((fixedBankPlane_continuous P i).continuousAt.comp hV)
  obtain ⟨k, hk⟩ := eventually_eq_deck_of_projection Y h₁ h₂ hProj
  exact ⟨A, B, k, hk⟩

#print axioms native_planeBank_germ
#print axioms sewn_twist_fermi_germ

end Bolza.PaperSkeleton.IntegratedChart.AC0070ThetaDistortionPhysicalTwistGerm
