/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.G4AmbientJointDiskSphereSideExchange
import Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsFrontiers
import Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientArcLift
import Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientPositiveLift
import Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientSphereTransport
import Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientThetaRealizeMetric
import Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientThetaSwapModel
import Bolza.PeakRegular.FaceMatchingIncidence
import Bolza.PeakRegular.FaceThetaCuffFold
import Bolza.PeakRegular.FaceThetaPantRepresentative
import Bolza.ThetaFamily.DoubleDecomposition.CuffCurve
import Bolza.ThetaFamily.Symmetry.RealizeDescent
import Mathlib.Tactic.Choose

/-! The three supplied slits in the shortest matching determine the cuffs of
the actual double.
-/

noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.ShortestMatching.MatchedPants

open Set Topology Model Theta
open BersDraft.Hyperelliptic BersDraft.HyperellipticCuffsTransport
open BersDraft.HyperellipticQuotientBasic BersDraft.HyperellipticQuotientBranchArc
open BersDraft.HyperellipticQuotientOpen
open BersDraft.HyperellipticQuotientArcLift (lift_branchArc)
open BersDraft.CutMeshEqualityPantsFrontiers (traceCutStatement)
open BersDraft.Incidence (Mixed)
open MetricPants.ActualCollars
open G4AmbientJointDiskSphereSideExchange (swaps_theta_sides)
open PeakRegular.FaceMatchingIncidence (all_mixed_of_invariant_fixed_cuffs)
open PeakRegular.FaceThetaPantRepresentative (closed_pant_eq)
open PeakRegular.FaceThetaCuffFold (marked_cuff_range exists_native_cuff_folds)
open BersDraft.HyperellipticQuotientThetaMarkedSide
open BersDraft.HyperellipticQuotientThetaRealizeMetric (theta_isometry_of_pieces)
open BersDraft.HyperellipticQuotientThetaSwapModel
open BersDraft.HyperellipticQuotientSphereTransport
open ThinPartUniformizingAction (nativeSL2)
open BersDraft.HyperellipticQuotientPositiveLift (exists_positive_fixing_lift)
open HyperbolicPants.Gluing
open ThetaFamily.CuffCircle ThetaFamily.Double ThetaFamily.DoubleSwap
open ThetaFamily.DoubleAtlasBall (pieceInclusion)
open ThetaFamily.DoubleDecomposition.SewnSides (sewnCuff)
open ThetaFamily.DoubleDecomposition.CuffCurve (closedDoubleCuff closedDoubleCuff_range)
open ThetaFamily.OrbitSurface.ConcreteAtlas (thetaHexagon)
open ThetaFamily.OrbitSurface.ClosedDouble (closedDoubleHomeomorph)
open ThetaFamily.Symmetry.ClosedDoubleFamily (closedDoubleFamily)
open ThetaFamily.Symmetry.RealizeDescent (homeomorph homeomorph_incl)
open ThetaFamily.Symmetry.RealizeDescentCuffs (mixed_eq_iff_of_cuffs)
open scoped UpperHalfPlane

variable {X : GenusTwo} {h : Hyperelliptic X}

/-- The cuff labels and the ordered endpoint labels remain fixed throughout the cut. -/
abbrev Slits (h : Hyperelliptic X) (ends : Fin 3 × Fin 2 ≃ ↥(fixedPoints h)) :=
  ∀ i : Fin 3, BranchArc h (project h (ends (i, 0)).val) (project h (ends (i, 1)).val)

variable {ends : Fin 3 × Fin 2 ≃ ↥(fixedPoints h)}

/-- Each boundary circle has the length of the two banks of its slit. -/
def slitLengths (slits : Slits h ends) : Lengths :=
  ⟨fun i => 2 * (slits i).length, fun i => mul_pos zero_lt_two (slits i).positive⟩

/-- The actual lift of each slit is its labelled cuff, with the two prescribed
fixed points, and the given deck involution exchanges the open pants. -/
theorem exists_matched_cut (slits : Slits h ends)
    (hdis : Pairwise fun i j => Disjoint (range (slits i).path) (range (slits j).path)) :
    ∃ (P : PantsDecomposition X (slitLengths slits)) (A : Collars P),
      (∀ i, Mixed A i) ∧
      (∀ i, range (P.curves i).path = project h ⁻¹' range (slits i).path) ∧
      (∀ i, fixedPoints h ∩ range (P.curves i).path =
        project h ⁻¹' {project h (ends (i, 0)).val, project h (ends (i, 1)).val}) ∧
      ∀ b, h.ι '' P.side b = P.side (!b) := by
  choose c htrace hinv hfixed hlen using fun i : Fin 3 => lift_branchArc h (slits i)
  have hpair : Pairwise fun i j => Disjoint (range (c i).path) (range (c j).path) := by
    intro i j hij
    rw [htrace i, htrace j]
    exact (hdis hij).preimage (project h)
  obtain ⟨P, hP⟩ := traceCutStatement X c hpair
  obtain ⟨A⟩ := collars_exist P
  have hdata (i : Fin 3) : h.ι '' range (P.curves i).path = range (P.curves i).path ∧
      (fixedPoints h ∩ range (P.curves i).path).Nonempty := by
    rw [hP]
    exact ⟨hinv i, ⟨(ends (i, 0)).val, by
      rw [hfixed i]
      exact mem_insert _ _⟩⟩
  have hm := all_mixed_of_invariant_fixed_cuffs A h hdata
  have hl : (⟨fun i => (c i).length, fun i => (c i).positive⟩ : Lengths) =
      slitLengths slits := Subtype.ext (funext hlen)
  rw [← hl]
  refine ⟨P, A, hm, ?_, ?_, swaps_theta_sides A h (fun i => (hdata i).1) (hm 0) (hdata 0).2⟩
  · intro i
    rw [hP]
    exact htrace i
  · intro i
    rw [hP]
    exact hfixed i

private theorem exists_complement_projection (slits : Slits h ends)
    (P : PantsDecomposition X (slitLengths slits))
    (hc : ∀ i, range (P.curves i).path = project h ⁻¹' range (slits i).path)
    (hs : ∀ b, h.ι '' P.side b = P.side (!b)) :
    ∃ e : P.side false ≃ₜ ((⋃ i, range (slits i).path)ᶜ : Set (Space h)),
      ∀ x, (e x).val = project h x.val := by
  let U : Set (Space h) := (⋃ i, range (slits i).path)ᶜ
  have hPre : project h ⁻¹' U = P.side false ∪ P.side true := by
    rw [P.complement, show U = (⋃ i, range (slits i).path)ᶜ from rfl,
      preimage_compl, preimage_iUnion]
    simp only [hc]
  let f (x : P.side false) : U := ⟨project h x.val, by
    change x.val ∈ project h ⁻¹' U
    rw [hPre]
    exact Or.inl x.property⟩
  have hInj : Function.Injective f := by
    intro x y hxy
    have he : project h x.val = project h y.val := congrArg Subtype.val hxy
    rcases (project_eq h x.val y.val).mp he with heq | heq
    · exact Subtype.ext heq.symm
    · have hy : y.val ∈ P.side true := by
        rw [heq, ← show h.ι '' P.side false = P.side true from hs false]
        exact mem_image_of_mem h.ι x.property
      exact (disjoint_left.mp P.sides_disjoint y.property hy).elim
  have hSurj : Function.Surjective f := by
    intro y
    obtain ⟨x, hx⟩ := project_surjective h y.val
    have hMem : x ∈ project h ⁻¹' U := by
      change project h x ∈ U
      rw [hx]
      exact y.property
    rw [hPre] at hMem
    rcases hMem with hLeft | hRight
    · exact ⟨⟨x, hLeft⟩, Subtype.ext hx⟩
    · have hLeft : h.ι x ∈ P.side false := by
        rw [← show h.ι '' P.side true = P.side false from hs true]
        exact mem_image_of_mem h.ι hRight
      exact ⟨⟨h.ι x, hLeft⟩, Subtype.ext ((project_ι h x).trans hx)⟩
  have hCont : Continuous f :=
    ((project_continuous h).comp continuous_subtypeVal).subtype_mk _
  have hOpen : IsOpenMap f := by
    intro W hW
    have ho := project_open h _ ((P.openSide false).isOpenMap_subtype_val W hW)
    have he : f '' W = Subtype.val ⁻¹' (project h '' (Subtype.val '' W)) := by
      ext y
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact ⟨x.val, ⟨x, hx, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨x, hx, rfl⟩, hy⟩
        exact ⟨x, hx, Subtype.ext hy⟩
    rw [he]
    exact ho.preimage continuous_subtypeVal
  exact ⟨(Equiv.ofBijective f ⟨hInj, hSurj⟩).toHomeomorphOfContinuousOpen hCont hOpen, fun _ => rfl⟩

/-- Deleting the three slits in the actual quotient leaves an open pant.
The projection identifies it with one of the two lifted open pants. -/
theorem slit_complement_pants (slits : Slits h ends)
    (hdis : Pairwise fun i j => Disjoint (range (slits i).path) (range (slits j).path)) :
    Nonempty (((⋃ i, range (slits i).path)ᶜ : Set (Space h)) ≃ₜ interior pantsRegion) := by
  obtain ⟨P, _, _, hc, _, hs⟩ := exists_matched_cut slits hdis
  obtain ⟨e, _⟩ := exists_complement_projection slits P hc hs
  obtain ⟨F⟩ := P.pants false
  exact ⟨e.symm.trans F⟩

private theorem closed_pants_cover {l : Lengths} {P : PantsDecomposition X l}
    (A : Collars P) (hm : ∀ i, Mixed A i) :
    closure (P.side false) ∪ closure (P.side true) = univ := by
  rw [closed_pant_eq A hm false, closed_pant_eq A hm true]
  apply eq_univ_of_forall
  intro x
  by_cases hx : x ∈ ⋃ i, range (P.curves i).path
  · exact Or.inl (Or.inr hx)
  · have hside : x ∈ P.side false ∪ P.side true := by
      rw [P.complement]
      exact hx
    exact hside.elim (fun hx => Or.inl (Or.inl hx)) (fun hx => Or.inr (Or.inl hx))

private theorem closed_pants_inter {l : Lengths} {P : PantsDecomposition X l}
    (A : Collars P) (hm : ∀ i, Mixed A i) :
    closure (P.side false) ∩ closure (P.side true) = ⋃ i, range (P.curves i).path := by
  rw [closed_pant_eq A hm false, closed_pant_eq A hm true]
  apply Subset.antisymm
  · rintro x ⟨hx | hx, hy | hy⟩
    · exact (disjoint_left.mp P.sides_disjoint hx hy).elim
    · exact hy
    · exact hx
    · exact hx
  · exact fun _ hx => ⟨Or.inr hx, Or.inr hx⟩

private theorem sewing_cuff_image {l : Lengths} {P : PantsDecomposition X l}
    {A : Collars P} (M : MarkedSide A false) (t : Triple)
    (E : Double (thetaHexagon l) t ≃ₜ X.val.carrier)
    (hLeft : ∀ p, E (incl (thetaHexagon l) t false p) = M.map p) (i : Fin 3) :
    E '' sewnCuff (thetaHexagon l) t i = range (P.curves i).path := by
  rw [sewnCuff, ← marked_cuff_range M i]
  ext x
  constructor
  · rintro ⟨_, ⟨s, rfl⟩, rfl⟩
    exact ⟨s, (hLeft _).symm⟩
  · rintro ⟨s, rfl⟩
    exact ⟨_, mem_range_self s, hLeft _⟩

private theorem sewing_intertwines_swap {l : Lengths}
    (h : Hyperelliptic X) (t : Triple) (E : Double (thetaHexagon l) t ≃ₜ X.val.carrier)
    (hRight : ∀ p, E (incl (thetaHexagon l) t true p) = h.ι (E (incl (thetaHexagon l) t false p)))
    (z : Double (thetaHexagon l) t) :
    E (swap (thetaHexagon l) t z) = h.ι (E z) := by
  obtain ⟨⟨b, p⟩, rfl⟩ := (proj_quotient (thetaHexagon l) t).surjective z
  change E (swap (thetaHexagon l) t (incl (thetaHexagon l) t b p)) =
    h.ι (E (incl (thetaHexagon l) t b p))
  rw [swap_incl]
  cases b
  · exact hRight p
  · change E (incl (thetaHexagon l) t false p) = h.ι (E (incl (thetaHexagon l) t true p))
    rw [hRight, h.ι_invol]

private theorem exists_equivariant_sewing {l : Lengths} {P : PantsDecomposition X l}
    (A : Collars P) (h : Hyperelliptic X) (hm : ∀ i, Mixed A i)
    (hf : ∀ i, (fixedPoints h ∩ range (P.curves i).path).Nonempty)
    (hs : ∀ b, h.ι '' P.side b = P.side (!b)) :
    ∃ (t : Triple) (E : Double (thetaHexagon l) t ≃ₜ X.val.carrier)
      (motion : Bool → Bool → (ℍ ≃ᵢ ℍ)),
      (∀ i, E '' sewnCuff (thetaHexagon l) t i = range (P.curves i).path) ∧
      (∀ z, E (swap (thetaHexagon l) t z) = h.ι (E z)) ∧
      ∀ b c (p : Piece (thetaHexagon l)),
        E (incl (thetaHexagon l) t b (pieceInclusion (thetaHexagon l) c p)) =
          X.val.projection (motion b c p.val) := by
  obtain ⟨M⟩ := exists_markedSide A hm false
  obtain ⟨t, ht⟩ := exists_native_cuff_folds M h hf
  let J : X.val.carrier ≃ₜ X.val.carrier :=
    @IsometryEquiv.toHomeomorph _ _ (intrinsicPseudoMetric X.val) (intrinsicPseudoMetric X.val)
      (@IsometryEquiv.mk _ _ (intrinsicPseudoMetric X.val) (intrinsicPseudoMetric X.val)
        h.ι h.ι_isometry)
  let f : Bool → Pants (thetaHexagon l) → X.val.carrier
    | false => M.map
    | true => J ∘ M.map
  have hEmb (b : Bool) : IsEmbedding (f b) := by
    cases b
    · exact M.embedding
    · exact J.isEmbedding.comp M.embedding
  have h₁ : range (f true) = closure (P.side true) := by
    change range (J ∘ M.map) = _
    rw [range_comp, M.image, J.image_closure]
    exact congrArg closure (hs false)
  have h₀ : range (f false) = closure (P.side false) := M.image
  have hCover : range (f false) ∪ range (f true) = univ := by
    rw [h₀, h₁]
    exact closed_pants_cover A hm
  have hInter : range (f false) ∩ range (f true) = ⋃ i, range (P.curves i).path := by
    rw [h₀, h₁]
    exact closed_pants_inter A hm
  have hSew (i : Fin 3) (s : AddCircle (period (thetaHexagon l) i)) :
      f false (cuffParam (thetaHexagon l) i s) = f true (paired (thetaHexagon l) t i s) := by
    change M.map (cuffParam (thetaHexagon l) i s) = h.ι (M.map (paired (thetaHexagon l) t i s))
    rw [← ht, h.ι_invol]
  let hCross := mixed_eq_iff_of_cuffs f (fun b => (hEmb b).injective) _
    hInter (marked_cuff_range M) hSew
  let E := homeomorph f hEmb hCover hCross
  have hE (b : Bool) (p : Pants (thetaHexagon l)) : E (incl (thetaHexagon l) t b p) = f b p :=
    homeomorph_incl f hEmb hCover hCross b p
  obtain ⟨x, hx, _⟩ := hf 0
  obtain ⟨z, rfl⟩ := projection_surjective X.val x
  obtain ⟨m, _, hLift⟩ := exists_positive_fixing_lift h z hx
  let motion : Bool → Bool → (ℍ ≃ᵢ ℍ)
    | false, c => M.motion c
    | true, c => (M.motion c).trans (nativeSL2 m)
  have hRight (p : Pants (thetaHexagon l)) :
      E (incl (thetaHexagon l) t true p) = h.ι (E (incl (thetaHexagon l) t false p)) := by
    rw [hE, hE] <;> rfl
  refine ⟨t, E, motion, sewing_cuff_image M t E (hE false),
    sewing_intertwines_swap h t E hRight, ?_⟩
  intro b c p
  rw [hE]
  cases b
  · exact M.map_piece c p
  · change h.ι (M.map (pieceInclusion (thetaHexagon l) c p)) =
      X.val.projection (nativeSL2 m (M.motion c p.val))
    rw [M.map_piece, hLift]

private theorem same_involution {g k : Hyperelliptic X} (he : g.ι = k.ι) : g = k := by
  cases g
  cases k
  cases he
  rfl

private theorem exists_quotient_equiv {Y : GenusTwo}
    (k : Hyperelliptic Y)
    (e : @IsometryEquiv X.val.carrier Y.val.carrier
      (intrinsicPseudoMetric X.val) (intrinsicPseudoMetric Y.val))
    (he : let g := @IsometryEquiv.toEquiv X.val.carrier Y.val.carrier
            (intrinsicPseudoMetric X.val) (intrinsicPseudoMetric Y.val) e
      ∀ x, g (h.ι x) = k.ι (g x)) :
    let g := @IsometryEquiv.toEquiv X.val.carrier Y.val.carrier
      (intrinsicPseudoMetric X.val) (intrinsicPseudoMetric Y.val) e
    ∃ Q : Space h ≃ₜ Space k, ∀ x, Q (project h x) = project k (g x) := by
  letI sourceMetric : PseudoEMetricSpace X.val.carrier := intrinsicPseudoMetric X.val
  letI targetMetric : PseudoEMetricSpace Y.val.carrier := intrinsicPseudoMetric Y.val
  let g := @IsometryEquiv.toEquiv X.val.carrier Y.val.carrier sourceMetric targetMetric e
  have hh : h = ofIsometryEquiv (X := X) (Y := Y) e k := by
    apply same_involution
    apply Equiv.ext
    intro x
    exact g.injective ((he x).trans (ofIsometryEquiv_conj (X := X) (Y := Y) e k x).symm)
  change ∃ Q : Space h ≃ₜ Space k, ∀ x, Q (project h x) = project k (g x)
  rw [hh]
  exact ⟨space_ofIsometryEquiv (X := X) (Y := Y) e k,
    space_ofIsometryEquiv_project (X := X) (Y := Y) e k⟩

private theorem native_model_conj {l : Lengths} {t : Triple}
    (h : Hyperelliptic X) (E : Double (thetaHexagon l) t ≃ₜ X.val.carrier)
    (hSwap : ∀ z, E (swap (thetaHexagon l) t z) = h.ι (E z)) (x : X.val.carrier) :
    let F := closedDoubleHomeomorph l t
    F.symm (E.symm (h.ι x)) = (thetaHyperelliptic l t).ι (F.symm (E.symm x)) := by
  let F := closedDoubleHomeomorph l t
  change F.symm (E.symm (h.ι x)) = (thetaHyperelliptic l t).ι (F.symm (E.symm x))
  apply F.injective
  rw [F.apply_symm_apply, thetaHyperelliptic_apply, thetaSwap_conj, F.apply_symm_apply]
  apply E.injective
  rw [E.apply_symm_apply, hSwap, E.apply_symm_apply]

private theorem native_model_cuff_image {l : Lengths} {t : Triple}
    (E : Double (thetaHexagon l) t ≃ₜ X.val.carrier) (i : Fin 3) :
    let F := closedDoubleHomeomorph l t
    (fun x => F.symm (E.symm x)) '' (E '' sewnCuff (thetaHexagon l) t i) =
      range (closedDoubleCuff l t i).path := by
  let F := closedDoubleHomeomorph l t
  change (fun x => F.symm (E.symm x)) '' (E '' sewnCuff (thetaHexagon l) t i) = _
  rw [closedDoubleCuff_range, ← F.image_symm, image_image]
  exact image_congr fun x _ => congrArg F.symm (E.symm_apply_apply x)

private theorem image_of_cover_square {Y : GenusTwo} (k : Hyperelliptic Y)
    (g : X.val.carrier ≃ Y.val.carrier) (Q : Space h ≃ₜ Space k)
    (hQ : ∀ x, Q (project h x) = project k (g x)) (C : Set X.val.carrier) :
    Q '' (project h '' C) = project k '' (g '' C) := by
  rw [image_image, image_image]
  exact image_congr fun x _ => hQ x

/-- The closed theta double with twice the slit lengths is isometric to the
original surface. The isometry identifies the actual deck maps and descends
over the quotient, carrying each labelled slit to the corresponding folded cuff. -/
theorem exists_marked_double (slits : Slits h ends)
    (hdis : Pairwise fun i j => Disjoint (range (slits i).path) (range (slits j).path)) :
    let l := slitLengths slits
    ∃ (t : Triple) (e : @IsometryEquiv X.val.carrier (closedDoubleFamily l t).val.carrier
      (intrinsicPseudoMetric X.val) (intrinsicPseudoMetric (closedDoubleFamily l t).val))
      (Q : Space h ≃ₜ Space (thetaHyperelliptic l t)),
      let g := @IsometryEquiv.toEquiv X.val.carrier (closedDoubleFamily l t).val.carrier
        (intrinsicPseudoMetric X.val) (intrinsicPseudoMetric (closedDoubleFamily l t).val) e
      (∀ x, g (h.ι x) = (thetaHyperelliptic l t).ι (g x)) ∧
      (∀ x, Q (project h x) = project (thetaHyperelliptic l t) (g x)) ∧
      ∀ i, (g '' (project h ⁻¹' range (slits i).path) = range (closedDoubleCuff l t i).path) ∧
        Q '' range (slits i).path =
          project (thetaHyperelliptic l t) '' range (closedDoubleCuff l t i).path := by
  let l := slitLengths slits
  obtain ⟨P, A, hm, hc, hf, hs⟩ := exists_matched_cut slits hdis
  have hfixed (i : Fin 3) : (fixedPoints h ∩ range (P.curves i).path).Nonempty := by
    rw [hf i]
    exact ⟨(ends (i, 0)).val, mem_insert _ _⟩
  obtain ⟨t, E, motion, hCuff, hSwap, hPiece⟩ := exists_equivariant_sewing A h hm hfixed hs
  let Y := closedDoubleFamily l t
  let F := closedDoubleHomeomorph l t
  let eHomeo := E.symm.trans F.symm
  let g : X.val.carrier ≃ Y.val.carrier := eHomeo.toEquiv
  letI sourceMetric : PseudoEMetricSpace X.val.carrier := intrinsicPseudoMetric X.val
  letI targetMetric : PseudoEMetricSpace Y.val.carrier := intrinsicPseudoMetric Y.val
  let e := @IsometryEquiv.mk X.val.carrier Y.val.carrier sourceMetric targetMetric g
    (theta_isometry_of_pieces X.val l t E motion hPiece)
  let k := thetaHyperelliptic l t
  have hConj (x : X.val.carrier) : g (h.ι x) = k.ι (g x) :=
    native_model_conj h E hSwap x
  obtain ⟨Q, hSquare⟩ := exists_quotient_equiv (Y := Y) k e hConj
  have hQ (x : X.val.carrier) : Q (project h x) = project k (g x) := hSquare x
  refine ⟨t, e, Q, hConj, hQ, fun i => ?_⟩
  have hNative : g '' range (P.curves i).path = range (closedDoubleCuff l t i).path := by
    rw [← hCuff i]
    exact native_model_cuff_image E i
  refine ⟨?_, ?_⟩
  · rw [← hc i]
    exact hNative
  · have hProj : project h '' range (P.curves i).path = range (slits i).path := by
      rw [hc i, image_preimage_eq _ (project_surjective h)]
    have hFolded :
        project (thetaHyperelliptic (slitLengths slits) t) '' (g '' range (P.curves i).path) =
          project (thetaHyperelliptic (slitLengths slits) t) ''
            range (closedDoubleCuff (slitLengths slits) t i).path :=
      congrArg (fun C : Set Y.val.carrier => project k '' C) hNative
    calc
      Q '' range (slits i).path = Q '' (project h '' range (P.curves i).path) :=
        congrArg (fun C : Set (Space h) => Q '' C) hProj.symm
      _ = project k '' (g '' range (P.curves i).path) :=
        image_of_cover_square k g Q hQ _
      _ = _ := hFolded

end Bolza.PaperSkeleton.ShortestMatching.MatchedPants
