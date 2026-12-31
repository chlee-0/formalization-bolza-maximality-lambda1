/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.BersDraft.HighSystoleGeometryPantsExistence
import Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsFrontiers
import Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientMarkedThetaRealization
import Bolza.TorusSideHandleCompletion
import Bolza.TorusTwoHoledCutAlphaFromMesh
import Bolza.TorusTwoHoledGeomDoubleCutClosed
import Bolza.HyperellipticQuotientG9SeparatorClosingR27Beta

/-! The geometric cuts and the sewn models provide a hyperelliptic
involution on every genus-two surface. -/

set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.HyperellipticExistence

open Model Minimum Hyperelliptic
open MetricPants.ActualCollars Incidence

theorem pantsExistence : PantsExistence.PantsExistence :=
  HighSystoleGeometryPantsExistence.pantsExistence_of_cut_and_nonempty
    CutMeshEqualityPantsFrontiers.traceCutStatement
    TorusSideHandleCompletion.sideInteriorNonempty
    TorusTwoHoledCutAlphaFromMesh.alphaFamilyNonempty
    TorusTwoHoledGeomDoubleCutClosed.doubleCutConnected
    HyperellipticQuotientG9SeparatorClosingR27Beta.beta_family_for_r27

theorem hyperelliptic_of_hasPants {X : GenusTwo} (hPants : HasPants X) :
    Nonempty (Hyperelliptic X) := by
  obtain ⟨l, ⟨D⟩⟩ := hPants
  obtain ⟨A⟩ := collars_exist D
  rcases mixed_cases A with htheta | ⟨j, hj⟩
  · exact HyperellipticThetaPremise.thetaInvolution_of_cuffExport
      HyperellipticQuotientMarkedThetaRealization.thetaCuffExport X l D A htheta
  · exact HyperellipticHigh.hyperelliptic_of_one_mixed D A j hj

theorem exists_hyperelliptic (X : GenusTwo) : Nonempty (Hyperelliptic X) :=
  hyperelliptic_of_hasPants (pantsExistence X)

end Bolza.PaperSkeleton.BersDraft.HyperellipticExistence

#print axioms Bolza.TorusTwoHoledGeomDoubleCutClosed.doubleCutConnected
#print axioms Bolza.PaperSkeleton.BersDraft.HyperellipticExistence.pantsExistence
#print axioms Bolza.PaperSkeleton.BersDraft.HyperellipticExistence.hyperelliptic_of_hasPants
#print axioms Bolza.PaperSkeleton.BersDraft.HyperellipticExistence.exists_hyperelliptic
