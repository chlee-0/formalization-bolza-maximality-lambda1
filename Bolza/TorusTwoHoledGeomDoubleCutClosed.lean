/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.TorusTwoHoledGeomDoubleCutBankHalf
import Bolza.TorusSideHandleBankLocalCuff

@[expose] public section
set_option autoImplicit false

namespace Bolza.TorusTwoHoledGeomDoubleCutClosed

open TorusTwoHoledCutIndexedCollars
open TorusTwoHoledGeomClippedSewingFromBanks
open TorusTwoHoledGeomDoubleCutBankHalf TorusTwoHoledGeomMinimum

/-- The local cuff theorem applies to the same collars as the numbered
clipped leaves and supplies the inward half-plane for the bank count. -/
theorem twoCuffNativeBankHalves : TwoCuffNativeBankHalves := by
  intro X c hd q x y w hne hw hproj
  exact TorusSideHandleBankLocalCuff.exists_indexed_native_bank_half
    (exists_collars c hd).some q hne hw hproj

theorem twoCuffBanksAndAngles : TwoCuffBanksAndAngles :=
  twoCuffBanksAndAngles_of_upstream twoCuffNativeBankHalves

theorem doubleCutConnected : DoubleCutConnected :=
  doubleCutConnected_of_upstream twoCuffNativeBankHalves

end Bolza.TorusTwoHoledGeomDoubleCutClosed
