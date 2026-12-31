/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.IntegratedChart.LengthTaylor.Certificate.Data
import Bolza.PaperSkeleton.IntegratedChart.LengthTaylor.Nodes

/- Use the existing checked q table,
   its literal node balls, and its original row and false controls. -/

namespace Bolza.PaperSkeleton.IntegratedChart.LengthTaylor
open Certificate
theorem row3 : rowC ps (⟨1134427191467890934659247, 2⟩, ⟨38826116348567493804032, 1024349700096⟩) 1031755520187 tN3 gN3 377555849698076619427174 = true := by decide +kernel
theorem row7 : rowC ps (⟨912437655657239340217580, 2⟩, ⟨69511203766903804788736, 4387309092864⟩) 829857213518 tN7 gN7 461867292998383659654355 = true := by decide +kernel
theorem row11 : rowC ps (⟨604462909807314587353088, 2⟩, ⟨80789231612665670926336, 6388763852800⟩) 549755813888 tN11 gN11 420549129050571533928630 = true := by decide +kernel
theorem row15 : rowC ps (⟨296488163957389834488595, 2⟩, ⟨69511203766903804788736, 4387309092864⟩) 269654414258 tN15 gN15 357588495972697803411257 = true := by decide +kernel
theorem row19 : rowC ps (⟨74498628146738240046928, 2⟩, ⟨38826116348567493804032, 1024349700096⟩) 67756107589 tN19 gN19 235460019986855781529899 = true := by decide +kernel
end Bolza.PaperSkeleton.IntegratedChart.LengthTaylor
