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
theorem row1 : rowC ps (⟨1192328761871013017793241, 2⟩, ⟨18731100189435986182144, 167503724544⟩) 1084416691693 tN1 gN1 211412458957692042418903 = true := by decide +kernel
theorem row5 : rowC ps (⟨1038867048532144354563955, 2⟩, ⟨56164134319624235778048, 2574832893952⟩) 944844076486 tN5 gN5 449987960256797527724273 = true := by decide +kernel
theorem row9 : rowC ps (⟨764123132110585815084794, 2⟩, ⟨77918727924620988514304, 5835786813440⟩) 694965940157 tN9 gN9 446038903718269819260959 = true := by decide +kernel
theorem row13 : rowC ps (⟨444802687504043359621381, 2⟩, ⟨77918727924620988514304, 5835786813440⟩) 404545687619 tN13 gN13 391633944779894420947622 = true := by decide +kernel
theorem row17 : rowC ps (⟨170058771082484820142220, 2⟩, ⟨56164134319624235778048, 2574832893952⟩) 154667551290 tN17 gN17 310083762679688843600507 = true := by decide +kernel
theorem row21 : rowC ps (⟨16597057743616156912934, 2⟩, ⟨18731100189435986182144, 167503724544⟩) 15094936083 tN21 gN21 122915013695785232708379 = true := by decide +kernel
end Bolza.PaperSkeleton.IntegratedChart.LengthTaylor
