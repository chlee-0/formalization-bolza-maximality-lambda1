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
theorem row0 : rowC ps (⟨1205764076627022247012542, 2⟩, ⟨8106971611524937809920, 21474836480⟩) 1096636039280 tN0 gN0 95146816995379992469074 = true := by decide +kernel
theorem row4 : rowC ps (⟨1090988095119997005586199, 2⟩, ⟨47922672856187661189120, 1733019303936⟩) 992247892209 tN4 gN4 423822048133236607096157 = true := by decide +kernel
theorem row8 : rowC ps (⟨840385410955919534891055, 2⟩, ⟨74378607549171856572416, 5195836686336⟩) 764326078712 tN8 gN8 455951496463005040070590 = true := by decide +kernel
theorem row12 : rowC ps (⟨523914102040181699580870, 2⟩, ⟨80068389777574130089984, 6247029932032⟩) 476497099990 tN12 gN12 406466508069000489475043 = true := by decide +kernel
theorem row16 : rowC ps (⟨229931721357872344045857, 2⟩, ⟨63403378822431058690048, 3486439702528⟩) 209121682345 tN16 gN16 336287746470579135539041 = true := by decide +kernel
theorem row20 : rowC ps (⟨40516491898368149272943, 2⟩, ⟨29036990834939598471168, 496068722688⟩) 36849534716 tN20 gN20 184014336779681961762174 = true := by decide +kernel
end Bolza.PaperSkeleton.IntegratedChart.LengthTaylor
