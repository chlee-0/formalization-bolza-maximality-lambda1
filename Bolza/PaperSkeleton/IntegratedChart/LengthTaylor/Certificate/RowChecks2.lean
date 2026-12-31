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
theorem row2 : rowC ps (⟨1168409327716261025433232, 2⟩, ⟨29036990834939598471168, 496068722688⟩) 1062662093060 tN2 gN2 307076664681042120368826 = true := by decide +kernel
theorem row6 : rowC ps (⟨978994098256756830660318, 2⟩, ⟨63403378822431058690048, 3486439702528⟩) 890389945431 tN6 gN6 461115215028392715110835 = true := by decide +kernel
theorem row10 : rowC ps (⟨685011717574447475125305, 2⟩, ⟨80068389777574130089984, 6247029932032⟩) 623014527786 tN10 gN10 433893196086174069025080 = true := by decide +kernel
theorem row14 : rowC ps (⟨368540408658709639815120, 2⟩, ⟨74378607549171856572416, 5195836686336⟩) 335185549064 tN14 gN14 375620721451291181404582 = true := by decide +kernel
theorem row18 : rowC ps (⟨117937724494632169119976, 2⟩, ⟨47922672856187661189120, 1733019303936⟩) 107263735567 tN18 gN18 277084302424196502407466 = true := by decide +kernel
theorem row22 : rowC ps (⟨3161742987606927693633, 2⟩, ⟨8106971611524937809920, 21474836480⟩) 2875588496 tN22 gN22 54333055300079114643171 = true := by decide +kernel
end Bolza.PaperSkeleton.IntegratedChart.LengthTaylor
