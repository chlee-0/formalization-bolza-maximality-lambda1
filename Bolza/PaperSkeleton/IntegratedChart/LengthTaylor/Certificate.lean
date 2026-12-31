/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.IntegratedChart.LengthTaylor.Join
import Bolza.PaperSkeleton.IntegratedChart.LengthTaylor.LiteralRows
import Bolza.KYBall.KYLegendreLiteral23Data
import Bolza.PaperSkeleton.IntegratedChart.LengthTaylor.Certificate.RowChecks0
import Bolza.PaperSkeleton.IntegratedChart.LengthTaylor.Certificate.RowChecks1
import Bolza.PaperSkeleton.IntegratedChart.LengthTaylor.Certificate.RowChecks2
import Bolza.PaperSkeleton.IntegratedChart.LengthTaylor.Certificate.RowChecks3

/- Use the existing checked q table,
   its literal node balls, and its original row and false controls. -/

namespace Bolza.PaperSkeleton.IntegratedChart.LengthTaylor.Certificate
deriving instance DecidableEq for Ba
def dat : List Dat := [(1096636039280, tN0, gN0, 95146816995379992469074), (1084416691693, tN1, gN1, 211412458957692042418903), (1062662093060, tN2, gN2, 307076664681042120368826), (1031755520187, tN3, gN3, 377555849698076619427174), (992247892209, tN4, gN4, 423822048133236607096157), (944844076486, tN5, gN5, 449987960256797527724273), (890389945431, tN6, gN6, 461115215028392715110835), (829857213518, tN7, gN7, 461867292998383659654355), (764326078712, tN8, gN8, 455951496463005040070590), (694965940157, tN9, gN9, 446038903718269819260959), (623014527786, tN10, gN10, 433893196086174069025080), (549755813888, tN11, gN11, 420549129050571533928630), (476497099990, tN12, gN12, 406466508069000489475043), (404545687619, tN13, gN13, 391633944779894420947622), (335185549064, tN14, gN14, 375620721451291181404582), (269654414258, tN15, gN15, 357588495972697803411257), (209121682345, tN16, gN16, 336287746470579135539041), (154667551290, tN17, gN17, 310083762679688843600507), (107263735567, tN18, gN18, 277084302424196502407466), (67756107589, tN19, gN19, 235460019986855781529899), (36849534716, tN20, gN20, 184014336779681961762174), (15094936083, tN21, gN21, 122915013695785232708379), (2875588496, tN22, gN22, 54333055300079114643171)]
theorem dat_ok : Rows ps dat := .cons row0 (.cons row1 (.cons row2 (.cons row3 (.cons row4 (.cons row5 (.cons row6 (.cons row7 (.cons row8 (.cons row9 (.cons row10 (.cons row11 (.cons row12 (.cons row13 (.cons row14 (.cons row15 (.cons row16 (.cons row17 (.cons row18 (.cons row19 (.cons row20 (.cons row21 (.cons row22 (.nil)))))))))))))))))))))))
theorem ps_eq : leg.map rowBall = ps := by decide +kernel
theorem jB_le : jB * 1099511627776 ≤ (dat.map fun t => t.2.2.2).sum := by decide +kernel
/-- The stored row order agrees with the certified main Legendre table. -/
theorem leg_eq : leg = LiteralRows.descending KYBall.KYLegendreLiteral23Data.rows := by
  decide +kernel

end Bolza.PaperSkeleton.IntegratedChart.LengthTaylor.Certificate

#print axioms Bolza.PaperSkeleton.IntegratedChart.LengthTaylor.Certificate.dat_ok
#print axioms Bolza.PaperSkeleton.IntegratedChart.LengthTaylor.Certificate.ps_eq
#print axioms Bolza.PaperSkeleton.IntegratedChart.LengthTaylor.Certificate.jB_le
#print axioms Bolza.PaperSkeleton.IntegratedChart.LengthTaylor.Certificate.leg_eq
