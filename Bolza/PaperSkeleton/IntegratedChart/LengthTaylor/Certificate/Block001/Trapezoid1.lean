/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.IntegratedChart.LengthTaylor.Certificate.Block001.Models
-- Block 001 of the order-23 length certificate.
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 100000000

namespace Bolza.PaperSkeleton.IntegratedChart.LengthTaylor.Certificate.Block001
open Bolza.PaperSkeleton.IntegratedChart.LengthTaylor Bolza.PaperSkeleton.IntegratedChart.LengthTaylor.Certificate
theorem hR1 : trPre 5 L y1 t1 (linM 5 1 (c 0) rd) (fun R => eqMs R.l R1.l) = true := by decide +kernel
theorem h1_0 : trR 1 (c 0) rd (L.ka.tr 4) (L.iT.tr 4) R1 (tT.getD 0 (0, [])).1 tN0 (fun p => eqM p s1_0) = true := by decide +kernel
theorem h1_1 : trR 1 (c 0) rd (L.ka.tr 4) (L.iT.tr 4) R1 (tT.getD 1 (0, [])).1 tN1 (fun p => eqM p s1_1) = true := by decide +kernel
theorem h1_2 : trR 1 (c 0) rd (L.ka.tr 4) (L.iT.tr 4) R1 (tT.getD 2 (0, [])).1 tN2 (fun p => eqM p s1_2) = true := by decide +kernel
theorem h1_3 : trR 1 (c 0) rd (L.ka.tr 4) (L.iT.tr 4) R1 (tT.getD 3 (0, [])).1 tN3 (fun p => eqM p s1_3) = true := by decide +kernel
theorem h1_4 : trR 1 (c 0) rd (L.ka.tr 4) (L.iT.tr 4) R1 (tT.getD 4 (0, [])).1 tN4 (fun p => eqM p s1_4) = true := by decide +kernel
theorem h1_5 : trR 1 (c 0) rd (L.ka.tr 4) (L.iT.tr 4) R1 (tT.getD 5 (0, [])).1 tN5 (fun p => eqM p s1_5) = true := by decide +kernel
theorem h1_6 : trR 1 (c 0) rd (L.ka.tr 4) (L.iT.tr 4) R1 (tT.getD 6 (0, [])).1 tN6 (fun p => eqM p s1_6) = true := by decide +kernel
theorem h1_7 : trR 1 (c 0) rd (L.ka.tr 4) (L.iT.tr 4) R1 (tT.getD 7 (0, [])).1 tN7 (fun p => eqM p s1_7) = true := by decide +kernel
theorem h1_8 : trR 1 (c 0) rd (L.ka.tr 4) (L.iT.tr 4) R1 (tT.getD 8 (0, [])).1 tN8 (fun p => eqM p s1_8) = true := by decide +kernel
theorem h1_9 : trR 1 (c 0) rd (L.ka.tr 4) (L.iT.tr 4) R1 (tT.getD 9 (0, [])).1 tN9 (fun p => eqM p s1_9) = true := by decide +kernel
theorem h1_10 : trR 1 (c 0) rd (L.ka.tr 4) (L.iT.tr 4) R1 (tT.getD 10 (0, [])).1 tN10 (fun p => eqM p s1_10) = true := by decide +kernel
theorem h1_11 : trR 1 (c 0) rd (L.ka.tr 4) (L.iT.tr 4) R1 (tT.getD 11 (0, [])).1 tN11 (fun p => eqM p s1_11) = true := by decide +kernel
theorem h1_12 : trR 1 (c 0) rd (L.ka.tr 4) (L.iT.tr 4) R1 (tT.getD 12 (0, [])).1 tN12 (fun p => eqM p s1_12) = true := by decide +kernel
theorem h1_13 : trR 1 (c 0) rd (L.ka.tr 4) (L.iT.tr 4) R1 (tT.getD 13 (0, [])).1 tN13 (fun p => eqM p s1_13) = true := by decide +kernel
theorem h1_14 : trR 1 (c 0) rd (L.ka.tr 4) (L.iT.tr 4) R1 (tT.getD 14 (0, [])).1 tN14 (fun p => eqM p s1_14) = true := by decide +kernel
theorem h1_15 : trR 1 (c 0) rd (L.ka.tr 4) (L.iT.tr 4) R1 (tT.getD 15 (0, [])).1 tN15 (fun p => eqM p s1_15) = true := by decide +kernel
theorem h1_16 : trR 1 (c 0) rd (L.ka.tr 4) (L.iT.tr 4) R1 (tT.getD 16 (0, [])).1 tN16 (fun p => eqM p s1_16) = true := by decide +kernel
theorem h1_17 : trR 1 (c 0) rd (L.ka.tr 4) (L.iT.tr 4) R1 (tT.getD 17 (0, [])).1 tN17 (fun p => eqM p s1_17) = true := by decide +kernel
theorem h1_18 : trR 1 (c 0) rd (L.ka.tr 4) (L.iT.tr 4) R1 (tT.getD 18 (0, [])).1 tN18 (fun p => eqM p s1_18) = true := by decide +kernel
theorem h1_19 : trR 1 (c 0) rd (L.ka.tr 4) (L.iT.tr 4) R1 (tT.getD 19 (0, [])).1 tN19 (fun p => eqM p s1_19) = true := by decide +kernel
theorem h1_20 : trR 1 (c 0) rd (L.ka.tr 4) (L.iT.tr 4) R1 (tT.getD 20 (0, [])).1 tN20 (fun p => eqM p s1_20) = true := by decide +kernel
theorem h1_21 : trR 1 (c 0) rd (L.ka.tr 4) (L.iT.tr 4) R1 (tT.getD 21 (0, [])).1 tN21 (fun p => eqM p s1_21) = true := by decide +kernel
theorem h1_22 : trR 1 (c 0) rd (L.ka.tr 4) (L.iT.tr 4) R1 (tT.getD 22 (0, [])).1 tN22 (fun p => eqM p s1_22) = true := by decide +kernel
end Bolza.PaperSkeleton.IntegratedChart.LengthTaylor.Certificate.Block001
