/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.IntegratedChart.LengthTaylor.Certificate.Block004.Models
-- Block 004 of the order-23 length certificate.
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 100000000

namespace Bolza.PaperSkeleton.IntegratedChart.LengthTaylor.Certificate.Block004
open Bolza.PaperSkeleton.IntegratedChart.LengthTaylor Bolza.PaperSkeleton.IntegratedChart.LengthTaylor.Certificate
theorem hpre : pre 5 (c 0) (c 0) (c 4) rd (fun L' iD' y' t' => bif eqMs L'.l L.l then eqMs [iD', y'.1, y'.2.1, y'.2.2, t'.1, t'.2.1, t'.2.2] [iD, y0, y1, y2, t0, t1, t2] else false) = true := by decide +kernel
theorem hg : tgPre 5 L iD y0 y1 y2 (fun W' X' => bif eqMs W' W then eqMs X' X else false) = true := by decide +kernel
theorem h3_0 : tgR W X gN0 (fun p => eqM p s3_0) = true := by decide +kernel
theorem h3_1 : tgR W X gN1 (fun p => eqM p s3_1) = true := by decide +kernel
theorem h3_2 : tgR W X gN2 (fun p => eqM p s3_2) = true := by decide +kernel
theorem h3_3 : tgR W X gN3 (fun p => eqM p s3_3) = true := by decide +kernel
theorem h3_4 : tgR W X gN4 (fun p => eqM p s3_4) = true := by decide +kernel
theorem h3_5 : tgR W X gN5 (fun p => eqM p s3_5) = true := by decide +kernel
theorem h3_6 : tgR W X gN6 (fun p => eqM p s3_6) = true := by decide +kernel
theorem h3_7 : tgR W X gN7 (fun p => eqM p s3_7) = true := by decide +kernel
theorem h3_8 : tgR W X gN8 (fun p => eqM p s3_8) = true := by decide +kernel
theorem h3_9 : tgR W X gN9 (fun p => eqM p s3_9) = true := by decide +kernel
theorem h3_10 : tgR W X gN10 (fun p => eqM p s3_10) = true := by decide +kernel
theorem h3_11 : tgR W X gN11 (fun p => eqM p s3_11) = true := by decide +kernel
theorem h3_12 : tgR W X gN12 (fun p => eqM p s3_12) = true := by decide +kernel
theorem h3_13 : tgR W X gN13 (fun p => eqM p s3_13) = true := by decide +kernel
theorem h3_14 : tgR W X gN14 (fun p => eqM p s3_14) = true := by decide +kernel
theorem h3_15 : tgR W X gN15 (fun p => eqM p s3_15) = true := by decide +kernel
theorem h3_16 : tgR W X gN16 (fun p => eqM p s3_16) = true := by decide +kernel
theorem h3_17 : tgR W X gN17 (fun p => eqM p s3_17) = true := by decide +kernel
theorem h3_18 : tgR W X gN18 (fun p => eqM p s3_18) = true := by decide +kernel
theorem h3_19 : tgR W X gN19 (fun p => eqM p s3_19) = true := by decide +kernel
theorem h3_20 : tgR W X gN20 (fun p => eqM p s3_20) = true := by decide +kernel
theorem h3_21 : tgR W X gN21 (fun p => eqM p s3_21) = true := by decide +kernel
theorem h3_22 : tgR W X gN22 (fun p => eqM p s3_22) = true := by decide +kernel
theorem hfin : fin (1099513 - jB) q004 (addAll [s0_0, s0_1, s0_2, s0_3, s0_4, s0_5, s0_6, s0_7, s0_8, s0_9, s0_10, s0_11, s0_12, s0_13, s0_14, s0_15, s0_16, s0_17, s0_18, s0_19, s0_20, s0_21, s0_22] (addAll [s1_0, s1_1, s1_2, s1_3, s1_4, s1_5, s1_6, s1_7, s1_8, s1_9, s1_10, s1_11, s1_12, s1_13, s1_14, s1_15, s1_16, s1_17, s1_18, s1_19, s1_20, s1_21, s1_22] (addAll [s2_0, s2_1, s2_2, s2_3, s2_4, s2_5, s2_6, s2_7, s2_8, s2_9, s2_10, s2_11, s2_12, s2_13, s2_14, s2_15, s2_16, s2_17, s2_18, s2_19, s2_20, s2_21, s2_22] (addAll [s3_0, s3_1, s3_2, s3_3, s3_4, s3_5, s3_6, s3_7, s3_8, s3_9, s3_10, s3_11, s3_12, s3_13, s3_14, s3_15, s3_16, s3_17, s3_18, s3_19, s3_20, s3_21, s3_22] zM)))) = true := by decide +kernel
end Bolza.PaperSkeleton.IntegratedChart.LengthTaylor.Certificate.Block004
