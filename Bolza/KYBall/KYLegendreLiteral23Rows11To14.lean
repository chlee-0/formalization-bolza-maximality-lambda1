/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.KYLegendreLiteral23Data

/-! Exact checks for source indices 11 through 14. -/

set_option autoImplicit false

namespace Bolza.KYBall.KYLegendreLiteral23Rows11To14

open KYLegendreDyadicRows (Checks)
open KYLegendreLiteral23Data

theorem check11 : Checks 23 mass23 r11 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

theorem check12 : Checks 23 mass23 r12 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

theorem check13 : Checks 23 mass23 r13 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

theorem check14 : Checks 23 mass23 r14 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

end Bolza.KYBall.KYLegendreLiteral23Rows11To14
