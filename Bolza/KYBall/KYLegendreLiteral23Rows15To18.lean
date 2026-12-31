/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.KYLegendreLiteral23Data

/-! Exact checks for source indices 15 through 18. -/

set_option autoImplicit false

namespace Bolza.KYBall.KYLegendreLiteral23Rows15To18

open KYLegendreDyadicRows (Checks)
open KYLegendreLiteral23Data

theorem check15 : Checks 23 mass23 r15 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

theorem check16 : Checks 23 mass23 r16 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

theorem check17 : Checks 23 mass23 r17 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

theorem check18 : Checks 23 mass23 r18 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

end Bolza.KYBall.KYLegendreLiteral23Rows15To18
