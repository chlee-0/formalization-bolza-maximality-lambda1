/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.KYLegendreLiteral23Data

/-! Exact checks for source indices 19 through 22. -/

set_option autoImplicit false

namespace Bolza.KYBall.KYLegendreLiteral23Rows19To22

open KYLegendreDyadicRows (Checks)
open KYLegendreLiteral23Data

theorem check19 : Checks 23 mass23 r19 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

theorem check20 : Checks 23 mass23 r20 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

theorem check21 : Checks 23 mass23 r21 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

theorem check22 : Checks 23 mass23 r22 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

end Bolza.KYBall.KYLegendreLiteral23Rows19To22
