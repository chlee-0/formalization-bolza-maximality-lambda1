/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThetaFamily.DoubleAtlasCuffPieces
public import Bolza.ThetaFamily.DoubleAtlasPieceAssembly

@[expose] public section

namespace Bolza.ThetaFamily.DoubleAtlas

open HyperbolicPolygons.Hexagon
open ThetaFamily.Double ThetaFamily.DoubleAtlasCuffPieces ThetaFamily.DoubleAtlasPieceAssembly

/-- The topological twisted double carries a positive Möbius atlas. -/
theorem double_mobiusAtlas (H : RightAngledHexagon) (t : Fin 3 → ℝ) :
    Nonempty (MobiusAtlas.MobiusAtlas.{0, 0} (Double H t)) :=
  mobiusAtlas_of_cuff_pieceCharts H t (cuff_pieceChart H t)

end Bolza.ThetaFamily.DoubleAtlas
