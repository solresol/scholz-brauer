import ScholzBrauer.Clift109MomentPlacements
import ScholzBrauer.Clift109IntervalFixtures

/-! Bounded executable comparison at all saved box roles and translations.
Run with `lake env lean FixtureCoreReplay.lean`. -/

namespace ScholzBrauer.Clift109

private def boxInput (c : GaugeCoordinates) : GaugeCoordinates :=
  {c with A1 := 0, A2 := 0, A3 := 0, p := 0, q := 0}

private def replay (rows : List GaugeCoordinates) : IO Unit := do
  let boxes := (rows.map boxInput).eraseDups
  let mut rowCount := 0
  for box in boxes do
    let found := (boxIntervalPlacements box).eraseDups
    let expected := rows.filter fun c => decide (boxInput c = box)
    unless found.Perm expected do
      throw (IO.userError s!"fixture mismatch at dimensions {[box.u,box.v,box.w,box.d1,box.d2,box.d3]}, translation {box.t}")
    rowCount := rowCount + found.length
  IO.println s!"{boxes.length} box inputs, {rowCount} distinct intervals"

#eval replay (intervalFixtureRows ++ intervalFixtureRows.map swapBoxOnly)

end ScholzBrauer.Clift109
