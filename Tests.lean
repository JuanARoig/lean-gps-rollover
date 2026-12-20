import GpsRollover

open GpsRollover

-- The LNAV field wraps twice, while the CNAV field retains the higher bits.
example : encode 10 1023 = 1023#10 := by decide
example : encode 10 1024 = 0#10 := by decide
example : encode 10 2047 = 1023#10 := by decide
example : encode 10 2048 = 0#10 := by decide
example : encode 13 2048 = 2048#13 := by decide
example : encode 13 8192 = 0#13 := by decide

-- The reference can fall on either side of a rollover.
example : resolveNear 2047 1 0#10 = .unique 2048 := by decide
example : resolveNear 2048 1 1023#10 = .unique 2047 := by decide
example : resolveNear 8191 1 0#13 = .unique 8192 := by decide

-- Endpoints, epoch clipping, and windows with more than two matches.
example : resolveNear 1536 511 0#10 = .noMatch := by decide
example : resolveNear 1536 512 0#10 = .ambiguous 1024 2048 := by decide
example : resolveNear 4096 4096 0#13 = .ambiguous 0 8192 := by decide
example : resolveNear 0 512 0#10 = .unique 0 := by decide
example : resolve 1024 2047 0#10 = .unique 1024 := by decide
example : resolve 1024 2048 1#10 = .unique 1025 := by decide
example : resolve 1024 4096 0#10 = .ambiguous 1024 2048 := by decide
example : resolve 2 1 1#10 = .noMatch := by decide
example : readField 10 1024 = none := by decide
example : readField 13 8192 = none := by decide

/-- Independent reference implementation for small test windows. -/
private def scan (bits value lo hi : Nat) : Resolution :=
  let weeks := (List.range' lo (hi + 1 - lo)).filter fun w => w % (2 ^ bits) == value
  match weeks with
  | [] => .noMatch
  | [w] => .unique w
  | a :: b :: _ => .ambiguous a b

private def checkWindow (bits lo hi : Nat) : IO Nat := do
  for value in [:2 ^ bits] do
    let some field := readField bits value | throw (IO.userError "valid field rejected")
    let actual := resolve lo hi field
    let expected := scan bits value lo hi
    if actual != expected then
      throw <| IO.userError s!"{bits} bits, field {value}, [{lo}, {hi}] expected {repr expected}, got {repr actual}"
  return 2 ^ bits

def main : IO Unit := do
  let mut count := 0
  -- Exercise every field and every pair of endpoints across three small periods.
  for bits in [:5] do
    let stop := 3 * 2 ^ bits + 1
    for lo in [:stop] do
      for hi in [:stop] do
        count := count + (← checkWindow bits lo hi)
  -- Sweep every possible LNAV and CNAV field across actual wrap boundaries.
  for bits in [10, 13] do
    let p := 2 ^ bits
    for k in [1, 2, 3] do
      count := count + (← checkWindow bits (k * p - 8) (k * p + 8))
  IO.println s!"{count} decoder results agree with direct enumeration."
