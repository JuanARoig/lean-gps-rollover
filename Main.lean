import GpsRollover

open GpsRollover

private def usage := "Usage\n  gpsweek <lnav|cnav> <field> near <reference> <radius>\n  gpsweek <lnav|cnav> <field> window <first> <last>\n\nUse nonnegative decimal integers. Both endpoints are included.\nExample  gpsweek lnav 0 near 2047 1"

private def parseNat (label arg : String) : Except String Nat :=
  match arg.toNat? with
  | some n => .ok n
  | none => .error s!"Expected a nonnegative integer for {label}, received '{arg}'."

private def runDecoder (args : List String) : Except String Resolution := do
  let [mode, raw, command, a, b] := args | throw usage
  let bits ← match mode with
    | "lnav" => pure 10
    | "cnav" => pure 13
    | _ => throw "Select lnav or cnav."
  let value ← parseNat "field" raw
  let some field := readField bits value
    | throw s!"The {mode} field must be between 0 and {period bits - 1}."
  match command with
  | "near" =>
    let reference ← parseNat "reference" a
    let radius ← parseNat "radius" b
    return resolveNear reference radius field
  | "window" =>
    let lo ← parseNat "first week" a
    let hi ← parseNat "last week" b
    if hi < lo then throw "The last week precedes the first week."
    return resolve lo hi field
  | _ => throw "Select near or window."

def main (args : List String) : IO UInt32 := do
  if args == ["--help"] || args == ["-h"] then
    IO.println usage
    return 0
  match runDecoder args with
  | .error message =>
    IO.eprintln message
    return 2
  | .ok result =>
    match result with
    | .noMatch => IO.println "no match"
    | .unique w => IO.println s!"unique {w}"
    | .ambiguous a b => IO.println s!"ambiguous {a} {b}"
    return 0
