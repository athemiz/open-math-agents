import CrivoExecutavelDosQuocientes

open OMA.S_mo_212985.LegendreSieve.Executable

def main (args : List String) : IO Unit := do
  for arg in args do
    let some n := arg.toNat? | throw (IO.userError s!"invalid cutoff: {arg}")
    let start ← IO.monoMsNow
    IO.println s!"{n} {primeSum n}"
    let stop ← IO.monoMsNow
    IO.println s!"{n} elapsed {stop - start} ms"
