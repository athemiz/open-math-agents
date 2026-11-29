import SomaCrivoLegendre
import Mathlib.Data.Nat.Sqrt

namespace OMA.S_mo_212985.LegendreSieve.Executable

/-- A dense table with point access along the low bits of the address. -/
inductive Table : ℕ → Type
  | leaf : ℕ → Table 0
  | fork {d : ℕ} : Table d → Table d → Table (d + 1)

def Table.read : {d : ℕ} → Table d → ℕ → ℕ
  | _, .leaf x, _ => x
  | _, .fork l r, i => if i % 2 = 0 then read l (i / 2) else read r (i / 2)

def Table.write : {d : ℕ} → Table d → ℕ → ℕ → Table d
  | _, .leaf _, _, x => .leaf x
  | _, .fork l r, i, x =>
    if i % 2 = 0 then .fork (write l (i / 2) x) r else .fork l (write r (i / 2) x)

def Table.build : (d : ℕ) → (ℕ → ℕ) → Table d
  | 0, f => .leaf (f 0)
  | d + 1, f => .fork (build d fun i => f (2 * i)) (build d fun i => f (2 * i + 1))

/-- High quotient keys first, then the small keys, both in decreasing order. -/
def key (n r i : ℕ) : ℕ := if i < r then n / (i + 1) else 2 * r - i

def address (n r v : ℕ) : ℕ := if v ≤ r then 2 * r - v else n / v - 1

def depth (r : ℕ) : ℕ := (2 * r).log2 + 1

def lookup {d : ℕ} (n r v : ℕ) (table : Table d) : ℕ := table.read (address n r v)

def initial (n r : ℕ) : Table (depth r) := Table.build (depth r) fun i =>
  let v := key n r i
  v * (v + 1) / 2 - 1

/-- A descending pass changes one slot at a time and stops at the first key below `p²`. -/
def update {d : ℕ} (n r p base : ℕ) : ℕ → ℕ → Table d → Table d
  | 0, _, table => table
  | fuel + 1, i, table =>
    let v := key n r i
    if p * p ≤ v then
      let next := table.read i - p * (lookup n r (v / p) table - base)
      update n r p base fuel (i + 1) (table.write i next)
    else table

def advance {d : ℕ} (n r : ℕ) : ℕ → ℕ → Table d → Table d
  | 0, _, table => table
  | fuel + 1, p, table =>
    let base := lookup n r (p - 1) table
    let next := if base < lookup n r p table then update n r p base (2 * r) 0 table else table
    advance n r fuel (p + 1) next

/-- Weighted prime sum computed over the quotient table. -/
def primeSum (n : ℕ) : ℕ :=
  if n ≤ 1 then 0 else
    let r := n.sqrt
    (advance n r (r - 1) 2 (initial n r)).read 0

end OMA.S_mo_212985.LegendreSieve.Executable
