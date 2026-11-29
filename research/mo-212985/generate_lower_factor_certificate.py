"""Generate kernel-checkable factor intervals between consecutive genuine primes."""

from argparse import ArgumentParser
from hashlib import sha256
from json import dumps, loads
from math import isqrt
from pathlib import Path
import sys


HERE = Path(__file__).resolve().parent
if not (HERE/"gerar_faixa_cem_trilhoes.py").is_file():
    sys.path.insert(0,str(HERE.parent/"outputs"))
from gerar_prefixos_ate_dois26 import WindowFlags
from gerar_certificado_por_lacunas import encode_gaps
from gerar_janela_lean import composite_bits


START = 16_515_072
START_SUM = 8_466_553_196_402
END = 41_577_290
WIDTH = 262_144
SLICE = 8192
PER_PART = 8
NS = "OMA.S_mo_212985.LowerFactors.Range"

PROLOGUE = """import CrivoDosFatoresInferiores
import TabelaParaCemTrilhoes

namespace OMA.S_mo_212985.LowerFactors.Range
open OMA.S_mo_212985.BitSieve OMA.S_mo_212985.BitSieve.Certified.HundredTrillion

set_option maxRecDepth 160000
set_option maxHeartbeats 0

open Lean Elab Tactic
local elab "kernel_rfl" : tactic => do
  let goal ← getMainGoal
  match ← goal.getType with
  | .app (.app (.app (.const ``Eq us) α) _) rhs =>
    goal.assign (mkApp2 (mkConst ``Eq.refl us) α rhs)
    replaceMainGoal []
  | _ => throwError "expected an equality"
"""


def first_factor(b, u):
    n = 2*b+1
    return (n-isqrt(n*n-8*u)+1)//2


def guide_digit(a, w, u):
    if w==0:
        return 0,0
    low = first_factor(a+w,u)
    high = first_factor(a+1,u)
    if high*(2*(a+1)+1-high)==2*u:
        high += 1
    count = high-low
    assert 0<low and 0<=count<32 and high<=a+1 and low<2**27
    for h in range(low,high):
        v,rem = divmod(2*u,h)
        if rem==0 and (h+v)%2==1 and 2*(a+1)+1<=h+v<=2*(a+w)+1:
            raise ValueError(f"Triangular nonprime sum at {(h+v-1)//2}")
    return low*32+count,count


def generate(destination, end, expected, after_first_hit=False, after_second_hit=False, after_third_hit=False):
    start, initial_sum = START, START_SUM
    namespace, prefix = NS, "FaixaInferiorParte"
    limit = END
    if after_first_hit:
        start, initial_sum, limit = 41_577_291, 50_757_958_012_908, 58_350_827
        namespace, prefix = NS+".AfterFirst", "FaixaAposEncontroParte"
    if after_second_hit:
        start, initial_sum, limit = 58_350_828, 98_016_240_145_425, 87_388_599
        namespace, prefix = NS+".AfterSecond", "FaixaAposSegundoParte"
    if after_third_hit:
        start, initial_sum, limit = 87_388_600, 214_844_792_156_995, 99_999_999
        namespace, prefix = NS+".AfterThird", "FaixaAposTerceiroParte"
    end = limit if end is None else end
    assert start<end<=limit
    destination.mkdir(parents=True,exist_ok=True)
    whole_end = start+((end-start+WIDTH-1)//WIDTH)*WIDTH
    flags = WindowFlags(start+1,whole_end)
    total = initial_sum
    summaries = []
    for part,begin in enumerate(range(start,end,PER_PART*WIDTH),1):
        finish = min(begin+PER_PART*WIDTH,end)
        initial = total
        prime_count = tested = 0
        name = f"{prefix}{part}"
        prologue = PROLOGUE.replace(NS,namespace)
        if after_second_hit or after_third_hit:
            prologue = prologue.replace("TabelaParaCemTrilhoes","TabelaParaSomasAgregadas")
            prologue = prologue.replace(".Certified.HundredTrillion",".Certified.AggregateRows")
        lines = [prologue]
        highs = []
        for a in range(begin,finish,WIDTH):
            macro = f"mask_{a}"
            lines += [f"private def {macro} : ℕ := {composite_bits(flags,a,a+WIDTH)}",
                      f"private theorem {macro}_ok : {macro} = lowBits (compositeMask ({a}+1) rows) {WIDTH} := by kernel_rfl",""]
            steps = []
            start_sum = total
            for b in range(a,min(a+WIDTH,finish),SLICE):
                e = min(b+SLICE,finish)
                primes = [n for n in range(b+1,e+1) if flags[n]]
                digits = bytearray()
                pos = b
                previous = total
                for prime in primes:
                    digit,number = guide_digit(pos,prime-pos-1,total)
                    tested += number
                    digits.extend(digit.to_bytes(4,"little"))
                    pos = prime
                    total += prime
                digit,number = guide_digit(pos,e-pos,total)
                tested += number
                digits.extend(digit.to_bytes(4,"little"))
                prime_count += len(primes)
                steps.append(e)
                lines += [f"private def gaps_{e} : ℕ := 0x{encode_gaps(primes,b):x}",
                          f"private def guide_{e} : ℕ := 0x{int.from_bytes(digits,'little'):x}",
                          f"private theorem step_{e} (old : State {start} {b} {previous}) : State {start} {e} {total} := by",
                          f"  have bits : gapMask {len(primes)} gaps_{e} = gapPrimeSlice {macro} {b-a} {e-b} := by kernel_rfl",
                          f"  exact extend (a:={a}) (offset:={b-a}) (k:={e-b}) (guide:=guide_{e})",
                          f"    rows_ok (by decide) (by decide) (by decide) {macro}_ok (by decide) old bits (by kernel_rfl)",""]
            right = steps[-1]
            lines += [f"private theorem region_{right} (old : State {start} {a} {start_sum}) : State {start} {right} {total} := by"]
            lines += [f"  have old := step_{e} old" for e in steps]+["  exact old",""]
            highs.append(right)
        lines += [f"theorem part{part} (old : State {start} {begin} {initial}) : State {start} {finish} {total} := by"]
        lines += [f"  have old := region_{right} old" for right in highs]+["  exact old","",f"end {namespace}",""]
        data = "\n".join(lines).encode("utf8")
        (destination/f"{name}.lean").write_bytes(data)
        summaries.append({"module":name,"start":begin,"end":finish,"initial":initial,"prime_sum":total,
                          "primes":prime_count,"factor_candidates":tested,"sha256":sha256(data).hexdigest()})
        print(name,finish,total,flush=True)
    metadata = {"start":start,"end":end,"start_prime_sum":initial_sum,"end_prime_sum":total,
                "start_nonprime_sum":start*(start+1)//2-initial_sum,"end_nonprime_sum":end*(end+1)//2-total,
                "primes":sum(p["primes"] for p in summaries),"factor_candidates":sum(p["factor_candidates"] for p in summaries),
                "parts":summaries}
    if expected is not None and metadata != expected:
        raise ValueError("Regenerated module hashes or interval data differ from the reference manifest.")
    (destination/"lower_factor_manifest.json").write_text(dumps(metadata,indent=2)+"\n",encoding="utf8")
    print({k:v for k,v in metadata.items() if k!="parts"})


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("Run without -O to enable generator checks.")
    cli = ArgumentParser(description=__doc__)
    cli.add_argument("destination",type=Path)
    cli.add_argument("--end",type=int)
    region = cli.add_mutually_exclusive_group()
    region.add_argument("--after-first-hit",action="store_true",help="Start at the genuine triangular nonprime prefix at 41,577,291")
    region.add_argument("--after-second-hit",action="store_true",help="Start at the genuine triangular nonprime prefix at 58,350,828")
    region.add_argument("--after-third-hit",action="store_true",help="Start at the genuine triangular nonprime prefix at 87,388,600")
    cli.add_argument("--verify-manifest",type=Path,help="Compare all source hashes and interval data to this file")
    args = cli.parse_args()
    expected = loads(args.verify_manifest.read_bytes()) if args.verify_manifest else None
    generate(args.destination,args.end,expected,args.after_first_hit,args.after_second_hit,args.after_third_hit)
