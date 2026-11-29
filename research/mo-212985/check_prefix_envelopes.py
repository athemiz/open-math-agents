"""Exclude common triangular values using just the count and sum at each cut."""

from argparse import ArgumentParser
from bisect import bisect_left
from collections import Counter
from hashlib import sha256
from itertools import combinations
from json import dumps, loads
from math import isqrt
from pathlib import Path


HERE = Path(__file__).resolve().parent


def triangle(t):
    return t*(t+1)//2


class Block:
    def __init__(self, low, high, stride, count, total, initial):
        self.low, self.step, self.count, self.initial = low, stride, count, initial
        if count <= 0 or low > high or stride < 1 or (high-low) % stride:
            raise ValueError("inconsistent block bounds")
        self.cap = (high-low)//stride-(count-1)
        self.excess, rem = divmod(total-count*low-stride*triangle(count-1),stride)
        if rem or not 0 <= self.excess <= count*self.cap:
            raise ValueError("inconsistent count and total")
        self.mean, small = divmod(self.excess,count)
        self.breakpoint = count-small
        self.end = initial+total

    def bounds(self, rank):
        v = self.count-rank
        base = self.initial+rank*self.low+self.step*triangle(rank-1)
        lo = base+self.step*max(0,self.excess-v*self.cap)
        hi = base+self.step*(rank*self.mean+max(0,rank-self.breakpoint))
        return lo,hi

    def triangular_pairs(self):
        # Increment the minimal arithmetic progression by its next term.
        base = self.initial
        for rank in range(1,self.count+1):
            base += self.low+self.step*(rank-1)
            lo = base+self.step*max(0,self.excess-(self.count-rank)*self.cap)
            hi = base+self.step*(rank*self.mean+max(0,rank-self.breakpoint))
            t = (isqrt(8*hi+1)-1)//2
            while triangle(t) >= lo:
                if (triangle(t)-base) % self.step == 0:
                    yield t,rank
                t -= 1

    def ranks_for(self, target):
        lo,hi = 1,self.count+1
        while lo < hi:
            mid = (lo+hi)//2
            if self.bounds(mid)[1] < target:
                lo = mid+1
            else:
                hi = mid
        ranks = []
        for rank in range(lo,self.count+1):
            small,large = self.bounds(rank)
            if small > target:
                break
            if target <= large and (target-small)%self.step == 0:
                ranks.append(rank)
        return ranks


def prime_block(a,b):
    n,k,p = a
    m,j,s = b
    return Block(n+1+n%2, m-(1-m%2), 2, j-k, s-p, p)


def nonprime_block(a,b):
    n,k,p = a
    m,j,s = b
    c0,c1 = triangle(n)-p,triangle(m)-s
    return Block(n+1,m,1,(m-n)-(j-k),c1-c0,c0)


def odd_subset_possible(first, last, count, total):
    first |= 1
    if last%2 == 0:
        last -= 1
    if count == 0:
        return total == 0
    if last-first < 2*(count-1):
        return False
    low = count*(first+count-1)
    high = count*(last-count+1)
    return low <= total <= high and (total-count)%2 == 0


def lower_witness(a, b, rank, value):
    """Require all evens and the test cut itself to be nonprime."""
    start,pi0,p0 = a
    end,pi1,p1 = b
    q = pi1-pi0
    for left_count in range(q+1):
        cut = start+rank+left_count
        left_sum = triangle(cut)-value-p0
        if odd_subset_possible(start+1,cut-1,left_count,left_sum) and odd_subset_possible(
            cut+1,end,q-left_count,p1-p0-left_sum
        ):
            return {"cut":cut,"lower_primes_before_cut":left_count,
                    "lower_prime_sum_before_cut":str(left_sum)}
    return None


def balanced(n, total):
    if n == 0:
        assert total == 0
        return []
    quotient, remainder = divmod(total,n)
    return [quotient]*(n-remainder)+[quotient+1]*remainder


def chosen_odds(first, last, n, total):
    assert odd_subset_possible(first,last,n,total)
    first |= 1
    z = (total-n*first-2*triangle(n-1))//2
    return [first+2*(i+a) for i,a in enumerate(balanced(n,z))]


def verify_coarse_witness(example,upper,coarse):
    left,right = coarse[example["coarse_lower_block"]:example["coarse_lower_block"]+2]
    cut,q = example["cut"],example["lower_primes_before_cut"]
    ps = int(example["lower_prime_sum_before_cut"])
    before = chosen_odds(left[0]+1,cut-1,q,ps)
    after = chosen_odds(cut+1,right[0],right[1]-left[1]-q,right[2]-left[2]-ps)
    low = before+after
    y = triangle(example["t"])
    assert triangle(cut)-left[2]-sum(before)==y and cut not in low
    assert sum(low)==right[2]-left[2] and len(low)==right[1]-left[1]
    block = upper[example["upper_block"]]
    n = example["upper_rank"]
    z,rem = divmod(y-block.initial-n*block.low-block.step*triangle(n-1),block.step)
    assert rem==0 and right[0]<block.low
    residuals = balanced(n,z)+balanced(block.count-n,block.excess-z)
    high = [block.low+block.step*(i+a) for i,a in enumerate(residuals)]
    assert 0<=min(residuals) and max(residuals)<=block.cap
    assert block.initial+sum(high[:n])==y and block.initial+sum(high)==block.end
    for chosen in (low,high):
        assert all(x%2 for x in chosen) and all(a<b for a,b in zip(chosen,chosen[1:]))
    return {"value":str(y),"lower_chosen_count":len(low),"upper_chosen_count":len(high),
            "lower_list_sha256":sha256(",".join(map(str,low)).encode()).hexdigest(),
            "upper_list_sha256":sha256(",".join(map(str,high)).encode()).hexdigest()}


def small_exhaustive():
    checks = 0
    for stride in (1,2,3):
        for k in range(1,7):
            lists = list(combinations(range(5,5+10*stride,stride),k))
            for total in sorted({sum(v) for v in lists}):
                selected = [v for v in lists if sum(v)==total]
                block = Block(5,5+9*stride,stride,k,total,0)
                for u in range(k+1):
                    actual = {sum(v[:u]) for v in selected}
                    lo,hi = block.bounds(u)
                    assert actual == set(range(lo,hi+1,stride))
                    checks += 1
    return checks


def complement_controls():
    checks = 0
    for start in (10,11):
        end = start+15
        available = range((start+1)|1,end+1,2)
        for q in range(len(available)+1):
            patterns = list(combinations(available,q))
            for full in {sum(p) for p in patterns}:
                actual = set()
                for p in patterns:
                    if sum(p) != full:
                        continue
                    y,j = triangle(start),0
                    for cut in range(start+1,end+1):
                        if cut not in p:
                            j += 1
                            y += cut
                            actual.add((j,y))
                a,b = [start,0,0],[end,q,full]
                block = nonprime_block(a,b)
                for j in range(1,block.count+1):
                    lo,hi = block.bounds(j)
                    for y in range(lo,hi+1):
                        assert (lower_witness(a,b,j,y) is not None) == ((j,y) in actual)
                        checks += 1
    return checks


def run(table):
    from_upper = [prime_block(a,b) for a,b in zip(table["upper"],table["upper"][1:])]
    from_lower = [nonprime_block(a,b) for a,b in zip(table["lower"],table["lower"][1:])]
    assert from_lower[0].initial <= from_upper[0].initial
    assert from_upper[-1].end <= from_lower[-1].end
    ends = [block.end for block in from_lower]
    # Coalesce nearby lower blocks to measure what is lost at lower resolution.
    coarse = table["lower"][::32]
    if coarse[-1] != table["lower"][-1]:
        coarse.append(table["lower"][-1])
    coarse_blocks = [nonprime_block(a,b) for a,b in zip(coarse,coarse[1:])]
    coarse_ends = [block.end for block in coarse_blocks]
    counts = Counter()
    digest = sha256()
    survivors = []
    coarse_example = None
    for block_index,block in enumerate(from_upper):
        for t,u in block.triangular_pairs():
            value = triangle(t)
            i = bisect_left(ends,value)
            lower = from_lower[i]
            assert lower.initial < value <= lower.end
            ranks = lower.ranks_for(value)
            counts["upper_pairs"] += 1
            digest.update(f"{block_index},{u},{t},{i},{ranks}\n".encode())
            for j in ranks:
                counts["fine_joint_before_parity"] += 1
                witness = lower_witness(table["lower"][i],table["lower"][i+1],j,value)
                if witness is not None:
                    survivors.append({"t":t,"upper_block":block_index,"upper_rank":u,
                                      "lower_block":i,"lower_rank":j,**witness})
            ci = bisect_left(coarse_ends,value)
            for j in coarse_blocks[ci].ranks_for(value):
                counts["coarse_joint_before_parity"] += 1
                witness = lower_witness(coarse[ci],coarse[ci+1],j,value)
                if witness is not None:
                    counts["coarse_joint_after_parity"] += 1
                    if coarse_example is None:
                        coarse_example = {"t":t,"upper_block":block_index,"upper_rank":u,
                            "coarse_lower_block":ci,"lower_rank":j,**witness}
    return {"upper_blocks":len(from_upper),"lower_blocks":len(from_lower),
            "upper_prime_ranks":sum(b.count for b in from_upper),
            "lower_nonprime_ranks":sum(b.count for b in from_lower),
            "start_exclusive":str(from_upper[0].initial),"end_inclusive":str(from_upper[-1].end),
            "upper_model_pairs":counts["upper_pairs"],"joint_model_survivors":survivors,
            "fine_joint_before_parity":counts["fine_joint_before_parity"],
            "coarse_lower_blocks":len(coarse_blocks),
            "coarse_joint_before_parity":counts["coarse_joint_before_parity"],
            "coarse_joint_after_parity":counts["coarse_joint_after_parity"],
            "coarse_example":coarse_example,
            "reconstructed_coarse_example":verify_coarse_witness(coarse_example,from_upper,coarse)
            if coarse_example is not None else None,
            "candidate_checks_sha256":digest.hexdigest()}


def main():
    cli = ArgumentParser(description=__doc__)
    cli.add_argument("--table",type=Path,default=HERE/"prefix_anchor_table.json")
    cli.add_argument("--previous",type=Path,default=HERE/"upper_prime_40b"/"verified.json")
    cli.add_argument("--direct",type=Path,default=HERE/"direct_extension_231.json")
    cli.add_argument("--output",type=Path,default=HERE/"prefix_envelope_results.json")
    args = cli.parse_args()
    if not __debug__:
        raise SystemExit("Enable Python assertions.")
    data = args.table.read_bytes()
    table = loads(data)
    result = run(table)
    previous = loads(args.previous.read_bytes())
    direct = loads(args.direct.read_bytes())
    start, end = table["upper"][0], table["upper"][-1]
    assert start == [previous["end_inclusive"], previous["end_prime_count"],
                     int(previous["end_prime_sum"])]
    assert (start[0], end[0]) == (direct["start_exclusive"], direct["end_inclusive"])
    assert (str(start[2]), str(end[2])) == (direct["sum_at_start"], direct["sum_at_end"])
    assert result["upper_prime_ranks"] == end[1]-start[1] == direct["primes_examined"]
    assert not direct["triangular_prime_sums"] and not result["joint_model_survivors"]
    result["agrees_with_previous_boundary_and_direct_scan"] = True
    result["small_exhaustive_rank_tests"] = small_exhaustive()
    result["small_exhaustive_complement_tests"] = complement_controls()
    result["input_sha256"] = sha256(data).hexdigest()
    args.output.write_text(dumps(result,indent=2)+"\n",encoding="utf8")
    print(dumps(result))


if __name__ == "__main__":
    main()
