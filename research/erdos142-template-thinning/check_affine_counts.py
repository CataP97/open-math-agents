"""Check the intersection moments and a joint-thinning bound in small fields."""

from fractions import Fraction
from random import Random


def statistics(mask, p, allowed):
    values = [n for n in range(p) if (mask >> n) & 1]
    triples = selected = 0
    for x in values:
        for y in values:
            if x != y and ((mask >> ((2*y-x) % p)) & 1):
                triples += 1
                selected += (y-x) % p in allowed
    return len(values), triples, selected


def image(mask, p, u, b):
    return sum(1 << ((u*x+b) % p) for x in range(p) if (mask >> x) & 1)


def check():
    rng = Random(142)
    checks = 0
    marginal_example = None
    for p in (3, 5, 7, 11, 13):
        masks = range(1, 1 << p)
        allowed = {d for d in range(1, p) if d % 3 == 1}
        transforms = [(u,b) for u in range(1,p) for b in range(p)]
        stats = [statistics(mask, p, allowed) for mask in range(1 << p)]
        if p <= 7:
            sample = [(a,s) for a in masks for s in masks]
        else:
            sample = [(rng.choice(masks), rng.choice(masks)) for _ in range(1000)]
        images = {s: [image(s,p,u,b) for u,b in transforms] for s in {s for _,s in sample}}
        for a,s in sample:
            a_size, _, a_selected = stats[a]
            s_size, s_triples, _ = stats[s]
            actual = [(stats[a & moved][0], stats[a & moved][2]) for moved in images[s]]
            first = (p-1)*a_size*s_size
            second = a_size*(a_size-1)*s_size*(s_size-1)
            triples = a_selected*s_triples
            assert sum(b for b,_ in actual) == first
            assert sum(b*(b-1) for b,_ in actual) == second
            assert sum(t for _,t in actual) == triples
            assert (first+second)**2 <= first*sum(b**3 for b,_ in actual)
            assert min(Fraction(b+t,b**3) for b,t in actual if b) <= Fraction(
                (first+triples)*first, (first+second)**2)
            if marginal_example is None and first and not any(
                len(transforms)*b >= first and len(transforms)*t <= triples for b,t in actual
            ):
                marginal_example = (p,a,s)
            checks += 1
    return checks, marginal_example


def check_natural_lift():
    checks = 0
    for p in (5, 7, 11, 13, 17, 19, 23):
        for n in range(1, (p+1)//2):
            for mask in range(1 << n):
                points = {i+1 for i in range(n) if (mask >> i) & 1}
                steps = [d for x in points for d in range(1, n+1)
                         if x+d in points and x+2*d in points]
                field_steps = [y-x for x in points for y in points
                               if x < y and (2*y-x) % p in points]
                for m in range(1, n+1):
                    expected = sum(d % m == 0 for d in steps)
                    assert expected == sum(d % m == 0 for d in field_steps)
                    checks += 1
    return checks


if __name__ == "__main__":
    checks, example = check()
    print(f"Affine set pairs checked: {checks:,}")
    print(f"Example where separate averages cannot both be attained: {example}")
    print(f"Natural lift checks: {check_natural_lift():,}")
