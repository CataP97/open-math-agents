"""Independent exact replay for four-value affine lines and the block construction."""
from collections import defaultdict
from itertools import combinations, product
from math import gcd, isqrt
import json
import random

PATTERNS = [(i,)*4 for i in range(4)] + [(0,1,2,3),(3,2,1,0)]
BITS = ((0,0),(0,1),(1,1),(1,0))


def line_key(p, q):
    difference = tuple(y-x for x,y in zip(p,q))
    stride = gcd(*difference)
    axis = next(i for i, v in enumerate(difference) if v)
    if difference[axis] < 0:
        stride = -stride
    direction = tuple(step//stride for step in difference)
    fixed = tuple(x*direction[axis]-p[axis]*step for x,step in zip(p,direction))
    return direction, fixed


def actual_lines(points):
    lines = defaultdict(set)
    for p,q in combinations(sorted(points),2):
        lines[line_key(p,q)].update((p,q))
    assert all(len(marks) <= 4 for marks in lines.values())
    return [marks for marks in lines.values() if len(marks) == 4],len(lines)


def rank_points(points, alphabets):
    lookup = [{a:i for i,a in enumerate(sorted(alphabet))} for alphabet in alphabets]
    return lambda p: tuple(table[value] for table,value in zip(lookup,p))


def encode(point):
    return tuple(BITS[symbol][0] for symbol in point),tuple(BITS[symbol][1] for symbol in point)


def word_rectangle(word):
    first,second,third,fourth = map(encode,word)
    a,b = first
    d,c = third
    assert second == (a,c) and fourth == (d,b)
    assert a != d and sum(b)<sum(c)
    assert all((u+v)%2 == (w+z)%2 for u,v,w,z in zip(a,d,b,c))
    return (a,d,b,c)


def check(points, alphabets):
    d = len(alphabets)
    rank = rank_points(points,alphabets)
    ranks = set(map(rank,points))
    words = set()
    rectangles = set()
    for coordinate_words in product(PATTERNS,repeat=d):
        word = tuple(zip(*coordinate_words))
        if word[0] == word[3] or not all(point in ranks for point in word):
            continue
        rect = word_rectangle(word)
        assert rect not in rectangles
        words.add(word)
        rectangles.add(rect)
    real,considered = actual_lines(points)
    for marks in real:
        u,v = sorted(marks)[:2]
        axis = next(i for i in range(d) if u[i] != v[i])
        actual = tuple(map(rank,sorted(marks,key=lambda p:p[axis])))
        assert actual in words and actual[::-1] in words
    n = len(points)
    assert 2*len(real) <= len(words) <= n*isqrt(n)
    assert (n+len(words))**73 <= n**108
    return len(real),len(words),considered


def lower_blocks(m):
    coordinates = tuple(label for label in range(4) for _ in range(m))
    points = {
        point
        for mark in range(4)
        for point in product(*({label, mark} for label in coordinates))
    }
    assert len(points) == 4*2**(3*m)-3
    traces = {}
    for mask in product((False, True), repeat=len(coordinates)):
        if not any(mask):
            continue
        track = tuple(tuple(mark if active else label for label, active in zip(coordinates, mask))
                      for mark in range(4))
        assert len(set(track)) == 4 and all(point in points for point in track)
        key = line_key(track[0], track[1])
        assert key not in traces
        assert all(line_key(track[0], point) == key for point in track[1:])
        traces[key] = track
    assert len(traces) == 2**(4*m)-1
    return {"block_size": m, "dimension": 4*m, "points": len(points), "distinct_lines": len(traces)}


def main():
    rng = random.Random(619_101)
    runs = four = encoded = examined = 0
    for d in range(1,5):
        grids = [
            tuple(tuple(range(4)) for _ in range(d)),
            tuple(tuple(sorted(rng.sample(range(-20,30),4))) for _ in range(d)),
        ]
        for alphabets in grids:
            whole = list(product(*alphabets))
            sets = [set(),set(whole),set(whole[:1])]
            for _ in range(72):
                size = rng.randrange(len(whole)+1)
                sets.append(set(rng.sample(whole,size)))
            for setup in sets:
                a,b,c = check(setup,alphabets)
                if len(setup) == len(whole) and alphabets == grids[0]:
                    assert a == (6**d-4**d)//2 and b == 2*a
                runs += 1
                four += a
                encoded += b
                examined += c
    print(json.dumps({"point_sets":runs,"candidate_affine_lines":examined,
                      "four_point_lines":four,"oriented_words":encoded,
                      "block_constructions":[lower_blocks(m) for m in range(4)]},sort_keys=True))


if __name__ == "__main__":
    main()
