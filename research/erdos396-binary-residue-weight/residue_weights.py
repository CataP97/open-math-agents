"""Construct binary weights in residue classes modulo an odd positive integer."""

from collections import deque


def powers_of_two(modulus):
    """Return one period of the residues of powers of two."""
    if modulus <= 0 or modulus % 2 == 0:
        raise ValueError("modulus must be positive and odd")
    first = 1 % modulus
    powers = [first]
    following = (2 * first) % modulus
    while following != first:
        powers.append(following)
        following = (2 * following) % modulus
    return powers


def shortest_positive_weights(modulus):
    """Find the minimum positive binary weight for every residue by BFS."""
    powers = powers_of_two(modulus)
    distances = [None] * modulus
    queue = deque()
    for target in powers:
        distances[target] = 1
        queue.append(target)

    while queue:
        residue = queue.popleft()
        for step in powers:
            target = (residue + step) % modulus
            if distances[target] is None:
                distances[target] = distances[residue] + 1
                queue.append(target)
    return distances


def least_at_weight(modulus, residue, weight):
    """Find the least integer of this weight and residue, or return None."""
    powers = powers_of_two(modulus)
    residue %= modulus
    if weight < 0:
        raise ValueError("weight must be nonnegative")
    if weight == 0:
        return 0 if residue == 0 else None

    # states[count][r] is the least integer on the processed bits.
    states = [{} for _ in range(weight + 1)]
    states[0][0] = 0
    for bit in range(len(powers) * weight):
        step = powers[bit % len(powers)]
        for count in range(min(weight, bit + 1), 0, -1):
            current = states[count]
            for previous, lower in states[count - 1].items():
                target = (previous + step) % modulus
                candidate = lower + (1 << bit)
                least = current.get(target)
                if least is None or candidate < least:
                    current[target] = candidate
        if residue in states[weight]:
            return states[weight][residue]
    return None
