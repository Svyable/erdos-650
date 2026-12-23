"""Search the actual consecutive triples, with both orientations allowed."""

def route(row, colour):
    for a, b, c in zip(row, row[1:], row[2:]):
        if colour(b) == 1 and {colour(a), colour(c)} == {0, 2}:
            return True
    return False

def parity(t):
    return lambda x: [1, 0, 1, 2][(x-t) % 4]

def thirds(t):
    return lambda x: [1, 0, 2][(x-t) % 3]

count = 0
for x in range(-60, 61):
    for d in range(1, 101):
        marks = [x+i*d for i in range(5)]
        for t in range(2):
            if d%2:
                assert route(marks[:4], parity(t))
                assert route(marks[:3], parity(t)) == ((x+d-t)%2 == 0)
                count += 1
        for t in range(3):
            if d%3:
                assert route(marks, thirds(t))
                assert route(marks[:4], thirds(t)) == (t in [(x+d)%3, (x+2*d)%3])
                count += 1

# Each omitted hypothesis breaks the specific colouring argument.
assert not route([0,1,2], parity(0))
assert not route([0,2,4,6], parity(0))
assert not route([0,1,2,3], thirds(0))
assert not route([0,3,6,9,12], thirds(0))
print(count, "row/colour tests and four negative controls")
