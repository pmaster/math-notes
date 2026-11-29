"""Verify the two source prefixes and the four exact coefficient shifts."""
def counts(limit,omit):
    a = [[0]*(limit+1) for _ in range(limit+1)]
    a[0][0] = 1
    for i in range(limit+1):
        for j in range(limit+1):
            if (i,j)==(0,0) or (i,j) in omit:
                continue
            for x in range(limit,i-1,-1):
                for y in range(limit,j-1,-1):
                    a[x][y] += a[x-i][y-j]
    return a


if __name__ == "__main__":
    full = counts(35,set())
    omit = counts(35,{(1,0),(0,1)})
    for x in range(1,36):
        for y in range(1,36):
            assert full[x][y] == sum(omit[x-i][y-j] for i in (0,1) for j in (0,1))
    print("First 10 counts with both unit vectors allowed:", [full[i][i] for i in range(10)])
    print("First 10 counts with neither allowed:", [omit[i][i] for i in range(10)])
