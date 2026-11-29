# The nonzero Thue–Morse row-block determinants

Peter Master with OpenAI Codex, November 2026

Let $t_m$ be the parity of the sum of the binary digits of $m$, and set $A_n=(t_{ni+j})_{0\le i,j<n}$. Vladimir Reshetnikov asked which positive $n$ give a nonzero determinant. He found five examples and checked through 1940. They are the complete list. The determinants in order are

| $n$ | 2 | 11 | 13 | 19 | 23 |
|---|---:|---:|---:|---:|---:|
| $\det A_n$ | −1 | 9 | −9 | 270 | −900 |

The proof reduces all odd $n\ge512$ to 4,096 finite cases, each checked by matching binary strings. The accompanying [Python verifier](check.py) uses only integer arithmetic and the standard library. [Reshetnikov’s question](https://mathoverflow.net/questions/314742/determinant-of-a-matrix-filled-with-elements-of-the-thue-morse-sequence)

## Row pairs

Call two binary rows a match if they agree everywhere or are complements everywhere. Two matches with four distinct row indices imply singularity. An equal pair already gives a dependence. If both pairs are complementary, the sum of the first two rows equals the sum of the other two.

For even $n\ge4$, François Brunault observed that columns 0 and 1 sum to the all-ones vector, as do columns 2 and 3. This follows from $t_{2m}+t_{2m+1}=1$. Markus Sprecher also computed the index of the first linearly dependent row for a range of orders. [Brunault’s comment](https://mathoverflow.net/questions/314742/determinant-of-a-matrix-filled-with-elements-of-the-thue-morse-sequence#comment785371_314742) | [Sprecher’s answer](https://mathoverflow.net/a/315546)

## A dyadic restriction of the rows

Fix an odd $n\ge512$. Choose the unique power of two $L$ with $4L\le n<8L$. Thus $128\mid L$. Set

$$
h=\lfloor n/L\rfloor,\qquad
t=\lfloor 16(n/L-h)\rfloor,\qquad r=n\bmod128,\qquad u=16h+t.
$$

We have $4\le h\le7$, $0\le t<16$, $r$ odd, and $u/16\le n/L<(u+1)/16$. Moreover $n-hL\ge r$ since its residue is $r$, and $n-hL\ge tL/16\ge 8t$.

For each $0\le k<32$ consider rows with indices $i=k+aL$. For $0\le a<h$ these are all valid, since $k<L$. We may also use $a=h$ if $k<\max(r,8t)$. Write $H=h+\mathbf1_{k<\max(r,8t)}$ for the number of rows we use.

For the columns $0\le j<n$, put $q=\lfloor(nk+j)/L\rfloor$ and $z=(nk+j)\bmod L$. Binary digit blocks concatenate at a power of two. Applying this to $ni+j=L(an+q)+z$ yields

$$
t_{ni+j}=t_{an+q}\mathbin{\rm xor}t_z.
$$

The low bit contribution $t_z$ here is the same for every row of the group. The first possible $q$ is $b=\lfloor nk/L\rfloor$. An upper bound for the last possible $q$ is $D=\lfloor((u+1)(k+1)-1)/16\rfloor$, since $(nk+j)/L<(k+1)(u+1)/16$. For $k>0$, the starting index $b$ is in

$$
\left[\lfloor uk/16\rfloor,\ \lfloor((u+1)k-1)/16\rfloor\right].
$$

For $k=0$ take $b=0$. The strict upper endpoint in $n/L<(u+1)/16$ explains the minus ones in these integer bounds.

## What the finite check establishes

For a possible $b$, let $m=D-b+1$, and for each $0\le a<H$ put $v_a=(ar+b)\bmod128$. Keep $a$ if $v_a+m\le128$. On such a row the whole interval $an+b,\ldots,an+b+m-1$ lies in a single block of length 128. For every $0\le d<m$ we have

$$
t_{an+b+d}\mathbin{\rm xor}t_{an+b}
  =t_{v_a+d}\mathbin{\rm xor}t_{v_a}.
$$

Thus a repeated string $(t_{v_a+d}\mathbin{\rm xor}t_{v_a})_{0\le d<m}$ certifies a match between two of the original rows. Their high-block bits can change whether the rows agree or are complements, but the relation is constant in $j$.

For each triple $(h,t,r)$, the verifier finds two distinct offsets $k<32$ for which a repeated string exists for **every** possible $b$. The two pairs of row indices are disjoint because they belong to different residue classes modulo $L$. There are $4\cdot16\cdot64=4096$ triples. The largest second offset found when searching in ascending order is 25. This proves singularity throughout the infinite range.

## Orders below 512

For each remaining odd order the verifier looks directly for an equal pair of rows or two complementary pairs. It also includes orders 1 and 2 in this test. The only unresolved orders after the row and column tests are

$$
1,\ 2,\ 5,\ 11,\ 13,\ 19,\ 23,\ 61,\ 67.
$$

Fraction-free integer elimination gives determinants $0,-1,0,9,-9,270,-900,0,0$, respectively. Together these checks prove the claimed classification. The verifier can be run with the command shown below. [Bareiss, *Sylvester’s Identity and Multistep Integer-Preserving Gaussian Elimination* (1968)](https://doi.org/10.2307/2004533)

    python check.py
