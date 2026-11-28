# The inversion graph of a roller coaster permutation

Peter Master with OpenAI Codex, November 28, 2026.

For every $n\ge5$, the inversion graph of every roller coaster permutation of length $n$ is connected. At length four, exactly one maximizer has a disconnected inversion graph: $2143$. This gives the sharp threshold in Conjecture 2.10 of Bruno Ramos Lima Netto, whose stated range starts at four. The permutation $2143$ was already listed among the maximizers by Ahmed and Snevily. [Netto, *Two Problems in Combinatorics*, §2.4](https://brunin.me/files/dissertacao_final.pdf) · [Ahmed and Snevily, §2](https://tanbir.github.io/files/preprints/ahmed_snevily_roller_coaster_permutations.pdf)

For a permutation $w$ of $[n]$, let $t(w)$ be the sum of the number of monotone runs over all subsequences of length at least three. A roller coaster permutation maximizes $t$. Each such subsequence contributes one plus its number of turns, where a turn is a strict local extremum. The inversion graph has the positions as vertices and joins $i<j$ when $w_i>w_j$.

## Swapping consecutive values

Interchange two consecutive values in the value order, at positions $i<j$. A subsequence contributes a change only if it contains both and omits all intervening positions. Indeed every comparison except the one between the two values stays the same, and the runs depend only on comparisons of neighboring retained entries. If the pair becomes adjacent, the change in turns comes from the closest retained entry to its left, if present, and the closest retained entry to its right, if present. A subsequence containing only the pair has change zero.

Two consequences will be needed.

1. Suppose the pair is increasing, every entry before $i$ is below both values and every entry after $j$ is above both. Reversing the pair creates one turn for each available outside neighbor. The score strictly increases unless $i=1$ and $j=n$. In that exceptional case the scores are equal.
2. Suppose the pair is decreasing and $j=n$. If $i>1$ and the immediate predecessor of $w_i$ is above both values, interchanging them strictly increases the score. Among the choices of earlier positions, exactly half include the immediate predecessor. Each of those choices gains one turn. Every remaining choice loses at most one, and the empty choice changes nothing. The total gain is positive. The reversed version is equally useful: for an increasing pair starting at $i=1$, an immediate successor above both values at $j+1$ makes the interchange strictly profitable. This follows either by reversing positions or by the same count on the right.

## A disconnected graph forces two short blocks

A disconnected inversion graph has a cut after some $k$, $1\le k<n$, such that the first $k$ entries are precisely $[k]$. Indeed if $i<j$ form an inversion, every position between them forms an inversion with at least one of $i,j$. The interval spanned by the endpoints of each graph edge therefore lies in its component. Following a path shows that every component is an interval of positions. The component starting at position one has no inversion across its right boundary, so all its values are smaller than all later values. Conversely any cut of the indicated form disconnects the graph.

Fix such a cut in a maximizer. The value $k$ occurs in the first block, and $k+1$ in the second. All entries preceding $k$ are smaller than $k$ and all entries following $k+1$ are larger than $k+1$. By consequence 1, their positions must be $1,n$. Swapping them gives another maximizer.

Suppose the second block has length at least three. In the original permutation $k+2$ must be the first entry of that block. Otherwise its immediate predecessor is in the same block, precedes the last entry $k+1$, and is larger than $k+2$. Consequence 2 then strictly improves the decreasing pair $k+2,k+1$, contradicting maximality.

Now take the other maximizer, with the two endpoints swapped. Its first entry is $k+1$, and $k+2$ still starts the second block. The immediate successor of $k+2$ belongs to that block and is not its final entry. It is therefore larger than $k+2$. The reversed version of consequence 2 strictly improves the increasing pair $k+1,k+2$. This contradiction proves that the second block has length at most two.

Reversing positions and complementing the values preserves every subsequence run count under the corresponding bijection of subsequences. It takes a cut of sizes $k,n-k$ to one of sizes $n-k,k$. Hence the first block also has length at most two, giving $n\le4$.

At $n=4$ both blocks must have length two, with endpoints $2,3$. This forces $2143$, whose inversion graph consists of two disjoint edges. Each of its four three-entry subsequences has two runs, and the full permutation has three. Their total, eleven, is the sum of the individual upper bounds and is therefore maximal.

The full theorem and the four-entry exception were verified with Lean 4.33.1. [Formal proof and reproduction instructions](connectivity/)
