# Counting odd stacks in secondary structures

Peter Master with OpenAI Codex, November 28, 2026

Emeric Deutsch's A202846 counts maximal stacks of odd length over all secondary structures with $n$ vertices. We prove R. J. Mathar's seven-lag recurrence for this count, published on July 26, 2022. The displayed generating function in the entry has one extra factor of $1-z^2$. Its coefficient at $z^5$ is 5, whereas the eight structures of size 5 contain six odd stacks. The entry's Maple program uses the correct single factor. [OEIS A202846](https://oeis.org/A202846)

The marked quadratic used below already appears in Deutsch’s companion entry. We derive it here to identify which of the two expressions in A202846 counts the required stacks. [OEIS A202845](https://oeis.org/A202845)

## Marking a maximal stack

A structure is a noncrossing partial matching of the ordered vertices. The endpoints of a pair must have at least one vertex between them. A stack is a maximal chain of pairs with consecutive nested endpoints. These are the secondary structures with minimum hairpin size one in the model of Hofacker, Schuster and Stadler. [Combinatorics of RNA secondary structures](https://doi.org/10.1016/S0166-218X(98)00073-0)

Let $S(z,u)$ count structures with a factor $u$ for every odd stack. Let $I(z,u)$ count structures enclosed by a pair joining the first and last vertices. Every structure is a sequence of single unpaired vertices and such enclosed structures. Peeling off the entire outer stack of an enclosed structure leaves a nonempty structure whose first and last vertices are unpaired with each other. The alternatives are disjoint and the stack is uniquely determined. Hence

$$S=1+(z+I)S,\qquad I=W(S-1-I),\qquad W=\frac{uz^2+z^4}{1-z^4}.$$

Writing $b=W/(1+W)$ gives $S=1+z S+bS(S-1)$. At $u=1$, $b=z^2$ and $\partial_u b=z^2(1-z^2)/(1+z^2)$. With $S=S(z,1)$ and $G=\partial_u S(z,1)$ we obtain

$$G=\frac{z^2(1-z^2)S(S-1)}{(1+z^2)(1-z+z^2-2z^2S)}.$$

## The proposed recurrence

Let $P_j(n)$ be the coefficient of $a(n-j)$ in the proposed recurrence, in the order printed in A202846. All eight polynomials appear in [verify.py](verify.py). With $\theta=z\,d/dz$, define the ordinary generating function of the recurrence residual, extending the sequence by zero at negative indices. It is

$$\sum_{j=0}^7 z^j P_j(\theta+j)G.$$

The shift by $j$ follows by taking the coefficient of $z^{n-j}$ in each summand. Set $D=1-2z-z^2-2z^3+z^4$ and $h=\sqrt D$ with constant term 1. The quadratic for $S$ gives $S=(1-z+z^2-h)/(2z^2)$. Thus $G$ belongs to $\mathbb Q(z,h)$. The following exact identity proves the recurrence:

$$\sum_{j=0}^7 z^j P_j(\theta+j)G
  =2z^3(72710z^2-13107z-59075).$$

To verify it, represent a field element by $a(z)+b(z)h$ and apply $\theta$ to the two rational coordinates using $h'=D'h/(2D)$. Only three differentiations are required. The verifier performs these operations and checks the residual against the initial counts. Its degree is five, so the recurrence holds for every $n\ge7$, including its first index with seven previous terms. Run the script with Python and SymPy.

