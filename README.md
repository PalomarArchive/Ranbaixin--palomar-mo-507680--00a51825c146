# Counting weighted orbits of generalized Pell equations

Ranbaixin · [Statements](Challenge.lean) · [Proofs](Solution.lean) · [Metadata](formalization.yaml)

## Which objects are counted?

Let $a,b$ be coprime positive integers with $ab$ nonsquare. Write $a=Af^2$ and $b=Bg^2$ with $A,B$
squarefree, and fix a nonzero integer $c$. A supported solution is a pair of
positive integers satisfying

$$ax^2-by^2=c,\qquad p\mid x\Longrightarrow p\mid a\quad(p\text{ prime}).$$

Take a fundamental solution of the norm-one Pell equation for $AB$.
The associated group acts on scaled coordinates $(fx,gy)$. For the unit
$u+v\sqrt{AB}$ the matrix of the action has rows $(u,Bv)$ and $(Av,u)$.
A chain here is an orbit under all integer powers of this fundamental unit.
Only orbits meeting the supported solutions enter the weighted count.

For a point in such an orbit put $G=\gcd(fx,gy)$. For each prime $p$ of $|c|$
write $l=v_p(a)$ and $e=v_p(|c|)$. Let $k(G)$ count those primes for which
$l$ is positive and even, $e\ge l$ and $e=2v_p(G)$.
Define $W_a(c)$ by multiplying the factors in this table.

| Condition | Local factor |
|---|---|
| $l=0$ | 2 |
| $l$ odd, or $0<e<l$ | 1 |
| $l>0$ even and $e\ge l$ and $e$ odd | $e-l+1$ |
| $l>0$ even and $e\ge l$ and $e$ even | $e-l+3$ |

Let $D(c)=1$ for odd $c$ and $D(c)=2$ for even $c$. The main conclusion is

$$\sum_{\text{represented orbits}}3^{k(G)}\le D(c)W_a(c).$$

There is a finite choice of representatives, and the bound holds for every
finite selection of supported points in pairwise distinct orbits. Also
$W_a(c)\le\tau(|c|)$. For squarefree $a$ it equals two to the power of the
number of primes dividing $c$ but not $a$.

The primitive case needs no support restriction. For coprime squarefree
coefficients $A,B$, any finite family of pairwise inequivalent positive
primitive solutions of $Ax^2-By^2=c$ has cardinality at most
$D(c)\,2^{\#\{p:p\mid c,\ p\nmid A\}}$.

## Proof and scope

The proof uses congruences to count orbits. Two positive integer solutions
$(X,Y)$ and $(U,V)$ of the normalized equation $AX^2-BY^2=c$ lie in the
same orbit exactly when $c \mid XV-UY$. For solutions $(x,y)$ and $(u,v)$
of $ax^2-by^2=c$, the corresponding points are $(fx,gy)$ and $(fu,gv)$.
The test in the original coordinates is therefore $c \mid fg(xv-uy)$.
The norm identities produce a unit relating the points when the determinant
condition holds. At odd primes a choice of sign controls the local determinant.
At 2 the two signs may lose one binary digit, accounting for $D(c)$.
Combining the local choices with valuations of the common divisor gives the
weighted product. This supplies a direct arithmetic bound in place of the
factor six in the chain-counting argument of
[Section 5 of the paper](https://github.com/Ranbaixin/pell-chain-bounds/blob/b3ff3dd096bdbc19cb2a7abcb9fcab51681b1b7b/PAPER.md).

The orbit bound is unconditional under the displayed arithmetic hypotheses.
A separate implication assumes at most $\omega(a)+100\cdot3^{k(G)}$
supported points in each represented orbit. Under this additional assumption
the solution count is at most $(\omega(a)+100)D(c)W_a(c)$.
The proof of the estimate within one orbit, the height estimate, and the
$p$-adic logarithm estimates in the paper remain outside the Lean development.

[DesmondMiles's question](https://mathoverflow.net/q/507680) asks for a
Størmer-type result with an arbitrary right-hand side. Controlling the number of
chains isolates the step needed to turn information within one chain into a
global count. The [unit-equation submission](https://github.com/lefttosolve2/open-math-agents/pull/299527)
concerns global solution bounds. A [separate reduction](https://github.com/lefttosolve2/open-math-agents/pull/301412)
splits off a family with a prime coefficient. No proof from either submission
is imported here. A classification of all supported solutions remains outside this formalization.

## Reproduction

Run `lake build Challenge Solution` and `lake comparator --config comparator.json`
with the pinned dependencies. The Challenge is a compact specification.
The Solution proves the selected claims without importing it.
OpenAI Codex assisted with the argument, formal proof, internal checks and writing.
No claim of priority or external peer review is made.
