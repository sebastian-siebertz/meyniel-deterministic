# Meyniel’s conjecture up to a logarithmic factor in Lean

For a finite connected simple graph on $n\ge2$ vertices, the theorem
[`Pursuit.meyniel_logarithmic`](MeynielLog.lean) proves

$$
 c(G)\le \sqrt n\,\ln n+99000(\ln n)^2 .
$$

The result has leading constant one, and `Real.log` is the natural logarithm.
The constant 99000 is a convenient upper estimate. The preceding theorem
`winningTeam` constructs an existence proof for a winning team of size at most
$\sqrt n\,\ln n+11000(1+\ln n)^2$. In particular the set in the definition
of the cop number is nonempty.

**Scope.** The project formalizes Theorem 1 of the paper. The cops choose
one destination at a time, keeping a sum of exponentials from increasing.
The proof has no assumptions from the literature and no project axioms. The
only axioms reported by Lean are `propext`, `Classical.choice` and `Quot.sound`.
The full $O(\sqrt n)$ conjecture remains open in this work.

## Reproducing the checks

This directory is a Lake project. It specifies Lean 4.37.1 and pins Mathlib and
its dependencies in [lake-manifest.json](lake-manifest.json). With this
toolchain and access to the dependencies, run the following from this directory.

```sh
./verify.sh
```

This builds the project, checks a [separate client](Check.lean), prints the
axioms, replays the ten project modules with Lean's kernel, exports the
theorem and its dependencies, and replays the export in an empty environment.
For an additional check using the external type checker Nanoda, use
`./verify.sh --nanoda`. If needed, set `NANODA` to the absolute path of
`nanoda_bin`. The [configuration](nanoda.json) allows only the three axioms above.

To reuse an existing matching Lake package directory offline, set
`MEYNIEL_PACKAGES` to the absolute path of its `.lake/packages` directory.
The script then builds the project in a temporary directory, using the
existing packages. With a normal build the export is in
`.lake/audit/theorem.ndjson`. A separate compressed copy is supplied with
the paper. With Lean installed, one can replay that copy without downloading
Mathlib. Run `./replay.sh` from the extracted Lean directory to check the export,
or `./replay.sh --nanoda` for both checkers. This checks the bundled proof
object. Use `./verify.sh` to rebuild from the Lean sources.

For the recorded run, see [verification.txt](verification.txt).

## Which game does Lean check?

Start with the definitions at the top of [MeynielLog.lean](MeynielLog.lean).
A team is a list of positions, allowing repetitions. Each cop may stay or
use one edge. The predicate `List.Forall₂` pairs old and new positions in
order, so no cop can appear or disappear. The team chooses its initial
list before the robber chooses a starting vertex. In `CatchesWithin`,
the cops move first. Capture is tested at the current position and after
the cops move. A robber moving onto a cop is caught at the next test,
including at time zero of the remaining game.

The proof makes the cops wait on their first move and then asks them to
meet the robber at a specified final time. In the auxiliary game, `Escape`
asks if the robber can avoid that last meeting. Its quantifiers are an
existential choice of the robber's next move followed by all possible
replies of the cops. The lemma `ordinary` converts failure of escape into
an ordinary winning strategy. The lemma `commonTime` obtains a common
travel time $d$ from connectedness. We may pad any shorter walk by waiting.

## How to read the proof

### 1. One cop and two starting orders

In [Basic.lean](MeynielLog/Basic.lean), fix the number of rounds left.
Let $H(x,b)$ be the set of vectors $g$ satisfying `Good`, where the
robber is at $x$ and the cop is at $b$. Each entry lies between zero and
one. It describes how much the cop can contribute towards meeting the
robber at a particular last vertex. With no moves left, if $x\ne b$,
we require $g_x=0$.

Here is the rule for one more round. After any robber move to $y$,
give the possible last vertices arbitrary nonnegative weights $w_j$,
zero outside the vertices still reachable from $y$. The cop can move
to some $c$ with a new vector $f\in H(y,c)$, one round shorter, such that
$w\cdot f\ge w\cdot g$. In Lean the definition uses all upper bounds
on the new score. Compactness gives a maximizing reply in `response`.

The key observation is `polar`. If $w$ is supported on vertices reachable
from $b$ and $w\cdot f\le D$ for every $f\in H(b,x)$, where $D>0$, then
the vector $\min(1,w/D)$ belongs to $H(x,b)$. The proof is by induction.
For any move $x\to y$, take a test vector $t$ for the shorter game.
If every reply from $b$ scores at most $E>0$ against $t$, the induction
hypothesis gives the vector $\min(1,t/E)$ after every move from $b$,
by replying with $x\to y$ in the reversed game. A cop can also just walk
to any reachable destination. Thus $t_j\le E$ wherever $w_j>0$, so that
$w\cdot t\le DE$. This verifies the defining test. As a consequence, the
two maximum scores for starting orders $(x,b)$ and $(b,x)$, with respective
weights $w,t$ supported on reachable last vertices, have product at least
$w\cdot t$. This is `exchange`.

### 2. A group can make one promise for every possible arrival

Fix a positive vector $u$ of Euclidean norm at most one. For example, we
start with every entry equal to $1/\sqrt n$. The group of $k$ cops
chooses its destinations before it knows the robber's arrival vertex $x$.
There will be at least $d$ rounds left after arrival. For every $x$ the
group provides a vector $c_x$ of total contributions and a positive vector
$v_x$ of norm at most one such that, for every last vertex $j$,

$$
 (9k-8\ln n)u_j\le c_{xj}+8k v_{xj}.
$$

This is `batch` in [Batch.lean](MeynielLog/Batch.lean). The second term
is what we will ask the next group to supply. To see the logarithm,
start every pair $(x,j)$ with weight one. When adding a cop, multiply
its weight by

$$
 \exp\left(\frac{9u_j-8p_{xj}-g_{xj}}{4u_j}\right).
$$

Here $p_x$ is a positive unit vector and $g_x$ is a legal one-cop vector
for the chosen destination. The lemma `action` keeps the sum of all
weights from increasing. Hence every final weight is at most $n^2$.
Taking logarithms, summing the vectors $g_x$ and averaging the vectors
$p_x$ gives the displayed inequality.

### 3. Why one destination works for the whole table

[Step.lean](MeynielLog/Step.lean) proves the comparison used in Section 7.
Write $W_{xj}$ for the current weight and $r_{xj}=W_{xj}/(4u_j)$.
For every $x$ choose $p_x$ and a number $a_x>0$ satisfying

$$
 r_{xj}\exp\left(\frac{8(u_j-p_{xj})}{4u_j}\right)=a_xp_{xj}.
$$

For each candidate destination $b$, choose $g_{xb}\in H(x,b)$ maximizing
the scalar product with the weights

$$
 w_{xbj}=p_{xj}\exp\left(\frac{u_j-g_{xbj}}{4u_j}\right).
$$

Both choices look circular. In fact they are ordinary minimizations.
For $F_j(z)=A_j\exp(-z_j/s_j)$ with $A_j,s_j>0$, minimize
$\sum_j s_j F_j(z)$ on a compact convex set. At a minimum $z$,
the derivative towards every other point is nonnegative, so $z$
maximizes the scalar product with $F(z)$. The proof of `variational`
in [Basic.lean](MeynielLog/Basic.lean) gives an elementary bound on the
remainder for a short segment. We use the positive part of the unit ball
for the first choice, with $s_j=u_j/2$, and the set of one-cop vectors
for the second, with $s_j=4u_j$. The maximizing direction on the ball
is worked out in [Ball.lean](MeynielLog/Ball.lean).

To compare two orders, put

$$
 S_{xb}=\langle w_{xb},g_{xb}\rangle+
 \sum_j u_j\left(-w_{xbj}+2(\sqrt{w_{xbj}}-\sqrt{u_j})^2\right).
$$

The exchange inequality, the arithmetic and geometric mean inequality,
and Cauchy–Schwarz show that the two scalar products for the orders
$(x,b)$ and $(b,x)$ add up to at least
$2\sum_j u_j\sqrt{w_{xbj}w_{bxj}}$. After including the other terms,
the lower bound becomes a sum of squares,

$$
 S_{xb}+S_{bx}\ge
 \sum_j u_j(\sqrt{w_{xbj}}+\sqrt{w_{bxj}}-2\sqrt{u_j})^2.
$$

Weight the pair by $a_xa_b$ and sum. There must be a single $b$ with
$\sum_x a_x S_{xb}\ge0$. This explains the choice of destination.

The remaining step is to check that the decrease of the weight in row
$x$ is at least $a_x S_{xb}$. [Scalar.lean](MeynielLog/Scalar.lean)
does this one coordinate at a time. Write $p=p_{xj}$, $g=g_{xbj}$,
$u=u_j$ and $t=\exp((u-g)/(8u))$, so $w_{xbj}=pt^2$. The two main
estimates are

$$
 t^2(g-u)+4u(t-1)^2\le4u(1-t^2),
 \qquad
 2u(\sqrt p\,t-\sqrt u)^2\le4(p-u)^2+4up(t-1)^2.
$$

The first follows from $1+z\le e^z$, and the second from squaring a sum
of two differences. Combining them with the equation for $a_xp_{xj}$
leaves an extra term $4a_x(p_{xj}^2-u_j^2)$ in the lower bound. Its sum
over $j$ is nonnegative. [Pair.lean](MeynielLog/Pair.lean) checks both
the row estimate and the sum of squares. This completes the proof that
the total weight never increases.

### 4. Legal play and the final bound

For active cops, use the product $q_j=\prod_i(1-g_{ij})$. With
nonnegative prices $w_j$, the cops can keep $\sum_j w_jq_j$ from
increasing. After the robber moves, discard prices of vertices that
have become unreachable. Then update the cops one by one, using the
product of the other factors times the price as the test for the
current cop. All these moves can be made in the same round.
[Play.lean](MeynielLog/Play.lean) checks this while a new group is
travelling. When that group arrives, its product is at most
$\exp(-c_{xj})$ at $j$, so we may multiply the price by $\exp(c_{xj})$.
At the very end, escaping at $j$ forces every factor there to be one.

[Schedule.lean](MeynielLog/Schedule.lean) starts a stage with a desired
contribution $Ru_j$ at each vertex. Write $L=\ln n$. The choice

$$
 k=\lceil R/9+16(L+1)\rceil,\qquad
 S=\min(16R/17,8k)
$$

gives $Ru_j\le c_{xj}+Sv_{xj}$ and $k+S\le R+153(L+1)$. Now use $S$
as the next value of $R$ and $v_x$ as the next vector. After $h$ groups
the remaining contribution is at most $R\exp(-h/17)$, while the total
number of cops is at most $R+153h(L+1)$.

Finally, [Bound.lean](MeynielLog/Bound.lean) takes
$R=\sqrt n\,L+1$ and $h=\lceil68(L+1)\rceil$. With initial prices one
and $u_j=1/\sqrt n$, escape would imply

$$
 \exp(R/\sqrt n)\le n\exp(R\exp(-h/17)).
$$

The chosen parameters give the strict reverse inequality. This proves
the existence of the winning team. For $n\ge2$ we have $\ln n\ge1/2$,
so the estimate with $(1+\ln n)^2$ gives the stated bound.
