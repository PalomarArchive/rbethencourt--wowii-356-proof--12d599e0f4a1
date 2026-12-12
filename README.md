# Proof of Written on the Wall II, Conjecture 356 (Lean 4)

**Author:** Ryan Bethencourt  
**Theorem:** `WOWII356.conjecture356` (matching `WrittenOnTheWallII.GraphConjecture356.conjecture356` in `google-deepmind/formal-conjectures`, commit `9c07ad104a66d835e6318480010d5c17f940adec`)  
**Lean Version:** `v4.35.0-rc2` (Mathlib `v4.35.0-rc2`)  
**Axioms:** `[propext, Classical.choice, Quot.sound]` (`0 sorry`, `0 native_decide`)

## Statement

For every finite tree $T$ on $n > 2$ vertices,
$$|C| \cdot \operatorname{dist}_{\operatorname{avg}}(L) \le \gamma_t(T),$$
where $C = T.\mathrm{center}$ is the center of $T$, $L = \{v \mid \deg_T(v) = 1\}$ is the set of leaves, $P = \{v \mid \operatorname{dist}(v, L) > 0\}$ is the set of non-leaf vertices, $\operatorname{dist}_{\operatorname{avg}}(L) = \frac{1}{|P|}\sum_{v \in P} \operatorname{dist}(v, L)$, and $\gamma_t(T)$ is the total domination number of $T$.

Equality is attained for every path $P_{4k}$ ($k \ge 1$), where $|C| = 2$, $\operatorname{dist}_{\operatorname{avg}}(L) = k$, and $\gamma_t(P_{4k}) = 2k$.

## Proof Architecture

We prove the strictly stronger universal tree bound
$$2 \cdot \operatorname{dist}_{\operatorname{avg}}(L) \le \left\lfloor \frac{\operatorname{diam}(T)}{2} \right\rfloor + 1 \le \gamma_t(T)$$
together with Jordan's bound $|C| \le 2$ via four modular lemmas in [`WOWII356/Proof.lean`](WOWII356/Proof.lean):

1. **Diameter–Total Domination (`diam_add_one_le_two_mul_totalDom`):** Along a diametral path $p$ of length $D = \operatorname{diam}(T)$, every vertex of $T$ has at most $2$ neighbors on $p$, while every vertex of $p$ has at least one neighbor in any total dominating set $D_{\min}$. Double counting yields $D + 1 \le 2 \gamma_t(T)$, hence $\lfloor D/2 \rfloor + 1 \le \gamma_t(T)$.
2. **Diametral Path Projection & Jordan Center (`exists_proj_on_path`, `center_ncard_le_two_and_depth_le`):** Let $r = \lfloor D/2 \rfloor$, $m_0 = p_r$, $m_1 = p_{D-r}$, and $\operatorname{depth}(x) = \min(\operatorname{dist}(x, m_0), \operatorname{dist}(x, m_1))$. Projecting any vertex $x$ onto $p$ proves both $T.\mathrm{center} \subseteq \{m_0, m_1\}$ ($|C| \le 2$) and $\operatorname{depth}(x) \le r$ simultaneously for even and odd diameters.
3. **Downward Leaf-Distance Monotonicity (`unique_parent_of_depth`, `downDist`):** Defining $\operatorname{downDist}(v)$ recursively on $r - \operatorname{depth}(v)$ as $0$ at leaves and $1 + \min_{u \in \mathrm{children}(v)} \operatorname{downDist}(u)$ at internal vertices gives $\operatorname{dist}(v, L) \le \operatorname{downDist}(v) \le r$ and an injective argmin-child map from level $k+1$ to level $k$, forcing antitone level sizes $|\{v \in P : \operatorname{downDist}(v) = k+1\}| \le |\{v \in P : \operatorname{downDist}(v) = k\}|$.
4. **Chebyshev Pairing (`chebyshev_antitone_sum`):** Any antitone sequence $n_1 \ge \dots \ge n_r$ satisfies $2 \sum_{k=1}^r k n_k \le (r + 1) \sum_{k=1}^r n_k$. Combining this with Step 3 ($\operatorname{dist}(v, L) \le \operatorname{downDist}(v)$) and Step 1 ($r + 1 \le \gamma_t(T)$) yields
   $$2 \sum_{v \in P} \operatorname{dist}(v, L) \le 2 \sum_{v \in P} \operatorname{downDist}(v) \le (r + 1)|P| \le \gamma_t(T)|P|.$$
   Dividing by $|P| > 0$ and applying $|C| \le 2$ from Step 2 gives $|C| \cdot \operatorname{dist}_{\operatorname{avg}}(L) \le 2 \cdot \operatorname{dist}_{\operatorname{avg}}(L) \le \gamma_t(T)$.

## Verification

Checked locally with `lake build`, `#print axioms`, and `scripts/verify-comparator.sh` (Comparator running Lean 4 kernel, `con-ron`, and `NanoDa` as configured in `comparator.json`):

```bash
lake build
lake env lean --stdin <<< 'import Solution
#print axioms WOWII356.conjecture356'
./scripts/verify-comparator.sh
```
