module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Diam
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Set.Card

/-!
# Advertised Statement: Written on the Wall II, Conjecture 356

For every finite tree $T$ on $n > 2$ vertices,
$$|C| \cdot \mathrm{dist}_{\mathrm{avg}}(L) \le \gamma_t(T),$$
where $C = T.\mathrm{center}$ is the center of $T$, $L = \{v \mid \deg_T(v) = 1\}$ is the set of
leaves of $T$, $P = \{v \mid 0 < \mathrm{dist}(v, L)\}$ is the set of vertices at positive distance
from $L$, $\mathrm{dist}_{\mathrm{avg}}(L) = \frac{1}{|P|} \sum_{v \in P} \mathrm{dist}(v, L)$, and
$\gamma_t(T)$ is the total domination number of $T$.

*Source:* E. DeLaViña, *Written on the Wall II: Conjectures of Graffiti.pc* (Conjecture 356),
and Google DeepMind `formal-conjectures` commit `9c07ad104a66d835e6318480010d5c17f940adec`
(`FormalConjectures.WrittenOnTheWallII.GraphConjecture356`).
-/

@[expose] public section

namespace WOWII356

open SimpleGraph

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Distance from a vertex to a finite set. -/
noncomputable def distToSet (G : SimpleGraph α) (v : α) (S : Set α) : ℕ :=
  open scoped Classical in
  if h : S.toFinset.Nonempty then
    (S.toFinset.image (fun s => G.dist v s)).min' (Finset.Nonempty.image h _)
  else 0

/-- A set `D` is a total dominating set if every vertex is adjacent to a vertex in `D`. -/
def IsTotalDominating (G : SimpleGraph α) (D : Set α) : Prop :=
  ∀ v, ∃ w ∈ D, G.Adj v w

/-- An `n`-total dominating set is a total dominating set with `n` vertices. -/
@[mk_iff]
structure IsTotalNDominatingSet (G : SimpleGraph α) (n : ℕ) (D : Finset α) : Prop where
  isTotalDominating : IsTotalDominating G D
  card_eq : D.card = n

/-- The total domination number of `G`. -/
noncomputable def totalDominationNumber (G : SimpleGraph α) : ℕ :=
  sInf {n | ∃ D : Finset α, IsTotalNDominatingSet G n D}

theorem conjecture356 (T : SimpleGraph α) [DecidableRel T.Adj] (hT : T.IsTree)
    (hn : 2 < Fintype.card α) :
    let L : Set α := {v | T.degree v = 1}
    let P := Finset.univ.filter fun v => 0 < distToSet T v L
    (T.center.ncard : ℝ) * ((∑ v ∈ P, distToSet T v L : ℕ) : ℝ) / P.card ≤
      totalDominationNumber T := by
  sorry

end WOWII356
