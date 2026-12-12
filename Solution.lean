module

public import WOWII356

@[expose] public section

/-!
# Proved Solution: Written on the Wall II, Conjecture 356

This module connects `WOWII356.conjecture356` to its kernel-verified proof in `WOWII356.Proof`.
-/

open SimpleGraph

theorem WOWII356.conjecture356 {α : Type*} [Fintype α] [DecidableEq α]
    (T : SimpleGraph α) [DecidableRel T.Adj] (hT : T.IsTree)
    (hn : 2 < Fintype.card α) :
    let L : Set α := {v | T.degree v = 1}
    let P := Finset.univ.filter fun v => 0 < distToSet T v L
    (T.center.ncard : ℝ) * ((∑ v ∈ P, distToSet T v L : ℕ) : ℝ) / P.card ≤
      totalDominationNumber T :=
  WOWII356.conjecture356_proof T hT hn
