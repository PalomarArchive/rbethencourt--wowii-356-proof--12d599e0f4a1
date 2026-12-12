module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Diam
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Data.Set.Card
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import WOWII356.Defs

@[expose] public section

namespace WOWII356

open SimpleGraph

/-! ### Section 1: Basic tree distance, path, and diameter helpers -/

private lemma edist_eq_coe_dist {α : Type*} {T : SimpleGraph α} (hconn : T.Connected) (u v : α) :
    T.edist u v = (T.dist u v : ℕ∞) := by
  have hne : T.edist u v ≠ ⊤ := edist_ne_top_iff_reachable.mpr (hconn u v)
  rw [← ENat.natCast_toNat hne, SimpleGraph.dist]

private lemma tree_dist_triangle {α : Type*} {T : SimpleGraph α} (hT : T.IsTree) (a b c : α) :
    T.dist a c ≤ T.dist a b + T.dist b c := by
  obtain ⟨p, _, hp⟩ := hT.connected.exists_path_of_dist a b
  obtain ⟨q, _, hq⟩ := hT.connected.exists_path_of_dist b c
  have hle := T.dist_le (p.append q)
  rw [Walk.length_append, hp, hq] at hle
  exact hle

private lemma isPath_length_eq_dist {α : Type*} {T : SimpleGraph α} (hT : T.IsTree) {u v : α}
    {q : T.Walk u v} (hq : q.IsPath) : q.length = T.dist u v := by
  obtain ⟨q', hq', hlen⟩ := hT.connected.exists_path_of_dist u v
  obtain ⟨_, _, huniq⟩ := hT.existsUnique_path u v
  have heq : q = q' := (huniq q hq).trans (huniq q' hq').symm
  rw [heq, hlen]

private lemma dist_adj_diff_one {α : Type*} [DecidableEq α] {T : SimpleGraph α}
    (hT : T.IsTree) (c x y : α) (hxy : T.Adj x y) :
    T.dist c x + 1 = T.dist c y ∨ T.dist c y + 1 = T.dist c x := by
  obtain ⟨px, hpx, _⟩ := hT.existsUnique_path c x
  have hdx : px.length = T.dist c x := isPath_length_eq_dist hT hpx
  by_cases hy : y ∈ px.support
  · have hq : (px.takeUntil y hy).IsPath := hpx.takeUntil hy
    have hxq : x ∉ (px.takeUntil y hy).support := by
      intro hxmem
      have hspec : (px.takeUntil y hy).append (px.dropUntil y hy) = px := Walk.take_spec px hy
      have hlen_lt : (px.takeUntil y hy).length < px.length := by
        have hle : (px.takeUntil y hy).length ≤ px.length := by
          have := congrArg Walk.length hspec
          rw [Walk.length_append] at this
          omega
        by_contra hge
        have hdrop_len : (px.dropUntil y hy).length = 0 := by
          have := congrArg Walk.length hspec
          rw [Walk.length_append] at this
          omega
        have : y = x := Walk.eq_of_length_eq_zero hdrop_len
        exact hxy.ne this.symm
      obtain ⟨i, hi, hix⟩ := List.mem_iff_getElem.mp hxmem
      have hi_le : i ≤ (px.takeUntil y hy).length := by
        rw [Walk.length_support] at hi; omega
      have hget1 : (px.takeUntil y hy).getVert i = x := by
        rw [← Walk.support_getElem_eq_getVert _ hi, hix]
      have hget2 : px.getVert i = x := by
        rw [← hspec, Walk.getVert_append]
        by_cases hlt : i < (px.takeUntil y hy).length
        · simp [hlt, hget1]
        · have heq_i : i = (px.takeUntil y hy).length := by omega
          have h1 : (px.takeUntil y hy).getVert (px.takeUntil y hy).length = y := Walk.getVert_length _
          have hyx : y = x := h1.symm.trans (heq_i ▸ hget1)
          exact (hxy.ne hyx.symm).elim
      have hget3 : px.getVert px.length = x := Walk.getVert_length px
      have hi_lt : i < px.support.length := by rw [Walk.length_support]; omega
      have hlen_lt_supp : px.length < px.support.length := by rw [Walk.length_support]; omega
      have heq_idx : (⟨i, hi_lt⟩ : Fin px.support.length) = ⟨px.length, hlen_lt_supp⟩ := by
        apply hpx.support_nodup.injective_get
        simp [Walk.support_getElem_eq_getVert, hget2, hget3]
      have : i = px.length := congrArg Fin.val heq_idx
      omega
    have hcat : ((px.takeUntil y hy).concat hxy.symm).IsPath := hq.concat hxq hxy.symm
    have hd1 := isPath_length_eq_dist hT hcat
    have hd2 := isPath_length_eq_dist hT hq
    rw [Walk.length_concat] at hd1
    right; omega
  · have hcat : (px.concat hxy).IsPath := hpx.concat hy hxy
    have hd1 := isPath_length_eq_dist hT hcat
    rw [Walk.length_concat] at hd1
    left; omega

private lemma exists_diam_path {α : Type*} [Fintype α] [DecidableEq α] {T : SimpleGraph α}
    (hT : T.IsTree) (hn : 2 < Fintype.card α) :
    ∃ (u₀ w₀ : α) (p : T.Walk u₀ w₀),
      p.IsPath ∧ p.length = T.diam ∧ (∀ x y : α, T.dist x y ≤ T.diam) ∧ 2 ≤ T.diam := by
  have : Nonempty α := Fintype.card_pos_iff.mp (by omega)
  have : Nontrivial α := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hdiam_ne_top : T.ediam ≠ ⊤ := by
    intro htop
    have hrad := (ediam_eq_top_iff_radius_eq_top (G := T)).mp htop
    exact (radius_ne_top_iff.mpr hT.connected) hrad
  obtain ⟨u₀, w₀, huw⟩ := T.exists_edist_eq_ediam_of_ne_top hdiam_ne_top
  obtain ⟨p, hp, _⟩ := hT.existsUnique_path u₀ w₀
  have hediam_eq : T.ediam = (T.diam : ℕ∞) := by
    change T.ediam = (T.ediam.toNat : ℕ∞)
    exact (ENat.natCast_toNat hdiam_ne_top).symm
  have hdist_diam : T.dist u₀ w₀ = T.diam := by
    have h1 := edist_eq_coe_dist hT.connected u₀ w₀
    rw [h1, hediam_eq] at huw
    exact Nat.cast_injective huw
  have hle : ∀ x y : α, T.dist x y ≤ T.diam := by
    intro x y
    have h1 : T.edist x y ≤ T.ediam := edist_le_ediam
    rw [edist_eq_coe_dist hT.connected x y, hediam_eq] at h1
    exact Nat.cast_le.mp h1
  have htwo : 2 ≤ T.diam := by
    by_contra hlt
    have hdiam_le : T.diam ≤ 1 := by omega
    obtain ⟨a, b, c, hab, hac, hbc⟩ : ∃ a b c : α, a ≠ b ∧ a ≠ c ∧ b ≠ c := by
      have hcard : 2 < (Finset.univ : Finset α).card := by simpa using hn
      obtain ⟨a, _⟩ := Finset.card_pos.mp (by omega : 0 < (Finset.univ : Finset α).card)
      have h1 : 1 < (Finset.univ.erase a).card := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ a)]; omega
      obtain ⟨b, hb⟩ := Finset.card_pos.mp (by omega : 0 < (Finset.univ.erase a).card)
      have h2 : 0 < ((Finset.univ.erase a).erase b).card := by
        rw [Finset.card_erase_of_mem hb]; omega
      obtain ⟨c, hc⟩ := Finset.card_pos.mp h2
      simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hb hc
      exact ⟨a, b, c, hb.symm, hc.2.symm, hc.1.symm⟩
    have adj_of_ne : ∀ x y : α, x ≠ y → T.Adj x y := by
      intro x y hxy
      have h1 : T.dist x y ≤ 1 := (hle x y).trans hdiam_le
      have hpos : 0 < T.dist x y := (hT.connected x y).pos_dist_of_ne hxy
      exact dist_eq_one_iff_adj.mp (by omega)
    have hadj_ab := adj_of_ne a b hab
    have hadj_bc := adj_of_ne b c hbc
    have hadj_ca := adj_of_ne c a hac.symm
    let cyc : T.Walk a a := Walk.cons hadj_ab (Walk.cons hadj_bc (Walk.cons hadj_ca Walk.nil))
    have hcyc : cyc.IsCycle := by
      rw [Walk.cons_isCycle_iff]
      refine ⟨(Walk.IsPath.nil.cons (by simp [hadj_ca.ne])).cons (by simp [hab.symm, hbc]), ?_⟩
      simp [Sym2.eq, Sym2.rel_iff', hab, hac, hbc]
    exact hT.isAcyclic cyc hcyc
  exact ⟨u₀, w₀, p, hp, (isPath_length_eq_dist hT hp).trans hdist_diam, hle, htwo⟩

/-! ### Section 2: Diameter vs. Total Domination Number -/

private lemma path_dist_getVert {α : Type*} {T : SimpleGraph α} (hT : T.IsTree) {u₀ w₀ : α}
    {p : T.Walk u₀ w₀} (hp : p.IsPath) {i j : ℕ} (hi : i ≤ p.length) (hj : j ≤ p.length) :
    T.dist (p.getVert i) (p.getVert j) = if i ≤ j then j - i else i - j := by
  have hsub : ∀ {a b : ℕ}, a ≤ b → b ≤ p.length →
      T.dist (p.getVert a) (p.getVert b) = b - a := by
    intro a b hab hb
    let q := (p.drop a).take (b - a)
    have hq_path : q.IsPath :=
      Walk.isPath_of_isSubwalk (Walk.isSubwalk_take _ _)
        (Walk.isPath_of_isSubwalk (Walk.isSubwalk_drop p a) hp)
    have hq_len : q.length = b - a := by
      dsimp [q]
      rw [Walk.take_length, Walk.drop_length]
      omega
    have hend : (p.drop a).getVert (b - a) = p.getVert b := by
      rw [Walk.drop_getVert]
      congr 1; omega
    have hdist := isPath_length_eq_dist hT hq_path
    rw [hq_len] at hdist
    simpa [hend] using hdist.symm
  split_ifs with hij
  · exact hsub hij hj
  · rw [dist_comm]
    exact hsub (by omega) hi

private lemma path_filter_adj_card_le_two {α : Type*} [DecidableEq α] {T : SimpleGraph α}
    [DecidableRel T.Adj] (hT : T.IsTree) {u₀ w₀ : α}
    {p : T.Walk u₀ w₀} (hp : p.IsPath) (w : α) :
    (p.support.toFinset.filter (T.Adj w)).card ≤ 2 := by
  let S := p.support.toFinset.filter (T.Adj w)
  by_cases hle1 : S.card ≤ 1
  · exact hle1.trans (by omega)
  · have htwo : 1 < S.card := by omega
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp htwo
    simp only [S, Finset.mem_filter, List.mem_toFinset] at ha hb
    have hwp : w ∈ p.support := by
      obtain ⟨ia, hia, haeq⟩ := List.mem_iff_getElem.mp ha.1
      obtain ⟨ib, hib, hbeq⟩ := List.mem_iff_getElem.mp hb.1
      have hia_le : ia ≤ p.length := by rw [Walk.length_support] at hia; omega
      have hib_le : ib ≤ p.length := by rw [Walk.length_support] at hib; omega
      have hga : p.getVert ia = a := by rw [← p.support_getElem_eq_getVert hia, haeq]
      have hgb : p.getVert ib = b := by rw [← p.support_getElem_eq_getVert hib, hbeq]
      have hpath_ab : (Walk.cons ha.2.symm (Walk.cons hb.2 Walk.nil)).IsPath := by
        refine (Walk.IsPath.nil.cons ?_).cons ?_
        · simp [hb.2.ne]
        · simp [ha.2.ne.symm, hab]
      have hdist_ab : T.dist a b = 2 := (isPath_length_eq_dist hT hpath_ab).symm
      have hdist_idx := path_dist_getVert hT hp hia_le hib_le
      rw [hga, hgb, hdist_ab] at hdist_idx
      have hdiff : (ia + 2 = ib) ∨ (ib + 2 = ia) := by split_ifs at hdist_idx <;> omega
      rcases hdiff with h1 | h2
      · let mid := p.getVert (ia + 1)
        have h1_adj : T.Adj a mid := by
          rw [← hga]; exact p.adj_getVert_succ (by omega)
        have h2_adj : T.Adj mid b := by
          rw [← hgb, ← h1]; exact p.adj_getVert_succ (by omega)
        have hpath_mid : (Walk.cons h1_adj (Walk.cons h2_adj Walk.nil)).IsPath := by
          refine (Walk.IsPath.nil.cons ?_).cons ?_
          · simp [h2_adj.ne]
          · simp [h1_adj.ne, hab]
        obtain ⟨_, _, huniq⟩ := hT.existsUnique_path a b
        have heq := (huniq _ hpath_ab).trans (huniq _ hpath_mid).symm
        have hwmid : w = mid := by
          have := congrArg (fun q => q.getVert 1) heq
          simpa using this
        rw [hwmid]; exact Walk.getVert_mem_support p (ia + 1)
      · let mid := p.getVert (ib + 1)
        have h1_adj : T.Adj b mid := by
          rw [← hgb]; exact p.adj_getVert_succ (by omega)
        have h2_adj : T.Adj mid a := by
          rw [← hga, ← h2]; exact p.adj_getVert_succ (by omega)
        have hpath_mid : (Walk.cons h1_adj (Walk.cons h2_adj Walk.nil)).IsPath := by
          refine (Walk.IsPath.nil.cons ?_).cons ?_
          · simp [h2_adj.ne]
          · simp [h1_adj.ne, hab.symm]
        have hpath_ba : (Walk.cons hb.2.symm (Walk.cons ha.2 Walk.nil)).IsPath := by
          refine (Walk.IsPath.nil.cons ?_).cons ?_
          · simp [ha.2.ne]
          · simp [hb.2.ne.symm, hab.symm]
        obtain ⟨_, _, huniq⟩ := hT.existsUnique_path b a
        have heq := (huniq _ hpath_ba).trans (huniq _ hpath_mid).symm
        have hwmid : w = mid := by
          have := congrArg (fun q => q.getVert 1) heq
          simpa using this
        rw [hwmid]; exact Walk.getVert_mem_support p (ib + 1)
    obtain ⟨iw, hiw, hweq⟩ := List.mem_iff_getElem.mp hwp
    have hiw_le : iw ≤ p.length := by rw [Walk.length_support] at hiw; omega
    have hgw : p.getVert iw = w := by rw [← p.support_getElem_eq_getVert hiw, hweq]
    have hsub : S ⊆ ({p.getVert (iw - 1), p.getVert (iw + 1)} : Finset α) := by
      intro x hx
      simp only [S, Finset.mem_filter, List.mem_toFinset] at hx
      obtain ⟨ix, hix, hxeq⟩ := List.mem_iff_getElem.mp hx.1
      have hix_le : ix ≤ p.length := by rw [Walk.length_support] at hix; omega
      have hgx : p.getVert ix = x := by rw [← p.support_getElem_eq_getVert hix, hxeq]
      have hd1 : T.dist w x = 1 := dist_eq_one_iff_adj.mpr hx.2
      have hdi := path_dist_getVert hT hp hiw_le hix_le
      rw [hgw, hgx, hd1] at hdi
      have hix_cases : ix = iw - 1 ∨ ix = iw + 1 := by split_ifs at hdi <;> omega
      rcases hix_cases with rfl | rfl <;> simp [hgx]
    exact (Finset.card_le_card hsub).trans Finset.card_le_two

private lemma diam_add_one_le_two_mul_totalDom {α : Type*} [Fintype α] [DecidableEq α]
    {T : SimpleGraph α} [DecidableRel T.Adj] (hT : T.IsTree) (hn : 2 < Fintype.card α) :
    T.diam + 1 ≤ 2 * totalDominationNumber T := by
  have : Nonempty α := Fintype.card_pos_iff.mp (by omega)
  have : Nontrivial α := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨u₀, w₀, p, hp, hplen, _, _⟩ := exists_diam_path hT hn
  have hne : {n | ∃ D : Finset α, IsTotalNDominatingSet T n D}.Nonempty := by
    refine ⟨Fintype.card α, Finset.univ, ?_, Finset.card_univ⟩
    intro v
    obtain ⟨w, hvw⟩ := exists_ne v
    obtain ⟨q⟩ := hT.connected v w
    have hq_ne : ¬q.Nil := fun hnil => hvw (Walk.Nil.eq hnil).symm
    exact ⟨q.snd, Finset.mem_coe.mpr (Finset.mem_univ _), q.adj_snd hq_ne⟩
  obtain ⟨D, hDtot, hDcard⟩ := Nat.sInf_mem hne
  let Sp : Finset α := p.support.toFinset
  have hSp_card : Sp.card = T.diam + 1 := by
    rw [List.toFinset_card_of_nodup hp.support_nodup, Walk.length_support, hplen]
  have hstep1 : Sp.card ≤ ∑ v ∈ Sp, (D.filter (T.Adj v)).card := by
    calc Sp.card = ∑ _v ∈ Sp, 1 := by simp
      _ ≤ ∑ v ∈ Sp, (D.filter (T.Adj v)).card := by
        apply Finset.sum_le_sum
        intro v _
        obtain ⟨w, hwD, hvw⟩ := hDtot v
        exact Finset.card_pos.mpr ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_coe.mp hwD, hvw⟩⟩
  have hswap : ∑ v ∈ Sp, (D.filter (T.Adj v)).card = ∑ w ∈ D, (Sp.filter (T.Adj w)).card := by
    simp only [Finset.card_filter]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro w _
    apply Finset.sum_congr rfl
    intro v _
    simp only [T.adj_comm]
  have hstep2 : ∑ w ∈ D, (Sp.filter (T.Adj w)).card ≤ 2 * D.card := by
    calc ∑ w ∈ D, (Sp.filter (T.Adj w)).card
        ≤ ∑ _w ∈ D, 2 := Finset.sum_le_sum fun w _ => path_filter_adj_card_le_two hT hp w
      _ = 2 * D.card := by simp [mul_comm]
  have : Sp.card ≤ 2 * D.card := by omega
  rw [hSp_card, hDcard] at this
  exact this

/-! ### Section 3: Tree projection onto a diametral path, center bound, and unified depth -/

private lemma exists_proj_on_path {α : Type*} [DecidableEq α] {T : SimpleGraph α}
    (hT : T.IsTree) {u₀ w₀ : α} {p : T.Walk u₀ w₀} (hp : p.IsPath) (x : α) :
    ∃ j ≤ p.length, ∀ k ≤ p.length,
      T.dist x (p.getVert k) = T.dist x (p.getVert j) + (if j ≤ k then k - j else j - k) := by
  obtain ⟨q, hq, _⟩ := hT.existsUnique_path x u₀
  have hex : ∃ i ≤ q.length, q.getVert i ∈ p.support :=
    ⟨q.length, le_rfl, by rw [Walk.getVert_length]; exact Walk.start_mem_support p⟩
  let i₀ := Nat.find hex
  have hi₀_spec : i₀ ≤ q.length ∧ q.getVert i₀ ∈ p.support := Nat.find_spec hex
  have hi₀_min : ∀ m < i₀, q.getVert m ∉ p.support := by
    intro m hm
    have hnot := Nat.find_min hex hm
    push Not at hnot
    exact hnot (by omega)
  obtain ⟨j, hj_lt, hjeq⟩ := List.mem_iff_getElem.mp hi₀_spec.2
  have hj_le : j ≤ p.length := by rw [Walk.length_support] at hj_lt; omega
  have hgj : p.getVert j = q.getVert i₀ := by rw [← p.support_getElem_eq_getVert hj_lt, hjeq]
  let q₁ : T.Walk x (q.getVert i₀) := q.take i₀
  have hq₁_path : q₁.IsPath := Walk.isPath_of_isSubwalk (Walk.isSubwalk_take q i₀) hq
  have hq₁_len : q₁.length = i₀ := by simp [q₁, Walk.take_length, hi₀_spec.1]
  have hq₁_dist : T.dist x (p.getVert j) = i₀ := by
    rw [hgj, ← isPath_length_eq_dist hT hq₁_path, hq₁_len]
  have hq₁_disj : ∀ z ∈ q₁.support, z ∈ p.support → z = q.getVert i₀ := by
    intro z hz1 hzp
    obtain ⟨m, hm, hzm⟩ := List.mem_iff_getElem.mp hz1
    have hm_le : m ≤ q₁.length := by rw [Walk.length_support] at hm; omega
    have hget : q₁.getVert m = z := by rw [← q₁.support_getElem_eq_getVert hm, hzm]
    have hget_q : q.getVert m = z := by
      have := Walk.take_getVert q i₀ m
      rw [Nat.min_eq_right (by omega)] at this
      exact this.symm.trans hget
    have hmeq : m = i₀ := by
      by_contra hne
      exact hi₀_min m (by omega) (hget_q.symm ▸ hzp)
    rw [← hget_q, hmeq]
  have hconcat_dist : ∀ (y : α) (r : T.Walk (q.getVert i₀) y),
      r.IsPath → (∀ z ∈ r.support, z ∈ p.support) → T.dist x y = i₀ + r.length := by
    intro y r hr hrp
    have hcat : (q₁.append r).IsPath := by
      rw [Walk.isPath_def, Walk.support_append, List.nodup_append]
      have hnd_r : r.support.Nodup := hr.support_nodup
      have hhead_r : r.support = q.getVert i₀ :: r.support.tail := by
        cases h : r.support with
        | nil => exact absurd h (Walk.support_ne_nil r)
        | cons a l =>
          have ha : a = q.getVert i₀ := by
            have := Walk.head_support r
            simpa [h] using this
          simp [ha]
      rw [hhead_r, List.nodup_cons] at hnd_r
      refine ⟨hq₁_path.support_nodup, hnd_r.2, ?_⟩
      intro a ha b hb hab
      subst hab
      have ha_r : a ∈ r.support := by rw [hhead_r]; exact List.mem_cons_of_mem _ hb
      have ha_eq : a = q.getVert i₀ := hq₁_disj a ha (hrp a ha_r)
      subst ha_eq
      exact hnd_r.1 hb
    have hd := isPath_length_eq_dist hT hcat
    rw [Walk.length_append, hq₁_len] at hd
    exact hd.symm
  refine ⟨j, hj_le, fun k hk => ?_⟩
  rw [hq₁_dist]
  split_ifs with hjk
  · let r₀ := (p.drop j).take (k - j)
    have hr₀_path : r₀.IsPath :=
      Walk.isPath_of_isSubwalk (Walk.isSubwalk_take _ _)
        (Walk.isPath_of_isSubwalk (Walk.isSubwalk_drop p j) hp)
    have hr₀_len : r₀.length = k - j := by
      dsimp [r₀]; rw [Walk.take_length, Walk.drop_length]; omega
    have hr₀_end : (p.drop j).getVert (k - j) = p.getVert k := by
      rw [Walk.drop_getVert]; congr 1; omega
    have hr₀_supp : ∀ z ∈ r₀.support, z ∈ p.support := by
      intro z hz
      exact (Walk.isSubwalk_drop p j).support_subset
        ((Walk.isSubwalk_take (p.drop j) (k - j)).support_subset hz)
    let r : T.Walk (q.getVert i₀) (p.getVert k) := r₀.copy hgj hr₀_end
    have hr_path : r.IsPath := by simpa [r] using hr₀_path
    have hr_supp : ∀ z ∈ r.support, z ∈ p.support := by
      intro z hz; rw [Walk.support_copy] at hz; exact hr₀_supp z hz
    have hd := hconcat_dist (p.getVert k) r hr_path hr_supp
    simpa [r, hr₀_len] using hd
  · let r₀ := (p.drop k).take (j - k)
    have hr₀_path : r₀.IsPath :=
      Walk.isPath_of_isSubwalk (Walk.isSubwalk_take _ _)
        (Walk.isPath_of_isSubwalk (Walk.isSubwalk_drop p k) hp)
    have hr₀_len : r₀.length = j - k := by
      dsimp [r₀]; rw [Walk.take_length, Walk.drop_length]; omega
    have hr₀_end : (p.drop k).getVert (j - k) = p.getVert j := by
      rw [Walk.drop_getVert]; congr 1; omega
    have hr₀_supp : ∀ z ∈ r₀.support, z ∈ p.support := by
      intro z hz
      exact (Walk.isSubwalk_drop p k).support_subset
        ((Walk.isSubwalk_take (p.drop k) (j - k)).support_subset hz)
    let r : T.Walk (q.getVert i₀) (p.getVert k) := r₀.reverse.copy (hr₀_end.trans hgj) rfl
    have hr_path : r.IsPath := by simpa [r] using hr₀_path.reverse
    have hr_supp : ∀ z ∈ r.support, z ∈ p.support := by
      intro z hz
      rw [Walk.support_copy, Walk.support_reverse, List.mem_reverse] at hz
      exact hr₀_supp z hz
    have hd := hconcat_dist (p.getVert k) r hr_path hr_supp
    simpa [r, hr₀_len] using hd

private lemma center_ncard_le_two_and_depth_le {α : Type*} [Fintype α] [DecidableEq α]
    {T : SimpleGraph α} (hT : T.IsTree) (hn : 2 < Fintype.card α)
    {u₀ w₀ : α} {p : T.Walk u₀ w₀}
    (hp : p.IsPath) (hplen : p.length = T.diam) (hdiam : ∀ x y : α, T.dist x y ≤ T.diam) :
    let r := T.diam / 2
    let m₀ := p.getVert r
    let m₁ := p.getVert (T.diam - r)
    T.center.ncard ≤ 2 ∧
    (∀ x : α, min (T.dist x m₀) (T.dist x m₁) ≤ r) ∧
    (∀ x : α, T.dist x m₀ ≤ T.diam - r ∧ T.dist x m₁ ≤ T.diam - r) := by
  have : Nonempty α := Fintype.card_pos_iff.mp (by omega)
  intro r m₀ m₁
  have hr_le : r ≤ p.length := by omega
  have hDr_le : T.diam - r ≤ p.length := by omega
  have hdist_bounds : ∀ x : α,
      min (T.dist x m₀) (T.dist x m₁) ≤ r ∧
      T.dist x m₀ ≤ T.diam - r ∧ T.dist x m₁ ≤ T.diam - r := by
    intro x
    obtain ⟨j, hj, hproj⟩ := exists_proj_on_path hT hp x
    have h0 := hproj 0 (Nat.zero_le _)
    have hD := hproj p.length le_rfl
    have hm0 := hproj r hr_le
    have hm1 := hproj (T.diam - r) hDr_le
    have hdu0 : T.dist x (p.getVert 0) ≤ T.diam := hdiam x _
    have hdw0 : T.dist x (p.getVert p.length) ≤ T.diam := hdiam x _
    have h1 : T.dist x (p.getVert j) + j ≤ T.diam := by
      by_cases hj0 : j = 0
      · subst hj0; simp at h0; omega
      · rw [if_neg (by omega)] at h0; omega
    have h2 : T.dist x (p.getVert j) + (T.diam - j) ≤ T.diam := by
      rw [if_pos hj] at hD; omega
    have hb0 : T.dist x m₀ ≤ T.diam - r := by
      dsimp [m₀]; rw [hm0]; split_ifs <;> omega
    have hb1 : T.dist x m₁ ≤ T.diam - r := by
      dsimp [m₁]; rw [hm1]; split_ifs <;> omega
    have hmin : min (T.dist x m₀) (T.dist x m₁) ≤ r := by
      by_cases hjr : j ≤ r
      · apply min_le_of_left_le
        dsimp [m₀]; rw [hm0, if_pos hjr]; omega
      · apply min_le_of_right_le
        dsimp [m₁]; rw [hm1]
        split_ifs with h
        · omega
        · omega
    exact ⟨hmin, hb0, hb1⟩
  have hrad_le : T.radius ≤ ((T.diam - r : ℕ) : ℕ∞) := by
    have hle : T.radius ≤ T.eccent m₀ := radius_le_eccent
    refine hle.trans ?_
    rw [eccent_le_iff]
    intro x
    rw [edist_eq_coe_dist hT.connected m₀ x, dist_comm]
    exact Nat.cast_le.mpr (hdist_bounds x).2.1
  have hcenter_sub : T.center ⊆ ({m₀, m₁} : Set α) := by
    intro x hx
    rw [mem_center_iff] at hx
    have hecc_le : T.eccent x ≤ ((T.diam - r : ℕ) : ℕ∞) := hx ▸ hrad_le
    have hxu0 : T.dist x (p.getVert 0) ≤ T.diam - r := by
      have := (edist_le_eccent (G := T) (u := x) (v := p.getVert 0)).trans hecc_le
      rw [edist_eq_coe_dist hT.connected] at this
      exact Nat.cast_le.mp this
    have hxw0 : T.dist x (p.getVert p.length) ≤ T.diam - r := by
      have := (edist_le_eccent (G := T) (u := x) (v := p.getVert p.length)).trans hecc_le
      rw [edist_eq_coe_dist hT.connected] at this
      exact Nat.cast_le.mp this
    obtain ⟨j, hj, hproj⟩ := exists_proj_on_path hT hp x
    have h0 := hproj 0 (Nat.zero_le _)
    have hD := hproj p.length le_rfl
    have hdx0 : T.dist x (p.getVert j) + j ≤ T.diam - r := by
      by_cases hj0 : j = 0
      · subst hj0; simp at h0; omega
      · rw [if_neg (by omega)] at h0; omega
    have hdxD : T.dist x (p.getVert j) + (T.diam - j) ≤ T.diam - r := by
      rw [if_pos hj] at hD; omega
    have hdxv : T.dist x (p.getVert j) = 0 := by omega
    have hxeqj : x = p.getVert j :=
      (dist_eq_zero_iff_eq_or_not_reachable.mp hdxv).resolve_right (not_not.mpr (hT.connected x _))
    have hj_cases : j = r ∨ j = T.diam - r := by omega
    rcases hj_cases with rfl | rfl
    · left; exact hxeqj
    · right; exact hxeqj
  have hncard : T.center.ncard ≤ 2 := by
    calc T.center.ncard ≤ ({m₀, m₁} : Set α).ncard := Set.ncard_le_ncard hcenter_sub (Set.toFinite _)
      _ ≤ 2 := by
        rw [Set.ncard_eq_toFinset_card']
        have : ({m₀, m₁} : Set α).toFinset = {m₀, m₁} := by ext; simp
        rw [this]
        exact Finset.card_le_two
  exact ⟨hncard, fun x => (hdist_bounds x).1, fun x => (hdist_bounds x).2⟩

/-! ### Section 4: Unified depth, unique parent, downward leaf-distance, and Chebyshev pairing -/

private lemma depth_adj_ne_of_not_both_roots {α : Type*} [DecidableEq α] {T : SimpleGraph α}
    (hT : T.IsTree) {u₀ w₀ : α} {p : T.Walk u₀ w₀} (hplen : p.length = T.diam)
    {x y : α} (hxy : T.Adj x y)
    (hnot : ¬ ((x = p.getVert (T.diam / 2) ∨ x = p.getVert (T.diam - T.diam / 2)) ∧
               (y = p.getVert (T.diam / 2) ∨ y = p.getVert (T.diam - T.diam / 2)))) :
    let r := T.diam / 2
    let m₀ := p.getVert r
    let m₁ := p.getVert (T.diam - r)
    let depth := fun z => min (T.dist z m₀) (T.dist z m₁)
    depth x + 1 = depth y ∨ depth y + 1 = depth x := by
  intro r m₀ m₁ depth
  by_cases heq : m₀ = m₁
  · have hstep := dist_adj_diff_one hT m₀ x y hxy
    simp only [depth, heq, min_self]
    rw [← heq, T.dist_comm (u := x) (v := m₀), T.dist_comm (u := y) (v := m₀)]
    exact hstep
  · have hDr : T.diam - r = r + 1 := by
      have : r ≠ T.diam - r := fun h => heq (congrArg p.getVert h)
      omega
    have hm_adj : T.Adj m₀ m₁ := by
      dsimp [m₀, m₁]; rw [hDr]; exact p.adj_getVert_succ (by omega)
    have hx_diff := dist_adj_diff_one hT x m₀ m₁ hm_adj
    have hy_diff := dist_adj_diff_one hT y m₀ m₁ hm_adj
    have h0_diff := dist_adj_diff_one hT m₀ x y hxy
    have h1_diff := dist_adj_diff_one hT m₁ x y hxy
    rw [T.dist_comm (u := m₀) (v := x), T.dist_comm (u := m₀) (v := y)] at h0_diff
    rw [T.dist_comm (u := m₁) (v := x), T.dist_comm (u := m₁) (v := y)] at h1_diff
    have hne : depth x ≠ depth y := by
      intro hdeq
      have hswap : (T.dist x m₀ = depth x ∧ T.dist x m₁ = depth x + 1 ∧
                    T.dist y m₀ = depth x + 1 ∧ T.dist y m₁ = depth x) ∨
                   (T.dist x m₁ = depth x ∧ T.dist x m₀ = depth x + 1 ∧
                    T.dist y m₁ = depth x + 1 ∧ T.dist y m₀ = depth x) := by
        dsimp [depth] at hdeq ⊢
        omega
      have hcontra : ∀ (a b c₀ c₁ : α), T.Adj a b → T.Adj c₀ c₁ →
          T.dist a c₀ = T.dist b c₁ →
          T.dist a c₁ = T.dist a c₀ + 1 → T.dist b c₀ = T.dist b c₁ + 1 →
          ¬ ((a = c₀ ∨ a = c₁) ∧ (b = c₀ ∨ b = c₁)) → False := by
        intro a b c₀ c₁ hab hc₀₁ heq_k ha1 hb1 hnot_ab
        have hk_pos : 0 < T.dist a c₀ := by
          by_contra h0
          have ha0 : a = c₀ := (dist_eq_zero_iff_eq_or_not_reachable.mp (by omega)).resolve_right
            (not_not.mpr (hT.connected a c₀))
          have hb0 : b = c₁ := (dist_eq_zero_iff_eq_or_not_reachable.mp (by omega)).resolve_right
            (not_not.mpr (hT.connected b c₁))
          exact hnot_ab ⟨Or.inl ha0, Or.inr hb0⟩
        obtain ⟨pa, hpa, _⟩ := hT.existsUnique_path c₀ a
        obtain ⟨pb, hpb, _⟩ := hT.existsUnique_path c₁ b
        have hpa_len : pa.length = T.dist a c₀ := by
          rw [isPath_length_eq_dist hT hpa, T.dist_comm]
        have hpb_len : pb.length = T.dist b c₁ := by
          rw [isPath_length_eq_dist hT hpb, T.dist_comm]
        have hpa_lt : ∀ z ∈ pa.support, T.dist z c₀ < T.dist z c₁ := by
          intro z hz
          have h1 : T.dist c₀ z + T.dist z a = T.dist c₀ a := by
            have hq1 := isPath_length_eq_dist hT (hpa.takeUntil hz)
            have hq2 := isPath_length_eq_dist hT (hpa.dropUntil hz)
            have hspec := congrArg Walk.length (Walk.take_spec pa hz)
            rw [Walk.length_append, hq1, hq2, isPath_length_eq_dist hT hpa] at hspec
            exact hspec
          have htri : T.dist c₁ a ≤ T.dist c₁ z + T.dist z a := tree_dist_triangle hT c₁ z a
          rw [T.dist_comm (u := c₀) (v := a), T.dist_comm (u := c₀) (v := z)] at h1
          rw [T.dist_comm (u := c₁) (v := a), T.dist_comm (u := c₁) (v := z)] at htri
          omega
        have hpb_lt : ∀ z ∈ pb.support, T.dist z c₁ < T.dist z c₀ := by
          intro z hz
          have h1 : T.dist c₁ z + T.dist z b = T.dist c₁ b := by
            have hq1 := isPath_length_eq_dist hT (hpb.takeUntil hz)
            have hq2 := isPath_length_eq_dist hT (hpb.dropUntil hz)
            have hspec := congrArg Walk.length (Walk.take_spec pb hz)
            rw [Walk.length_append, hq1, hq2, isPath_length_eq_dist hT hpb] at hspec
            exact hspec
          have htri : T.dist c₀ b ≤ T.dist c₀ z + T.dist z b := tree_dist_triangle hT c₀ z b
          rw [T.dist_comm (u := c₁) (v := b), T.dist_comm (u := c₁) (v := z)] at h1
          rw [T.dist_comm (u := c₀) (v := b), T.dist_comm (u := c₀) (v := z)] at htri
          omega
        let big : T.Walk a b := pa.reverse.append (Walk.cons hc₀₁ pb)
        have hbig_path : big.IsPath := by
          rw [Walk.isPath_def]
          dsimp [big]
          rw [Walk.support_append, Walk.support_cons, List.tail_cons, List.nodup_append]
          refine ⟨hpa.reverse.support_nodup, hpb.support_nodup, ?_⟩
          intro u hu v hv huv
          subst huv
          have hu_pa : u ∈ pa.support := by rwa [Walk.support_reverse, List.mem_reverse] at hu
          have hlt1 := hpa_lt u hu_pa
          have hlt2 := hpb_lt u hv
          omega
        have hdist_big := isPath_length_eq_dist hT hbig_path
        have hdist_edge : T.dist a b = 1 := dist_eq_one_iff_adj.mpr hab
        dsimp [big] at hdist_big
        rw [Walk.length_append, Walk.length_reverse, Walk.length_cons, hpa_len, hpb_len] at hdist_big
        omega
      rcases hswap with ⟨hx0, hx1, hy0, hy1⟩ | ⟨hx1, hx0, hy1, hy0⟩
      · exact hcontra x y m₀ m₁ hxy hm_adj (by omega) (by omega) (by omega) hnot
      · exact hcontra x y m₁ m₀ hxy hm_adj.symm (by omega) (by omega) (by omega)
          (fun ⟨hx, hy⟩ => hnot ⟨hx.symm, hy.symm⟩)
    dsimp [depth] at hne ⊢
    omega

private lemma unique_parent_of_depth {α : Type*} [DecidableEq α] {T : SimpleGraph α}
    (hT : T.IsTree) {u₀ w₀ : α} {p : T.Walk u₀ w₀} (hplen : p.length = T.diam)
    {x y₁ y₂ : α} (hxy₁ : T.Adj x y₁) (hxy₂ : T.Adj x y₂)
    (h1 : min (T.dist y₁ (p.getVert (T.diam / 2))) (T.dist y₁ (p.getVert (T.diam - T.diam / 2))) <
          min (T.dist x (p.getVert (T.diam / 2))) (T.dist x (p.getVert (T.diam - T.diam / 2))))
    (h2 : min (T.dist y₂ (p.getVert (T.diam / 2))) (T.dist y₂ (p.getVert (T.diam - T.diam / 2))) <
          min (T.dist x (p.getVert (T.diam / 2))) (T.dist x (p.getVert (T.diam - T.diam / 2)))) :
    y₁ = y₂ := by
  by_contra hne
  let r := T.diam / 2
  let m₀ := p.getVert r
  let m₁ := p.getVert (T.diam - r)
  let depth := fun z => min (T.dist z m₀) (T.dist z m₁)
  have hx_ne0 : x ≠ m₀ := by
    intro h
    have : depth x = 0 := by simp [depth, h]
    dsimp [depth, m₀, m₁, r] at this
    omega
  have walk_avoid : ∀ y : α, depth y < depth x → ∃ q : T.Walk y m₀, x ∉ q.support := by
    intro y hy
    by_cases hle : T.dist y m₀ ≤ T.dist y m₁
    · obtain ⟨q, hq, _⟩ := hT.existsUnique_path y m₀
      refine ⟨q, fun hxq => ?_⟩
      have hq1 := isPath_length_eq_dist hT (hq.takeUntil hxq)
      have hq2 := isPath_length_eq_dist hT (hq.dropUntil hxq)
      have hspec := congrArg Walk.length (Walk.take_spec q hxq)
      rw [Walk.length_append, hq1, hq2, isPath_length_eq_dist hT hq] at hspec
      have : depth x ≤ T.dist x m₀ := min_le_left _ _
      have : depth y = T.dist y m₀ := min_eq_left hle
      omega
    · obtain ⟨q, hq, _⟩ := hT.existsUnique_path y m₁
      have hxq_not : x ∉ q.support := by
        intro hxq
        have hq1 := isPath_length_eq_dist hT (hq.takeUntil hxq)
        have hq2 := isPath_length_eq_dist hT (hq.dropUntil hxq)
        have hspec := congrArg Walk.length (Walk.take_spec q hxq)
        rw [Walk.length_append, hq1, hq2, isPath_length_eq_dist hT hq] at hspec
        have : depth x ≤ T.dist x m₁ := min_le_right _ _
        have : depth y = T.dist y m₁ := min_eq_right (by omega)
        omega
      by_cases hm : m₀ = m₁
      · exact ⟨q.copy rfl hm.symm, by simpa using hxq_not⟩
      · have hDr : T.diam - r = r + 1 := by
          have : r ≠ T.diam - r := fun h => hm (congrArg p.getVert h)
          omega
        have hm_adj : T.Adj m₁ m₀ := by
          dsimp [m₀, m₁]; rw [hDr]; exact (p.adj_getVert_succ (by omega)).symm
        refine ⟨q.concat hm_adj, ?_⟩
        simp [Walk.support_concat, hxq_not, hx_ne0]
  obtain ⟨q₁, hq₁⟩ := walk_avoid y₁ h1
  obtain ⟨q₂, hq₂⟩ := walk_avoid y₂ h2
  let w : T.Walk y₁ y₂ := q₁.append q₂.reverse
  have hxw : x ∉ w.support := by
    dsimp [w]
    rw [Walk.support_append, List.mem_append]
    push Not
    refine ⟨hq₁, fun hx => ?_⟩
    have hx' : x ∈ q₂.reverse.support := List.mem_of_mem_tail hx
    rw [Walk.support_reverse, List.mem_reverse] at hx'
    exact hq₂ hx'
  let q_path := w.toPath
  have hxq_path : x ∉ q_path.1.support := fun hx => hxw (Walk.support_toPath_subset_support w hx)
  have h2_path : (Walk.cons hxy₁.symm (Walk.cons hxy₂ Walk.nil)).IsPath := by
    refine (Walk.IsPath.nil.cons ?_).cons ?_
    · simp [hxy₂.ne]
    · simp [hxy₁.ne.symm, hne]
  obtain ⟨_, _, huniq⟩ := hT.existsUnique_path y₁ y₂
  have heq := (huniq q_path.1 q_path.2).trans (huniq _ h2_path).symm
  apply hxq_path
  rw [heq]
  simp

private lemma chebyshev_antitone_sum (M : ℕ) (n : ℕ → ℕ)
    (hanti : ∀ k, 1 ≤ k → k < M → n (k + 1) ≤ n k) :
    2 * ∑ k ∈ Finset.Icc 1 M, k * n k ≤ (M + 1) * ∑ k ∈ Finset.Icc 1 M, n k := by
  induction M with
  | zero => simp
  | succ m ih =>
    have hanti_m : ∀ k, 1 ≤ k → k < m → n (k + 1) ≤ n k :=
      fun k hk1 hkm => hanti k hk1 (by omega)
    have hih := ih hanti_m
    have hsplit1 : ∑ k ∈ Finset.Icc 1 (m + 1), k * n k =
        (∑ k ∈ Finset.Icc 1 m, k * n k) + (m + 1) * n (m + 1) := by
      rw [← Finset.insert_Icc_right_eq_Icc_add_one (by omega : 1 ≤ m + 1)]
      rw [Finset.sum_insert (by simp)]
      ring
    have hsplit2 : ∑ k ∈ Finset.Icc 1 (m + 1), n k =
        (∑ k ∈ Finset.Icc 1 m, n k) + n (m + 1) := by
      rw [← Finset.insert_Icc_right_eq_Icc_add_one (by omega : 1 ≤ m + 1)]
      rw [Finset.sum_insert (by simp)]
      ring
    have hle_all : ∀ k ∈ Finset.Icc 1 m, n (m + 1) ≤ n k := by
      intro k hk
      simp only [Finset.mem_Icc] at hk
      suffices ∀ d, k + d ≤ m + 1 → n (k + d) ≤ n k by
        have := this (m + 1 - k) (by omega)
        rwa [show k + (m + 1 - k) = m + 1 by omega] at this
      intro d
      induction d with
      | zero => intro _; simp
      | succ d ihd =>
        intro hd
        exact (hanti (k + d) (by omega) (by omega)).trans (ihd (by omega))
    have hsum_ge : m * n (m + 1) ≤ ∑ k ∈ Finset.Icc 1 m, n k := by
      calc m * n (m + 1) = ∑ _k ∈ Finset.Icc 1 m, n (m + 1) := by simp
        _ ≤ ∑ k ∈ Finset.Icc 1 m, n k := Finset.sum_le_sum hle_all
    rw [hsplit1, hsplit2]
    nlinarith

/-! ### Section 5: `distToSet` helpers and Main Theorem -/

private lemma distToSet_zero_iff_of_tree {α : Type*} [Fintype α] [DecidableEq α]
    {T : SimpleGraph α} (hT : T.IsTree) {S : Set α} (hSne : S.Nonempty) (v : α) :
    distToSet T v S = 0 ↔ v ∈ S := by
  classical
  have hSne' : S.toFinset.Nonempty := Set.toFinset_nonempty.mpr hSne
  unfold distToSet
  split_ifs
  constructor
  · intro h0
    have hmem := Finset.min'_mem (S.toFinset.image (fun s => T.dist v s))
      (Finset.Nonempty.image hSne' _)
    rw [h0] at hmem
    obtain ⟨s, hs, hvs⟩ := Finset.mem_image.mp hmem
    have hveq : v = s := (dist_eq_zero_iff_eq_or_not_reachable.mp hvs).resolve_right
      (not_not.mpr (hT.connected v s))
    rw [hveq]; exact Set.mem_toFinset.mp hs
  · intro hvS
    apply Nat.eq_zero_of_le_zero
    exact Finset.min'_le (S.toFinset.image (fun s => T.dist v s)) 0
      (Finset.mem_image.mpr ⟨v, Set.mem_toFinset.mpr hvS, dist_self⟩)

private lemma distToSet_adj_le_of_tree {α : Type*} [Fintype α] [DecidableEq α]
    {T : SimpleGraph α} (hT : T.IsTree) {S : Set α} (hSne : S.Nonempty)
    {v u : α} (hvu : T.Adj v u) :
    distToSet T v S ≤ distToSet T u S + 1 := by
  classical
  have hSne' : S.toFinset.Nonempty := Set.toFinset_nonempty.mpr hSne
  unfold distToSet
  split_ifs
  have hmem := Finset.min'_mem (S.toFinset.image (fun s => T.dist u s))
    (Finset.Nonempty.image hSne' _)
  obtain ⟨s, hs, hus⟩ := Finset.mem_image.mp hmem
  have hle := Finset.min'_le (S.toFinset.image (fun s => T.dist v s)) (T.dist v s)
    (Finset.mem_image.mpr ⟨s, hs, rfl⟩)
  have htri : T.dist v s ≤ T.dist v u + T.dist u s := tree_dist_triangle hT v u s
  have h1 : T.dist v u = 1 := dist_eq_one_iff_adj.mpr hvu
  omega

theorem conjecture356_proof {α : Type*} [Fintype α] [DecidableEq α]
    (T : SimpleGraph α) [DecidableRel T.Adj] (hT : T.IsTree)
    (hn : 2 < Fintype.card α) :
    let L : Set α := {v | T.degree v = 1}
    let P := Finset.univ.filter fun v => 0 < distToSet T v L
    (T.center.ncard : ℝ) * ((∑ v ∈ P, distToSet T v L : ℕ) : ℝ) / P.card ≤
      totalDominationNumber T := by
  classical
  intro L P
  have : Nonempty α := Fintype.card_pos_iff.mp (by omega)
  have : Nontrivial α := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨u₀, w₀, p, hp, hplen, hdiam, htwo⟩ := exists_diam_path hT hn
  let D := T.diam
  let r := D / 2
  let m₀ := p.getVert r
  let m₁ := p.getVert (D - r)
  let depth : α → ℕ := fun x => min (T.dist x m₀) (T.dist x m₁)
  obtain ⟨hcenter_le, hdepth_le_raw, _⟩ := center_ncard_le_two_and_depth_le hT hn hp hplen hdiam
  have hdepth_le : ∀ x : α, depth x ≤ r := hdepth_le_raw
  have hgt_bound : D + 1 ≤ 2 * totalDominationNumber T := diam_add_one_le_two_mul_totalDom hT hn
  have hu₀_leaf : u₀ ∈ L := by
    change T.degree u₀ = 1
    have h1 : T.Adj u₀ (p.getVert 1) := by
      have := p.adj_getVert_succ (show 0 < p.length by omega)
      simpa using this
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    have hsub : T.neighborFinset u₀ = {p.getVert 1} := by
      ext z
      simp only [SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
      constructor
      · intro huz
        by_contra hz_ne
        have hz_not_p : z ∉ p.support := by
          intro hzp
          obtain ⟨i, hi, hzi⟩ := List.mem_iff_getElem.mp hzp
          have hi_le : i ≤ p.length := by rw [Walk.length_support] at hi; omega
          have hgi : p.getVert i = z := by rw [← p.support_getElem_eq_getVert hi, hzi]
          have hd := path_dist_getVert hT hp (Nat.zero_le _) hi_le
          simp only [Nat.zero_le, ite_true, Nat.sub_zero, Walk.getVert_zero, hgi] at hd
          have hd1 : T.dist u₀ z = 1 := dist_eq_one_iff_adj.mpr huz
          have hi1 : i = 1 := by omega
          subst hi1
          exact hz_ne hgi.symm
        have hcat : (Walk.cons huz.symm p).IsPath := hp.cons hz_not_p
        have hdist_z := isPath_length_eq_dist hT hcat
        rw [Walk.length_cons, hplen] at hdist_z
        have hle := hdiam z w₀
        omega
      · rintro rfl; exact h1
    rw [hsub, Finset.card_singleton]
  have hL_ne : L.Nonempty := ⟨u₀, hu₀_leaf⟩
  have hdistToSet_zero_iff : ∀ v : α, distToSet T v L = 0 ↔ v ∈ L :=
    distToSet_zero_iff_of_tree hT hL_ne
  have hdistToSet_adj : ∀ v u : α, T.Adj v u → distToSet T v L ≤ distToSet T u L + 1 :=
    fun _ _ hvu => distToSet_adj_le_of_tree hT hL_ne hvu
  have hm₀_deg : 2 ≤ T.degree m₀ := by
    have hr1 : 0 < r := by omega
    have hr2 : r < p.length := by omega
    have ha1 : T.Adj m₀ (p.getVert (r - 1)) := by
      have := (p.adj_getVert_succ (show r - 1 < p.length by omega)).symm
      simpa [m₀, show r - 1 + 1 = r by omega] using this
    have ha2 : T.Adj m₀ (p.getVert (r + 1)) := p.adj_getVert_succ hr2
    have hne12 : p.getVert (r - 1) ≠ p.getVert (r + 1) := by
      intro heq
      have h1 : T.dist (p.getVert (r - 1)) (p.getVert (r + 1)) = 2 := by
        have := path_dist_getVert hT hp (show r - 1 ≤ p.length by omega) (show r + 1 ≤ p.length by omega)
        rw [if_pos (by omega)] at this; omega
      rw [heq, dist_self] at h1; omega
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    have hsub : ({p.getVert (r - 1), p.getVert (r + 1)} : Finset α) ⊆ T.neighborFinset m₀ := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rw [SimpleGraph.mem_neighborFinset]
      rcases hz with rfl | rfl
      · exact ha1
      · exact ha2
    have hcard2 : ({p.getVert (r - 1), p.getVert (r + 1)} : Finset α).card = 2 :=
      Finset.card_pair hne12
    have := Finset.card_le_card hsub
    omega
  have hP_pos : 0 < P.card := by
    apply Finset.card_pos.mpr
    refine ⟨m₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    by_contra h0
    have hmemL := (hdistToSet_zero_iff m₀).mp (by omega)
    change T.degree m₀ = 1 at hmemL
    omega
  let children : α → Finset α := fun v => Finset.univ.filter fun u => T.Adj v u ∧ depth u = depth v + 1
  have hchildren_ne : ∀ v : α, v ∉ L → (children v).Nonempty := by
    intro v hvL
    have hdeg1 : 1 ≤ T.degree v := by
      obtain ⟨w, hvw⟩ := exists_ne v
      obtain ⟨q⟩ := hT.connected v w
      have hq_ne : ¬q.Nil := fun hnil => hvw (Walk.Nil.eq hnil).symm
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      exact Finset.card_pos.mpr ⟨q.snd, (T.mem_neighborFinset v q.snd).mpr (q.adj_snd hq_ne)⟩
    have hdeg2 : 2 ≤ T.degree v := by
      have : T.degree v ≠ 1 := hvL
      omega
    rw [← SimpleGraph.card_neighborFinset_eq_degree] at hdeg2
    obtain ⟨u₁, hu₁, u₂, hu₂, hu12⟩ := Finset.one_lt_card.mp (by omega : 1 < (T.neighborFinset v).card)
    rw [T.mem_neighborFinset] at hu₁ hu₂
    by_cases hv_root : v = m₀ ∨ v = m₁
    · have hpick : ∃ u, T.Adj v u ∧ ¬ (u = m₀ ∨ u = m₁) := by
        by_cases hu1r : u₁ = m₀ ∨ u₁ = m₁
        · refine ⟨u₂, hu₂, fun hu2r => ?_⟩
          rcases hv_root with rfl | rfl
          · rcases hu1r with rfl | rfl
            · exact hu₁.ne rfl
            · rcases hu2r with rfl | rfl
              · exact hu₂.ne rfl
              · exact hu12 rfl
          · rcases hu1r with rfl | rfl
            · rcases hu2r with rfl | rfl
              · exact hu12 rfl
              · exact hu₂.ne rfl
            · exact hu₁.ne rfl
        · exact ⟨u₁, hu₁, hu1r⟩
      obtain ⟨u, hvu, hur⟩ := hpick
      have hdv : depth v = 0 := by rcases hv_root with rfl | rfl <;> simp [depth]
      have hstep : depth v + 1 = depth u ∨ depth u + 1 = depth v :=
        depth_adj_ne_of_not_both_roots hT hplen hvu (fun h => hur h.2)
      refine ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvu, by omega⟩⟩
    · have hstep1 : depth v + 1 = depth u₁ ∨ depth u₁ + 1 = depth v :=
        depth_adj_ne_of_not_both_roots hT hplen hu₁ (fun h => hv_root h.1)
      have hstep2 : depth v + 1 = depth u₂ ∨ depth u₂ + 1 = depth v :=
        depth_adj_ne_of_not_both_roots hT hplen hu₂ (fun h => hv_root h.1)
      rcases hstep1 with h1 | h1
      · exact ⟨u₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu₁, h1.symm⟩⟩
      · rcases hstep2 with h2 | h2
        · exact ⟨u₂, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu₂, h2.symm⟩⟩
        · exfalso
          exact hu12 (unique_parent_of_depth hT hplen hu₁ hu₂
            (show depth u₁ < depth v by omega) (show depth u₂ < depth v by omega))
  let downDist : α → ℕ :=
    WellFounded.fix (InvImage.wf (fun v => r - depth v) Nat.lt_wfRel.wf) fun v rec =>
      if hne : (children v).Nonempty then
        1 + ((children v).attach.image fun u =>
          rec u.1 (by
            have hu := (Finset.mem_filter.mp u.2).2
            have hle := hdepth_le u.1
            show r - depth u.1 < r - depth v
            omega)).min' (Finset.Nonempty.image hne.attach _)
      else 0
  have hdown_eq : ∀ v : α,
      downDist v = if hne : (children v).Nonempty then
        1 + ((children v).image downDist).min' (Finset.Nonempty.image hne _)
      else 0 := by
    intro v
    conv_lhs => rw [show downDist v = _ from WellFounded.fix_eq _ _ v]
    split_ifs with hne
    · congr 1
      have himg : ((children v).attach.image fun u => downDist u.1) = (children v).image downDist := by
        ext k; simp
      congr 1
    · rfl
  have hdown_props : ∀ k v, r - depth v = k →
      downDist v + depth v ≤ r ∧
      distToSet T v L ≤ downDist v ∧
      (v ∉ L → 1 ≤ downDist v) := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro v hkv
      rw [hdown_eq v]
      split_ifs with hne
      · have hmin_mem := Finset.min'_mem ((children v).image downDist) (Finset.Nonempty.image hne _)
        obtain ⟨u, hu_mem, hu_eq⟩ := Finset.mem_image.mp hmin_mem
        have hu_spec := (Finset.mem_filter.mp hu_mem).2
        have hu_le : depth u ≤ r := hdepth_le u
        have hku : r - depth u < k := by omega
        obtain ⟨h1u, h2u, _⟩ := ih (r - depth u) hku u rfl
        have htri := hdistToSet_adj v u hu_spec.1
        refine ⟨by omega, by omega, fun _ => by omega⟩
      · have hvL : v ∈ L := by
          by_contra hnot
          exact hne (hchildren_ne v hnot)
        have hdv : distToSet T v L = 0 := (hdistToSet_zero_iff v).mpr hvL
        have hv_le : depth v ≤ r := hdepth_le v
        exact ⟨by omega, by omega, fun h => (h hvL).elim⟩
  let level : ℕ → Finset α := fun k => P.filter fun v => downDist v = k
  have hanti : ∀ k, 1 ≤ k → k < r → (level (k + 1)).card ≤ (level k).card := by
    intro k hk1 hkr
    have hchild_of : ∀ v ∈ level (k + 1), ∃ u ∈ level k, T.Adj v u ∧ depth u = depth v + 1 := by
      intro v hv
      have hvP : v ∈ P := (Finset.mem_filter.mp hv).1
      have hvk : downDist v = k + 1 := (Finset.mem_filter.mp hv).2
      have hv_notL : v ∉ L := by
        intro hvL
        have hpos := (Finset.mem_filter.mp hvP).2
        have h0 := (hdistToSet_zero_iff v).mpr hvL
        omega
      have hne := hchildren_ne v hv_notL
      have hmin_mem := Finset.min'_mem ((children v).image downDist) (Finset.Nonempty.image hne _)
      obtain ⟨u, hu_mem, hu_eq⟩ := Finset.mem_image.mp hmin_mem
      have hu_spec := (Finset.mem_filter.mp hu_mem).2
      have hdown_v := hdown_eq v
      rw [dif_pos hne, ← hu_eq] at hdown_v
      have hdu : downDist u = k := by omega
      have hu_notL : u ∉ L := by
        intro huL
        have hdeg1 : T.degree u = 1 := huL
        rw [← SimpleGraph.card_neighborFinset_eq_degree] at hdeg1
        have hveq : T.neighborFinset u = {v} := by
          apply Finset.eq_singleton_iff_unique_mem.mpr
          refine ⟨(T.mem_neighborFinset u v).mpr hu_spec.1.symm, fun z hz => ?_⟩
          obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hdeg1
          rw [ha, Finset.mem_singleton] at hz
          have hv_mem : v ∈ T.neighborFinset u := (T.mem_neighborFinset u v).mpr hu_spec.1.symm
          rw [ha, Finset.mem_singleton] at hv_mem
          exact hz.trans hv_mem.symm
        have hno_child : ¬ (children u).Nonempty := by
          rintro ⟨z, hz⟩
          have hz_spec := (Finset.mem_filter.mp hz).2
          have hz_mem : z ∈ T.neighborFinset u := (T.mem_neighborFinset u z).mpr hz_spec.1
          rw [hveq, Finset.mem_singleton] at hz_mem
          subst hz_mem
          omega
        have hdu0 := hdown_eq u
        rw [dif_neg hno_child] at hdu0
        omega
      have huP : u ∈ P := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        by_contra h0
        exact hu_notL ((hdistToSet_zero_iff u).mp (by omega))
      exact ⟨u, Finset.mem_filter.mpr ⟨huP, hdu⟩, hu_spec.1, hu_spec.2⟩
    choose g hg using hchild_of
    refine Finset.card_le_card_of_injOn (fun v => if h : v ∈ level (k + 1) then g v h else u₀) ?_ ?_
    · intro v hv
      simp only [Finset.mem_coe] at hv ⊢
      rw [dif_pos hv]
      exact (hg v hv).1
    · intro v₁ hv₁ v₂ hv₂ hEq
      simp only [Finset.mem_coe] at hv₁ hv₂
      simp only [dif_pos hv₁, dif_pos hv₂] at hEq
      have hu1 := (hg v₁ hv₁).2
      have hu2 := (hg v₂ hv₂).2
      rw [← hEq] at hu2
      exact unique_parent_of_depth hT hplen hu1.1.symm hu2.1.symm
        (show depth v₁ < depth (g v₁ hv₁) by omega) (show depth v₂ < depth (g v₁ hv₁) by omega)
  have hP_mem_Icc : ∀ v ∈ P, downDist v ∈ Finset.Icc 1 r := by
    intro v hv
    have hv_notL : v ∉ L := by
      intro hvL
      have hpos := (Finset.mem_filter.mp hv).2
      have h0 := (hdistToSet_zero_iff v).mpr hvL
      omega
    obtain ⟨h1, _, h3⟩ := hdown_props (r - depth v) v rfl
    exact Finset.mem_Icc.mpr ⟨h3 hv_notL, by omega⟩
  have hsum_down : ∑ v ∈ P, downDist v = ∑ k ∈ Finset.Icc 1 r, k * (level k).card := by
    rw [← Finset.sum_fiberwise_of_maps_to hP_mem_Icc (g := downDist)]
    apply Finset.sum_congr rfl
    intro k _
    calc ∑ v ∈ P.filter (fun v => downDist v = k), downDist v
        = ∑ _v ∈ level k, k := Finset.sum_congr rfl fun v hv => (Finset.mem_filter.mp hv).2
      _ = (level k).card * k := by simp
      _ = k * (level k).card := Nat.mul_comm _ _
  have hcard_P : P.card = ∑ k ∈ Finset.Icc 1 r, (level k).card :=
    Finset.card_eq_sum_card_fiberwise hP_mem_Icc
  have hsum_le_down : ∑ v ∈ P, distToSet T v L ≤ ∑ v ∈ P, downDist v :=
    Finset.sum_le_sum fun v _ => (hdown_props (r - depth v) v rfl).2.1
  have hcheb := chebyshev_antitone_sum r (fun k => (level k).card) hanti
  have hnat_bound : 2 * ∑ v ∈ P, distToSet T v L ≤ P.card * totalDominationNumber T := by
    have hr_le_gt : r + 1 ≤ totalDominationNumber T := by omega
    calc 2 * ∑ v ∈ P, distToSet T v L
        ≤ 2 * ∑ v ∈ P, downDist v := Nat.mul_le_mul_left 2 hsum_le_down
      _ = 2 * ∑ k ∈ Finset.Icc 1 r, k * (level k).card := by rw [hsum_down]
      _ ≤ (r + 1) * ∑ k ∈ Finset.Icc 1 r, (level k).card := hcheb
      _ = (r + 1) * P.card := by rw [hcard_P]
      _ ≤ totalDominationNumber T * P.card := Nat.mul_le_mul_right P.card hr_le_gt
      _ = P.card * totalDominationNumber T := Nat.mul_comm _ _
  have hP_pos_R : (0 : ℝ) < (P.card : ℝ) := Nat.cast_pos.mpr hP_pos
  rw [div_le_iff₀ hP_pos_R]
  have hc_R : (T.center.ncard : ℝ) ≤ 2 := by exact_mod_cast hcenter_le
  have hsum_nonneg : (0 : ℝ) ≤ ((∑ v ∈ P, distToSet T v L : ℕ) : ℝ) := Nat.cast_nonneg _
  have hnat_R : (2 : ℝ) * ((∑ v ∈ P, distToSet T v L : ℕ) : ℝ) ≤
      (totalDominationNumber T : ℝ) * (P.card : ℝ) := by
    have hcast : ((2 * ∑ v ∈ P, distToSet T v L : ℕ) : ℝ) ≤
        ((P.card * totalDominationNumber T : ℕ) : ℝ) := by exact_mod_cast hnat_bound
    rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_mul] at hcast
    linarith
  calc (T.center.ncard : ℝ) * ((∑ v ∈ P, distToSet T v L : ℕ) : ℝ)
      ≤ 2 * ((∑ v ∈ P, distToSet T v L : ℕ) : ℝ) := mul_le_mul_of_nonneg_right hc_R hsum_nonneg
    _ ≤ (totalDominationNumber T : ℝ) * (P.card : ℝ) := hnat_R

end WOWII356
