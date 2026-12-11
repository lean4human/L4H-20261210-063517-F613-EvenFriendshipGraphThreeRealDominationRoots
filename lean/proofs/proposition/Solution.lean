import Target

open Set

private def rootExpression (n : ℕ) (x : ℝ) : ℝ :=
  ((1+x)^2 - 1)^n + x*((1+x)^2)^n

private lemma one_root_on_unit (g : ℝ → ℝ)
    (hcont : ContinuousOn g (Icc 0 1)) (hmono : StrictMonoOn g (Icc 0 1))
    (hzero : g 0 < 0) (hone : 0 < g 1) :
    ∃! t, t ∈ Ioo 0 1 ∧ g t = 0 := by
  obtain ⟨t, ht, he⟩ := intermediate_value_Icc (show (0 : ℝ) ≤ 1 by norm_num) hcont
    (show (0 : ℝ) ∈ Icc (g 0) (g 1) from ⟨hzero.le, hone.le⟩)
  have ht' : t ∈ Ioo 0 1 := by
    constructor
    · refine lt_of_le_of_ne ht.1 ?_
      intro heq
      rw [← heq] at he
      exact hzero.ne he
    · refine lt_of_le_of_ne ht.2 ?_
      intro heq
      rw [heq] at he
      exact hone.ne' he
  exact ⟨t, ⟨ht',he⟩,
    fun u hu => hmono.injOn (Ioo_subset_Icc_self hu.1) ht (hu.2.trans he.symm)⟩

private noncomputable def plusTest (n : ℕ) (t : ℝ) := (t^2/(1+t))^n - (1-t)^(n-1)
private def minusTest (n : ℕ) (t : ℝ) := (1+t)*(t^2)^n - (1-t^2)^n

private lemma plus_mono (n : ℕ) (hn : 0 < n) : StrictMonoOn (plusTest n) (Icc 0 1) := by
  intro a ha b hb hab
  have hd : a^2/(1+a) < b^2/(1+b) := by
    apply (div_lt_div_iff₀ (by linarith [ha.1]) (by linarith [hb.1])).2
    have hh := mul_pos (sub_pos.mpr hab) (show 0 < a+b+a*b by
      have habp := mul_nonneg ha.1 hb.1
      linarith [ha.1, hb.1])
    nlinarith only [hh]
  have hpow := pow_lt_pow_left₀ hd (div_nonneg (sq_nonneg a) (by linarith [ha.1])) hn.ne'
  have hother : (1-b)^(n-1) ≤ (1-a)^(n-1) := by
    exact pow_le_pow_left₀ (sub_nonneg.mpr hb.2) (by linarith) _
  unfold plusTest
  linarith

private lemma minus_mono (n : ℕ) (hn : 0 < n) : StrictMonoOn (minusTest n) (Icc 0 1) := by
  intro a ha b hb hab
  have hsq : a^2 < b^2 := pow_lt_pow_left₀ hab ha.1 (by decide)
  have hpow : (a^2)^n < (b^2)^n :=
    pow_lt_pow_left₀ hsq (sq_nonneg a) hn.ne'
  have ha1 : 0 < 1+a := by linarith [ha.1]
  have hp : (1+a)*(a^2)^n < (1+b)*(b^2)^n :=
    (mul_lt_mul_of_pos_left hpow ha1).trans_le
      (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  have hother : (1-b^2)^n ≤ (1-a^2)^n := by
    have hb2 : b^2 ≤ 1 := by nlinarith [mul_nonneg hb.1 (sub_nonneg.mpr hb.2)]
    exact pow_le_pow_left₀ (sub_nonneg.mpr hb2) (by linarith) _
  unfold minusTest
  linarith

private lemma plus_equiv {n : ℕ} (hn : 0 < n) (he : Even n) (t : ℝ)
    (ht : t ∈ Ioo 0 1) : rootExpression n (t-1) = 0 ↔ plusTest n t = 0 := by
  have ht1 : 1-t ≠ 0 := by linarith [ht.2]
  have htp : 1+t ≠ 0 := by linarith [ht.1]
  have hnn : n-1+1 = n := by omega
  have hfac : ((1-t^2)^n) = (1-t)*((1-t)^(n-1)*(1+t)^n) := by
    rw [show 1-t^2 = (1-t)*(1+t) by ring, mul_pow]
    conv_lhs => rw [← hnn, pow_succ]
    rw [hnn]
    ring
  have hp : rootExpression n (t-1) =
    (1-t) * ((1-t)^(n-1)*(1+t)^n - (t^2)^n) := by
    unfold rootExpression
    rw [show (1 + (t-1)) = t by ring, show t^2 - 1 = -(1-t^2) by ring,
      he.neg_pow, hfac]
    ring
  rw [hp, mul_eq_zero, or_iff_right ht1, sub_eq_zero, plusTest, sub_eq_zero, div_pow,
    div_eq_iff (pow_ne_zero _ htp)]
  exact eq_comm

private lemma minus_equiv {n : ℕ} (he : Even n) (t : ℝ) :
    rootExpression n (-1-t) = 0 ↔ minusTest n t = 0 := by
  have hp : rootExpression n (-1-t) = -minusTest n t := by
    unfold rootExpression minusTest
    rw [show 1+(-1-t) = -t by ring, neg_sq,
      show t^2 - 1 = -(1-t^2) by ring, he.neg_pow]
    ring
  rw [hp, neg_eq_zero]

private lemma root_count (n : ℕ) (hn : 1 ≤ n) (he : Even n) :
    Set.ncard {x : ℝ | rootExpression n x = 0} = 3 := by
  have hn0 : n ≠ 0 := by omega
  have hn1 : n-1 ≠ 0 := by
    obtain ⟨k,hk⟩ := he
    omega
  have hpluscont : ContinuousOn (plusTest n) (Icc 0 1) := by
    have hnum : ContinuousOn (fun t : ℝ => t^2) (Icc 0 1) := by fun_prop
    have hden : ContinuousOn (fun t : ℝ => 1+t) (Icc 0 1) := by fun_prop
    have hother : ContinuousOn (fun t : ℝ => (1-t)^(n-1)) (Icc 0 1) := by fun_prop
    exact ((hnum.div hden (fun t ht => (show 1+t ≠ 0 by linarith [ht.1]))).pow n).sub hother
  have hminuscont : ContinuousOn (minusTest n) (Icc 0 1) := by unfold minusTest; fun_prop
  obtain ⟨p,hp,hpu⟩ := one_root_on_unit (plusTest n) hpluscont (plus_mono n (by omega))
    (by simp [plusTest,hn0]) (by simp [plusTest,hn1])
  obtain ⟨q,hq,hqu⟩ := one_root_on_unit (minusTest n) hminuscont (minus_mono n (by omega))
    (by simp [minusTest,hn0]) (by simp [minusTest,hn0])
  let a := p-1
  let b := -1-q
  have ha : rootExpression n a = 0 := (plus_equiv (by omega) he p hp.1).2 hp.2
  have hb : rootExpression n b = 0 := (minus_equiv he q).2 hq.2
  have ha' : -1 < a ∧ a < 0 := ⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩
  have hb' : -2 < b ∧ b < -1 := ⟨by linarith [hq.1.2], by linarith [hq.1.1]⟩
  have hzero : rootExpression n 0 = 0 := by norm_num [rootExpression, zero_pow hn0]
  have hset : {x : ℝ | rootExpression n x = 0} = {0,a,b} := by
    ext x
    change rootExpression n x = 0 ↔ x ∈ ({0,a,b} : Set ℝ)
    simp only [mem_insert_iff, mem_singleton_iff]
    constructor
    · intro hx
      rcases lt_trichotomy x 0 with hxneg | rfl | hxpos
      · have hxl : -2 < x := by
          by_contra! hl
          have hW : 1 ≤ (1+x)^2 := by nlinarith [sq_nonneg (x+2)]
          have hpow : ((1+x)^2-1)^n ≤ ((1+x)^2)^n :=
            pow_le_pow_left₀ (by linarith) (by linarith) _
          have hpos : 0 < ((1+x)^2)^n := pow_pos (by linarith) _
          unfold rootExpression at hx
          nlinarith only [hpow,hx,mul_nonpos_of_nonpos_of_nonneg
            (show x+2 ≤ 0 by linarith) hpos.le,hpos]
        rcases lt_trichotomy x (-1) with hxlow | heq | hxhigh
        · right; right
          have ht : -1-x ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
          have hb0 := (minus_equiv he (-1-x)).1 (by rw [show -1-(-1-x)=x by ring]; exact hx)
          have hEq := hqu (-1-x) ⟨ht,hb0⟩
          dsimp [b]
          linarith
        · subst x
          have h := he.neg_pow (1 : ℝ)
          norm_num [rootExpression, zero_pow hn0, h] at hx
        · right; left
          have ht : 1+x ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
          have ha0 := (plus_equiv (by omega) he (1+x) ht).1
            (by rw [show 1+x-1=x by ring]; exact hx)
          have hEq := hpu (1+x) ⟨ht,ha0⟩
          dsimp [a]
          linarith
      · exact Or.inl rfl
      · have hW : 1 < (1+x)^2 := by nlinarith [sq_nonneg x]
        have hP : 0 ≤ ((1+x)^2-1)^n := pow_nonneg (by linarith) _
        have hQ : 0 < x*((1+x)^2)^n := mul_pos hxpos (pow_pos (by linarith) _)
        unfold rootExpression at hx
        linarith
    · rintro (rfl | rfl | rfl)
      · exact hzero
      · exact ha
      · exact hb
  have hab : a ≠ b := by linarith [ha'.1,hb'.2]
  have haz : (0 : ℝ) ≠ a := by linarith [ha'.2]
  have hbz : (0 : ℝ) ≠ b := by linarith [hb'.2]
  simp [hset,haz,hbz,hab]

open Finset
open scoped BigOperators Classical

private def restrictPair {n : ℕ} (S : Finset (Fin n × Bool)) (i : Fin n) : Finset Bool :=
  univ.filter fun b => (i, b) ∈ S

private def joinPairs {n : ℕ} (T : Fin n → Finset Bool) : Finset (Fin n × Bool) :=
  (univ.sigma T).map (Equiv.sigmaEquivProd (Fin n) Bool).toEmbedding

private lemma mem_restrictPair {n : ℕ} (S : Finset (Fin n × Bool)) (i : Fin n) (b : Bool) :
    b ∈ restrictPair S i ↔ (i, b) ∈ S := by simp [restrictPair]

private lemma mem_joinPairs {n : ℕ} (T : Fin n → Finset Bool) (i : Fin n) (b : Bool) :
    (i, b) ∈ joinPairs T ↔ b ∈ T i := by
  simp [joinPairs, Finset.mem_sigma, Equiv.sigmaEquivProd]

private lemma outer_sum (n : ℕ) (x : ℝ) (A : Finset (Finset Bool)) :
    ∑ S : Finset (Fin n × Bool) with (∀ i, restrictPair S i ∈ A), x ^ S.card =
      (∑ T ∈ A, x ^ T.card) ^ n := by
  classical
  rw [← show (∏ _i : Fin n, ∑ T ∈ A, x ^ T.card) = (∑ T ∈ A, x ^ T.card) ^ n by simp,
    Finset.prod_univ_sum]
  symm
  refine Finset.sum_bij' (fun T _ => joinPairs T) (fun S _ => restrictPair S) ?_ ?_ ?_ ?_ ?_
  · intro T hT
    have hpair (i : Fin n) : restrictPair (joinPairs T) i = T i := by
      ext b
      rw [mem_restrictPair, mem_joinPairs]
    exact mem_filter.mpr ⟨mem_univ _, fun i => hpair i ▸ (Fintype.mem_piFinset.mp hT i)⟩
  · intro S hS
    exact Fintype.mem_piFinset.mpr (mem_filter.mp hS).2
  · intro T _
    funext i
    ext b
    rw [mem_restrictPair, mem_joinPairs]
  · intro S _
    ext ⟨i,b⟩
    rw [mem_joinPairs, mem_restrictPair]
  · intro T _
    rw [joinPairs, Finset.card_map, Finset.card_sigma, Finset.prod_pow_eq_pow_sum]

private def dominates {n : ℕ} (S : Finset (Option (Fin n × Bool))) : Prop :=
  ∀ v, v ∈ S ∨ ∃ w ∈ S, (FriendshipDominationRootTarget.graph n).Adj v w

private lemma dominates_of_hub {n : ℕ} {S : Finset (Option (Fin n × Bool))}
    (h : none ∈ S) : dominates S := by
  intro v
  cases v with
  | none => exact Or.inl h
  | some a => exact Or.inr ⟨none, h, trivial⟩

private lemma dominates_without_hub {n : ℕ} (hn : 1 ≤ n)
    {S : Finset (Option (Fin n × Bool))} (h : none ∉ S) :
    dominates S ↔ ∀ i, (restrictPair S.eraseNone i).Nonempty := by
  constructor
  · intro hS i
    rcases hS (some (i,false)) with hm | ⟨w,hw,ha⟩
    · exact ⟨false, (mem_restrictPair _ _ _).2 (Finset.mem_eraseNone.mpr hm)⟩
    · cases w with
      | none => exact (h hw).elim
      | some ab =>
        rcases ab with ⟨j,b⟩
        change i = j ∧ false ≠ b at ha
        obtain rfl := ha.1
        exact ⟨b, (mem_restrictPair _ _ _).2 (Finset.mem_eraseNone.mpr hw)⟩
  · intro hS v
    cases v with
    | none =>
      obtain ⟨b,hb⟩ := hS ⟨0, by omega⟩
      exact Or.inr ⟨some (⟨0, by omega⟩, b),
        Finset.mem_eraseNone.mp ((mem_restrictPair _ _ _).1 hb), trivial⟩
    | some a =>
      rcases a with ⟨i,b⟩
      obtain ⟨c,hc⟩ := hS i
      have hm := Finset.mem_eraseNone.mp ((mem_restrictPair _ _ _).1 hc)
      by_cases he : b = c
      · exact Or.inl (he ▸ hm)
      · exact Or.inr ⟨some (i,c), hm, ⟨rfl,he⟩⟩

private lemma domination_sum (n : ℕ) (hn : 1 ≤ n) (x : ℝ) :
    (∑ S : Finset (Option (Fin n × Bool)) with dominates S, x ^ S.card) =
      rootExpression n x := by
  classical
  let D := (univ : Finset (Finset (Option (Fin n × Bool)))).filter dominates
  let A := (univ : Finset (Finset Bool)).erase ∅
  let O := (univ : Finset (Finset (Fin n × Bool))).filter
    (fun S => ∀ i, restrictPair S i ∈ A)
  have hA (T : Finset Bool) : T ∈ A ↔ T.Nonempty := by
    simp [A, Finset.nonempty_iff_ne_empty]
  have htotal : (∑ T : Finset Bool, x ^ T.card) = (1+x)^2 := by
    let U : Finset Bool := {false, true}
    have hall : (univ : Finset (Finset Bool)) = {∅, {false}, {true}, U} := by decide
    have cU : U.card = 2 := by decide
    rw [hall,
      Finset.sum_insert (by decide : (∅ : Finset Bool) ∉ ({ {false}, {true}, U } : Finset (Finset Bool))),
      Finset.sum_insert (by decide : ({false} : Finset Bool) ∉ ({ {true}, U } : Finset (Finset Bool))),
      Finset.sum_insert (by decide : ({true} : Finset Bool) ∉ ({ U } : Finset (Finset Bool))),
      Finset.sum_singleton, cU]
    simp only [Finset.card_empty, Finset.card_singleton, pow_zero, pow_one]
    ring
  have hnonempty : (∑ T ∈ A, x ^ T.card) = (1+x)^2 - 1 := by
    have h := Finset.sum_erase_add (univ : Finset (Finset Bool)) (fun T => x ^ T.card)
      (Finset.mem_univ (∅ : Finset Bool))
    change (∑ T ∈ A, x ^ T.card) + x ^ (∅ : Finset Bool).card = _ at h
    simp only [Finset.card_empty, pow_zero, htotal] at h
    linarith
  have hhub : (∑ S ∈ D with none ∈ S, x ^ S.card) =
      x * ∑ T : Finset (Fin n × Bool), x ^ T.card := by
    rw [Finset.mul_sum]
    refine Finset.sum_bij' (fun S _ => S.eraseNone) (fun T _ => T.insertNone) ?_ ?_ ?_ ?_ ?_
    · intro S _
      exact mem_univ _
    · intro T _
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, dominates_of_hub none_mem_insertNone⟩,
        none_mem_insertNone⟩
    · intro S hS
      rw [Finset.insertNone_eraseNone, Finset.insert_eq_of_mem (mem_filter.mp hS).2]
    · intro T _
      exact Finset.eraseNone_insertNone T
    · intro S hS
      have hcard : S.eraseNone.card + 1 = S.card := by
        rw [← Finset.card_insertNone, Finset.insertNone_eraseNone,
          Finset.insert_eq_of_mem (mem_filter.mp hS).2]
      rw [← hcard, pow_succ, mul_comm]
  have hwithout : (∑ S ∈ D with none ∉ S, x ^ S.card) = ∑ T ∈ O, x ^ T.card := by
    refine Finset.sum_bij' (fun S _ => S.eraseNone)
      (fun T _ => T.map Function.Embedding.some) ?_ ?_ ?_ ?_ ?_
    · intro S hS
      have hh := (mem_filter.mp hS).2
      have hd := (mem_filter.mp (mem_filter.mp hS).1).2
      exact mem_filter.mpr ⟨mem_univ _, fun i =>
        (hA _).2 ((dominates_without_hub hn hh).1 hd i)⟩
    · intro T hT
      have hh : none ∉ T.map Function.Embedding.some := by simp
      have he : (T.map Function.Embedding.some).eraseNone = T := by
        ext z
        simp
      have hd : dominates (T.map Function.Embedding.some) :=
        (dominates_without_hub hn hh).2 (fun i => by rw [he]; exact (hA _).1 ((mem_filter.mp hT).2 i))
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hd⟩, hh⟩
    · intro S hS
      rw [Finset.map_some_eraseNone, Finset.erase_eq_of_notMem (mem_filter.mp hS).2]
    · intro T _
      ext z
      simp
    · intro S hS
      rw [Finset.card_eraseNone_of_notMem (mem_filter.mp hS).2]
  have hout : (∑ T : Finset (Fin n × Bool), x ^ T.card) = ((1+x)^2)^n := by
    simpa only [Finset.mem_univ, implies_true, Finset.filter_true_of_mem, htotal] using
      outer_sum n x (univ : Finset (Finset Bool))
  change (∑ S ∈ D, x ^ S.card) = _
  rw [← Finset.sum_filter_add_sum_filter_not D (fun S => none ∈ S), hhub, hwithout, hout]
  unfold O
  rw [outer_sum, hnonempty, rootExpression, add_comm]

private lemma eval_domination (n : ℕ) (hn : 1 ≤ n) (x : ℝ) :
    (FriendshipDominationRootTarget.polynomial n).eval x = rootExpression n x := by
  classical
  unfold FriendshipDominationRootTarget.polynomial
  rw [Polynomial.eval_finsetSum]
  simp only [Polynomial.eval_pow, Polynomial.eval_X, Finset.powerset_univ]
  calc
    _ = (∑ S : Finset (Option (Fin n × Bool)) with dominates S, x ^ S.card) := by
      congr 1
      apply Finset.filter_congr
      intro S _
      rfl
    _ = _ := domination_sum n hn x

theorem wishpool_solution : wishpool_target_prop := by
  intro n hn he
  simpa only [Polynomial.IsRoot, eval_domination n hn] using root_count n hn he
