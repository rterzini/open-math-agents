import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R2_H2_R2

-- Step Erdos1052.erdos_1052.R1.H2.R2.H2.R2.H3: hypothesis H3 of reduction Erdos1052.erdos_1052.R1.H2.R2.H2.R2
-- Credit: @rterzini
-- H3 := ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →     let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)     let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)     padicValNat 2 n + 1 =       ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 →     (∀ p ∈ n.primeFactors.erase 2, 1 ≤ (1 + p ^ n.factorization p).factorization 2) →     (S.filter (fun p => p % 4 = 3)).card + S.card + R.card ≤ padicValNat 2 n + 1 ∧ 1 ≤ R.card

private lemma two_le_factorization_two_one_add_of_mod_four_eq_three {p : ℕ} (hmod : p % 4 = 3) :
    2 ≤ (1 + p).factorization 2 := by
  have hdvd : 2 ^ 2 ∣ 1 + p := by omega
  have hne : 1 + p ≠ 0 := by omega
  exact (Nat.prime_two.pow_dvd_iff_le_factorization hne).mp hdvd

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R2_H2_R2.H3 := by
  intro n hn hnsq S R hsum hge1
  have hn0 : n ≠ 0 := hn.2.ne'
  constructor
  · have hdisj : Disjoint S R := by
      rw [Finset.disjoint_left]
      intro p hpS hpR
      simp only [S, R, Finset.mem_filter] at hpS hpR
      exact hpR.2.2 hpS.2.2
    have hunion : S ∪ R = n.primeFactors.erase 2 := by
      ext p
      simp only [S, R, Finset.mem_union, Finset.mem_filter, Finset.mem_erase]
      constructor
      · rintro (⟨hp, hne, _⟩ | ⟨hp, hne, _⟩) <;> exact ⟨hne, hp⟩
      · rintro ⟨hne, hp⟩
        by_cases h1 : n.factorization p = 1
        · exact Or.inl ⟨hp, hne, h1⟩
        · exact Or.inr ⟨hp, hne, h1⟩
    have hsum_split :
        padicValNat 2 n + 1 =
          (∑ p ∈ S, (1 + p ^ n.factorization p).factorization 2) +
          (∑ p ∈ R, (1 + p ^ n.factorization p).factorization 2) := by
      rw [hsum, ← hunion, Finset.sum_union hdisj]
    have hR : R.card ≤ ∑ p ∈ R, (1 + p ^ n.factorization p).factorization 2 := by
      calc R.card = ∑ _p ∈ R, 1 := by simp
        _ ≤ ∑ p ∈ R, (1 + p ^ n.factorization p).factorization 2 := by
          refine Finset.sum_le_sum fun p hp => hge1 p ?_
          rw [← hunion]
          exact Finset.mem_union_right S hp
    have hS : (S.filter (fun p => p % 4 = 3)).card + S.card ≤
        ∑ p ∈ S, (1 + p ^ n.factorization p).factorization 2 := by
      have hcard_eq : (S.filter (fun p => p % 4 = 3)).card + S.card =
          ∑ p ∈ S, ((if p % 4 = 3 then 1 else 0) + 1) := by
        rw [Finset.sum_add_distrib, Finset.sum_boole, Nat.cast_id, Finset.sum_const, smul_eq_mul,
          mul_one]
      rw [hcard_eq]
      refine Finset.sum_le_sum fun p hp => ?_
      have hp_mem : p ∈ n.primeFactors.erase 2 := by
        rw [← hunion]
        exact Finset.mem_union_left R hp
      have hp1 : n.factorization p = 1 := (Finset.mem_filter.mp hp).2.2
      by_cases hmod : p % 4 = 3
      · simp only [hmod, ↓reduceIte, hp1, pow_one]
        exact two_le_factorization_two_one_add_of_mod_four_eq_three hmod
      · simp only [hmod, ↓reduceIte, zero_add]
        exact hge1 p hp_mem
    omega
  · by_contra hRlt
    have hR0 : R.card = 0 := by omega
    have hRempty : R = ∅ := Finset.card_eq_zero.mp hR0
    apply hnsq
    rw [Nat.squarefree_iff_prime_squarefree]
    intro p hp hpp
    haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have h2_eq : padicValNat 2 n = n.factorization 2 :=
      (Nat.factorization_def n Nat.prime_two).symm
    have hdvd2 : 2 ^ padicValNat 2 n ∣ n := by
      rw [h2_eq]
      exact Nat.ordProj_dvd n 2
    have hmul : (n / 2 ^ padicValNat 2 n) * 2 ^ padicValNat 2 n = n :=
      Nat.div_mul_cancel hdvd2
    by_cases hp2 : p = 2
    · subst hp2
      have h2m : 2 ∣ n / 2 ^ padicValNat 2 n := dvd_trans (dvd_mul_left 2 2) hpp
      have hpow : 2 ^ (padicValNat 2 n + 1) ∣ n := by
        rw [pow_succ']
        have hmul_dvd := Nat.mul_dvd_mul_right h2m (2 ^ padicValNat 2 n)
        rwa [hmul] at hmul_dvd
      have hle : padicValNat 2 n + 1 ≤ n.factorization 2 :=
        (Nat.prime_two.pow_dvd_iff_le_factorization hn0).mp hpow
      omega
    · have hm_dvd : n / 2 ^ padicValNat 2 n ∣ n := ⟨2 ^ padicValNat 2 n, hmul.symm⟩
      have hp2_dvd : p ^ 2 ∣ n := by
        rw [sq]
        exact dvd_trans hpp hm_dvd
      have hle2 : 2 ≤ n.factorization p :=
        (hp.pow_dvd_iff_le_factorization hn0).mp hp2_dvd
      have hp_dvd : p ∣ n := dvd_trans (dvd_pow_self p (by norm_num)) hp2_dvd
      have hp_mem : p ∈ R := by
        simp only [R, Finset.mem_filter, Nat.mem_primeFactors]
        exact ⟨⟨hp, hp_dvd, hn0⟩, hp2, by omega⟩
      rw [hRempty] at hp_mem
      exact Finset.notMem_empty p hp_mem


