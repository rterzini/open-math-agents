import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R2_H2_R3

-- Step Erdos1052.erdos_1052.R1.H2.R2.H2.R3.H3: hypothesis H3 of reduction Erdos1052.erdos_1052.R1.H2.R2.H2.R3
-- Credit: @rterzini
-- H3 := ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → padicValNat 2 n % 4 = 2 → 5 ∣ n → ((1 : ℚ) + ((2 : ℚ) ^ padicValNat 2 n)⁻¹) * ((1 : ℚ) + ((5 : ℚ) ^ n.factorization 5)⁻¹) * (∏ p ∈ (n.primeFactors.erase 2).erase 5, (1 + ((p : ℚ) ^ n.factorization p)⁻¹)) = 2 → n.primeFactors.card ≤ padicValNat 2 n + 2 ∧ (4 / 3 : ℚ) ≤ ∏ p ∈ (n.primeFactors.erase 2).erase 5, (1 + ((p : ℚ) ^ n.factorization p)⁻¹)

private lemma prod_primeFactors_pow_eq_self {n : ℕ} (hn : n ≠ 0) :
    ∏ p ∈ n.primeFactors, p ^ n.factorization p = n := by
  simpa [Finsupp.prod, Nat.support_factorization] using Nat.prod_factorization_pow_eq_self hn

private lemma fac_ne_zero_of_mem_primeFactors {n p : ℕ} (hp : p ∈ n.primeFactors) :
    n.factorization p ≠ 0 :=
  Finsupp.mem_support_iff.mp (Nat.support_factorization n ▸ hp)

private lemma prod_pow_ne_zero {n : ℕ} {s : Finset ℕ} (hs : s ⊆ n.primeFactors) :
    ∏ p ∈ s, p ^ n.factorization p ≠ 0 := by
  rw [Finset.prod_ne_zero_iff]
  intro p hp
  exact pow_ne_zero _ (Nat.prime_of_mem_primeFactors (hs hp)).ne_zero

private lemma factorization_prod_pow {n : ℕ} {s : Finset ℕ} (hs : s ⊆ n.primeFactors) (p : ℕ) :
    (∏ q ∈ s, q ^ n.factorization q).factorization p =
      if p ∈ s then n.factorization p else 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    have ha_mem : a ∈ n.primeFactors := hs (Finset.mem_insert_self a t)
    have ht : t ⊆ n.primeFactors := fun x hx => hs (Finset.mem_insert_of_mem hx)
    have ha_prime : a.Prime := Nat.prime_of_mem_primeFactors ha_mem
    rw [Finset.prod_insert ha,
      Nat.factorization_mul (pow_ne_zero _ ha_prime.ne_zero) (prod_pow_ne_zero ht),
      Finsupp.add_apply, ha_prime.factorization_pow, Finsupp.single_apply, ih ht]
    by_cases hpa : p = a
    · subst hpa; simp [ha]
    · have hap : a ≠ p := Ne.symm hpa
      simp [hap, hpa]

private lemma prod_coprime_sdiff {n : ℕ} {s : Finset ℕ} (hs : s ⊆ n.primeFactors) :
    Nat.Coprime (∏ p ∈ s, p ^ n.factorization p)
      (∏ p ∈ n.primeFactors \ s, p ^ n.factorization p) := by
  refine Nat.Coprime.prod_left fun p hp => Nat.Coprime.prod_right fun q hq => ?_
  have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors (hs hp)
  have hq_mem : q ∈ n.primeFactors := (Finset.mem_sdiff.mp hq).1
  have hq_not : q ∉ s := (Finset.mem_sdiff.mp hq).2
  have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
  have hne : p ≠ q := fun h => hq_not (h ▸ hp)
  exact ((Nat.coprime_primes hp_prime hq_prime).mpr hne).pow _ _

private lemma prod_one_add_eq_two_mul_of_isUnitaryPerfect {n : ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n) :
    ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n := by
  have hn0 : n ≠ 0 := hn.2.ne'
  have hnotmem : n ∉ Erdos1052.properUnitaryDivisors n := by
    simp [Erdos1052.properUnitaryDivisors]
  have hsum_insert : ∑ d ∈ insert n (Erdos1052.properUnitaryDivisors n), d = 2 * n := by
    rw [Finset.sum_insert hnotmem, hn.1]
    omega
  rw [← hsum_insert, Finset.prod_one_add]
  refine Finset.sum_bij (fun s _ => ∏ p ∈ s, p ^ n.factorization p) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro s hs
    have hsub : s ⊆ n.primeFactors := Finset.mem_powerset.mp hs
    by_cases hfull : s = n.primeFactors
    · subst hfull
      rw [prod_primeFactors_pow_eq_self hn0]
      exact Finset.mem_insert_self _ _
    · apply Finset.mem_insert_of_mem
      have hmul : (∏ p ∈ n.primeFactors \ s, p ^ n.factorization p) *
          (∏ p ∈ s, p ^ n.factorization p) = n := by
        rw [Finset.prod_sdiff hsub, prod_primeFactors_pow_eq_self hn0]
      have hd_pos : 0 < ∏ p ∈ s, p ^ n.factorization p :=
        Nat.pos_of_ne_zero (prod_pow_ne_zero hsub)
      have hd_dvd : (∏ p ∈ s, p ^ n.factorization p) ∣ n :=
        ⟨∏ p ∈ n.primeFactors \ s, p ^ n.factorization p, by rw [mul_comm, hmul]⟩
      have hdiv : n / (∏ p ∈ s, p ^ n.factorization p) =
          ∏ p ∈ n.primeFactors \ s, p ^ n.factorization p := by
        have h := Nat.mul_div_cancel (∏ p ∈ n.primeFactors \ s, p ^ n.factorization p) hd_pos
        rwa [hmul] at h
      have hss : (n.primeFactors \ s).Nonempty := by
        rw [Finset.sdiff_nonempty]
        intro hle
        exact hfull (Finset.Subset.antisymm hsub hle)
      obtain ⟨q, hq⟩ := hss
      have hq_mem : q ∈ n.primeFactors := (Finset.mem_sdiff.mp hq).1
      have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
      have hq_pos : 1 ≤ n.factorization q :=
        Nat.pos_of_ne_zero (fac_ne_zero_of_mem_primeFactors hq_mem)
      have hq_pow : 2 ≤ q ^ n.factorization q := by
        calc 2 ≤ q := hq_prime.two_le
          _ = q ^ 1 := (pow_one q).symm
          _ ≤ q ^ n.factorization q := Nat.pow_le_pow_right hq_prime.pos hq_pos
      have hcompl_ge : 2 ≤ ∏ p ∈ n.primeFactors \ s, p ^ n.factorization p := by
        have hdvd_q : q ^ n.factorization q ∣ ∏ p ∈ n.primeFactors \ s, p ^ n.factorization p :=
          Finset.dvd_prod_of_mem _ hq
        have hpos_c : 0 < ∏ p ∈ n.primeFactors \ s, p ^ n.factorization p :=
          Nat.pos_of_ne_zero (prod_pow_ne_zero Finset.sdiff_subset)
        exact le_trans hq_pow (Nat.le_of_dvd hpos_c hdvd_q)
      have hd_lt : ∏ p ∈ s, p ^ n.factorization p < n := by
        have hlt : ∏ p ∈ s, p ^ n.factorization p <
            (∏ p ∈ n.primeFactors \ s, p ^ n.factorization p) *
              (∏ p ∈ s, p ^ n.factorization p) := by
          nlinarith
        rwa [hmul] at hlt
      simp only [Erdos1052.properUnitaryDivisors, Finset.mem_filter, Finset.mem_Ico]
      exact ⟨⟨hd_pos, hd_lt⟩, hd_dvd, hdiv ▸ prod_coprime_sdiff hsub⟩
  · intro s hs t ht heq
    have hs' : s ⊆ n.primeFactors := Finset.mem_powerset.mp hs
    have ht' : t ⊆ n.primeFactors := Finset.mem_powerset.mp ht
    ext p
    have hfp := congrArg (fun x => x.factorization p) heq
    rw [factorization_prod_pow hs' p, factorization_prod_pow ht' p] at hfp
    by_cases hp : p ∈ n.primeFactors
    · have hne0 : n.factorization p ≠ 0 := fac_ne_zero_of_mem_primeFactors hp
      by_cases hps : p ∈ s <;> by_cases hpt : p ∈ t
      · simp [hps, hpt]
      · simp [hps, hpt] at hfp
        exact absurd hfp hne0
      · simp [hps, hpt] at hfp
        exact absurd hfp.symm hne0
      · simp [hps, hpt]
    · exact ⟨fun h => False.elim (hp (hs' h)), fun h => False.elim (hp (ht' h))⟩
  · intro d hd
    rcases Finset.mem_insert.mp hd with hd_eq | hd_prop
    · exact ⟨n.primeFactors, Finset.mem_powerset.mpr (Finset.Subset.refl _),
        (prod_primeFactors_pow_eq_self hn0).trans hd_eq.symm⟩
    · simp only [Erdos1052.properUnitaryDivisors, Finset.mem_filter, Finset.mem_Ico] at hd_prop
      obtain ⟨⟨hd_pos, _⟩, hd_dvd, hd_cop⟩ := hd_prop
      have hd0 : d ≠ 0 := Nat.pos_iff_ne_zero.mp hd_pos
      have hsub : d.primeFactors ⊆ n.primeFactors := Nat.primeFactors_mono hd_dvd hn0
      refine ⟨d.primeFactors, Finset.mem_powerset.mpr hsub, ?_⟩
      have hmul_div : d * (n / d) = n := Nat.mul_div_cancel' hd_dvd
      have hq0 : n / d ≠ 0 := fun h => hn0 (by rw [← hmul_div, h, mul_zero])
      have hprod_eq : ∏ p ∈ d.primeFactors, p ^ n.factorization p =
          ∏ p ∈ d.primeFactors, p ^ d.factorization p := by
        refine Finset.prod_congr rfl fun p hp => ?_
        have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
        have hp_dvd_d : p ∣ d := Nat.dvd_of_mem_primeFactors hp
        have hp_ndvd_q : ¬ p ∣ n / d := fun hq =>
          hp_prime.not_dvd_one (hd_cop.gcd_eq_one ▸ Nat.dvd_gcd hp_dvd_d hq)
        have hfq : (n / d).factorization p = 0 :=
          Nat.factorization_eq_zero_of_not_dvd hp_ndvd_q
        have hfn : n.factorization p = d.factorization p := by
          rw [← hmul_div, Nat.factorization_mul hd0 hq0, Finsupp.add_apply, hfq, add_zero]
        rw [hfn]
      rw [hprod_eq, prod_primeFactors_pow_eq_self hd0]

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R2_H2_R3.H3 := by
  intro n hn hmod h5 hrat
  have hn0 : n ≠ 0 := hn.2.ne'
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have ha_eq : padicValNat 2 n = n.factorization 2 :=
    (Nat.factorization_def n Nat.prime_two).symm
  have ha_ge2 : 2 ≤ padicValNat 2 n := by omega
  constructor
  · have hprod := prod_one_add_eq_two_mul_of_isUnitaryPerfect hn
    have h2mem : 2 ∈ n.primeFactors := by
      have h2ne0 : n.factorization 2 ≠ 0 := by omega
      exact Nat.support_factorization n ▸ Finsupp.mem_support_iff.mpr h2ne0
    have h2dvd_each : ∀ p ∈ n.primeFactors.erase 2, 2 ∣ 1 + p ^ n.factorization p := by
      intro p hp
      have hp_ne2 : p ≠ 2 := (Finset.mem_erase.mp hp).1
      have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_erase.mp hp).2
      obtain ⟨k, hk⟩ := (hp_prime.odd_of_ne_two hp_ne2).pow (n := n.factorization p)
      exact ⟨k + 1, by omega⟩
    have hpow_dvd : 2 ^ (n.primeFactors.erase 2).card ∣
        ∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p) := by
      calc 2 ^ (n.primeFactors.erase 2).card = ∏ _p ∈ n.primeFactors.erase 2, 2 := by simp
        _ ∣ ∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p) :=
            Finset.prod_dvd_prod_of_dvd _ _ h2dvd_each
    have herase_dvd : (∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p)) ∣ 2 * n := by
      rw [← hprod, ← Finset.mul_prod_erase n.primeFactors (fun p => 1 + p ^ n.factorization p) h2mem]
      exact dvd_mul_left _ _
    have h2n0 : 2 * n ≠ 0 := by omega
    have hle : (n.primeFactors.erase 2).card ≤ (2 * n).factorization 2 :=
      (Nat.prime_two.pow_dvd_iff_le_factorization h2n0).mp (dvd_trans hpow_dvd herase_dvd)
    have hfac2n : (2 * n).factorization 2 = n.factorization 2 + 1 := by
      rw [Nat.factorization_mul (by norm_num) hn0, Finsupp.add_apply,
        Nat.prime_two.factorization_self]
      omega
    have hcard : (n.primeFactors.erase 2).card + 1 = n.primeFactors.card :=
      Finset.card_erase_add_one h2mem
    omega
  · set P : ℚ := ∏ p ∈ (n.primeFactors.erase 2).erase 5, (1 + ((p : ℚ) ^ n.factorization p)⁻¹)
    have hP_pos : 0 < P := by
      apply Finset.prod_pos
      intro p hp
      have hp_prime : p.Prime :=
        Nat.prime_of_mem_primeFactors (Finset.mem_erase.mp (Finset.mem_erase.mp hp).2).2
      have hp0 : (0 : ℚ) < (p : ℚ) := Nat.cast_pos.mpr hp_prime.pos
      positivity
    have h2pow : (4 : ℚ) ≤ (2 : ℚ) ^ padicValNat 2 n := by
      have hnat : 2 ^ 2 ≤ 2 ^ padicValNat 2 n := Nat.pow_le_pow_right (by norm_num) ha_ge2
      have hq : ((2 ^ 2 : ℕ) : ℚ) ≤ ((2 ^ padicValNat 2 n : ℕ) : ℚ) := Nat.cast_le.mpr hnat
      norm_num at hq ⊢
      exact hq
    have hf2 : (1 : ℚ) + ((2 : ℚ) ^ padicValNat 2 n)⁻¹ ≤ 5 / 4 := by
      have hinv : ((2 : ℚ) ^ padicValNat 2 n)⁻¹ ≤ (4 : ℚ)⁻¹ :=
        inv_anti₀ (by norm_num) h2pow
      linarith
    have h5pos : 1 ≤ n.factorization 5 :=
      (Nat.Prime.pow_dvd_iff_le_factorization (by norm_num : Nat.Prime 5) hn0).mp (by simpa using h5)
    have h5pow : (5 : ℚ) ≤ (5 : ℚ) ^ n.factorization 5 := by
      have hnat : 5 ^ 1 ≤ 5 ^ n.factorization 5 := Nat.pow_le_pow_right (by norm_num) h5pos
      have hq : ((5 ^ 1 : ℕ) : ℚ) ≤ ((5 ^ n.factorization 5 : ℕ) : ℚ) := Nat.cast_le.mpr hnat
      norm_num at hq ⊢
      exact hq
    have hf5 : (1 : ℚ) + ((5 : ℚ) ^ n.factorization 5)⁻¹ ≤ 6 / 5 := by
      have hinv : ((5 : ℚ) ^ n.factorization 5)⁻¹ ≤ (5 : ℚ)⁻¹ :=
        inv_anti₀ (by norm_num) h5pow
      linarith
    have hf2_nonneg : (0 : ℚ) ≤ (1 : ℚ) + ((2 : ℚ) ^ padicValNat 2 n)⁻¹ := by positivity
    have hf5_nonneg : (0 : ℚ) ≤ (1 : ℚ) + ((5 : ℚ) ^ n.factorization 5)⁻¹ := by positivity
    have hprod_le : ((1 : ℚ) + ((2 : ℚ) ^ padicValNat 2 n)⁻¹) *
        ((1 : ℚ) + ((5 : ℚ) ^ n.factorization 5)⁻¹) ≤ 3 / 2 := by
      nlinarith
    nlinarith
