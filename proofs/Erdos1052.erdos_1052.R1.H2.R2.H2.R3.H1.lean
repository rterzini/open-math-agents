import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R2_H2_R3

-- Step Erdos1052.erdos_1052.R1.H2.R2.H2.R3.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R1.H2.R2.H2.R3
-- Credit: @rterzini
-- H1 := ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 5 ∣ n → ((1 : ℚ) + ((2 : ℚ) ^ padicValNat 2 n)⁻¹) * ((1 : ℚ) + ((5 : ℚ) ^ n.factorization 5)⁻¹) * (∏ p ∈ (n.primeFactors.erase 2).erase 5, (1 + ((p : ℚ) ^ n.factorization p)⁻¹)) = 2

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

private lemma two_mem_primeFactors_of_isUnitaryPerfect {n : ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n) : 2 ∈ n.primeFactors := by
  have hn0 : n ≠ 0 := hn.2.ne'
  have hprod := prod_one_add_eq_two_mul_of_isUnitaryPerfect hn
  by_contra h2
  have h2dvd_each : ∀ p ∈ n.primeFactors, 2 ∣ 1 + p ^ n.factorization p := by
    intro p hp
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hp_ne2 : p ≠ 2 := fun h => h2 (h ▸ hp)
    obtain ⟨k, hk⟩ := (hp_prime.odd_of_ne_two hp_ne2).pow (n := n.factorization p)
    exact ⟨k + 1, by omega⟩
  rcases Nat.lt_trichotomy n.primeFactors.card 1 with h0 | h1 | hge2
  · have hemp : n.primeFactors = ∅ := Finset.card_eq_zero.mp (by omega)
    rw [hemp, Finset.prod_empty] at hprod
    omega
  · obtain ⟨p, hp_eq⟩ := Finset.card_eq_one.mp h1
    have hn_eq : n = p ^ n.factorization p := by
      have hself := prod_primeFactors_pow_eq_self hn0
      rw [hp_eq, Finset.prod_singleton] at hself
      exact hself.symm
    rw [hp_eq, Finset.prod_singleton] at hprod
    have hp_mem : p ∈ n.primeFactors := by rw [hp_eq]; exact Finset.mem_singleton_self p
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
    have hp_pos : 1 ≤ n.factorization p :=
      Nat.pos_of_ne_zero (fac_ne_zero_of_mem_primeFactors hp_mem)
    have hpow_ge : 2 ≤ p ^ n.factorization p := by
      calc 2 ≤ p := hp_prime.two_le
        _ = p ^ 1 := (pow_one p).symm
        _ ≤ p ^ n.factorization p := Nat.pow_le_pow_right hp_prime.pos hp_pos
    omega
  · have hpow_dvd : 2 ^ n.primeFactors.card ∣ ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) := by
      calc 2 ^ n.primeFactors.card = ∏ _p ∈ n.primeFactors, 2 := by simp
        _ ∣ ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) :=
            Finset.prod_dvd_prod_of_dvd _ _ h2dvd_each
    rw [hprod] at hpow_dvd
    have hge2' : 2 ≤ n.primeFactors.card := by omega
    have h4dvd : 4 ∣ 2 * n := by
      have h : 2 ^ 2 ∣ 2 * n := dvd_trans (Nat.pow_dvd_pow 2 hge2') hpow_dvd
      simpa using h
    have h2n : 2 ∣ n := by
      obtain ⟨k, hk⟩ := h4dvd
      exact ⟨k, by omega⟩
    exact h2 (Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2n, hn0⟩)

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R2_H2_R3.H1 := by
  intro n hn h5
  have hn0 : n ≠ 0 := hn.2.ne'
  have hnq0 : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hn0
  have h2mem : 2 ∈ n.primeFactors := two_mem_primeFactors_of_isUnitaryPerfect hn
  have h5mem : 5 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by norm_num, h5, hn0⟩
  have h5mem_erase : 5 ∈ n.primeFactors.erase 2 :=
    Finset.mem_erase.mpr ⟨by norm_num, h5mem⟩
  have hprod_nat := prod_one_add_eq_two_mul_of_isUnitaryPerfect hn
  have hself_nat := prod_primeFactors_pow_eq_self hn0
  have hprod_rat : ∏ p ∈ n.primeFactors, ((1 : ℚ) + (p : ℚ) ^ n.factorization p) = 2 * (n : ℚ) := by
    have h := congrArg (fun x : ℕ => (x : ℚ)) hprod_nat
    push_cast at h
    exact h
  have hself_rat : ∏ p ∈ n.primeFactors, ((p : ℚ) ^ n.factorization p) = (n : ℚ) := by
    have h := congrArg (fun x : ℕ => (x : ℚ)) hself_nat
    push_cast at h
    exact h
  have hfull : ∏ p ∈ n.primeFactors, ((1 : ℚ) + ((p : ℚ) ^ n.factorization p)⁻¹) = 2 := by
    have hcongr : ∏ p ∈ n.primeFactors, ((1 : ℚ) + ((p : ℚ) ^ n.factorization p)⁻¹) =
        ∏ p ∈ n.primeFactors, (((1 : ℚ) + (p : ℚ) ^ n.factorization p) / ((p : ℚ) ^ n.factorization p)) := by
      refine Finset.prod_congr rfl fun p hp => ?_
      have hp0 : (p : ℚ) ^ n.factorization p ≠ 0 :=
        pow_ne_zero _ (Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primeFactors hp).ne_zero)
      rw [add_div, div_self hp0, one_div, add_comm]
    rw [hcongr, Finset.prod_div_distrib, hprod_rat, hself_rat, mul_div_cancel_right₀ 2 hnq0]
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have ha_eq : padicValNat 2 n = n.factorization 2 :=
    (Nat.factorization_def n Nat.prime_two).symm
  rw [ha_eq]
  have hpeel2 := Finset.mul_prod_erase n.primeFactors
    (fun p => (1 : ℚ) + ((p : ℚ) ^ n.factorization p)⁻¹) h2mem
  have hpeel5 := Finset.mul_prod_erase (n.primeFactors.erase 2)
    (fun p => (1 : ℚ) + ((p : ℚ) ^ n.factorization p)⁻¹) h5mem_erase
  calc
    ((1 : ℚ) + ((2 : ℚ) ^ n.factorization 2)⁻¹) *
        ((1 : ℚ) + ((5 : ℚ) ^ n.factorization 5)⁻¹) *
        (∏ p ∈ (n.primeFactors.erase 2).erase 5, (1 + ((p : ℚ) ^ n.factorization p)⁻¹))
      = ((1 : ℚ) + ((2 : ℚ) ^ n.factorization 2)⁻¹) *
          (((1 : ℚ) + ((5 : ℚ) ^ n.factorization 5)⁻¹) *
          (∏ p ∈ (n.primeFactors.erase 2).erase 5, (1 + ((p : ℚ) ^ n.factorization p)⁻¹))) := by
        ring
    _ = ((1 : ℚ) + ((2 : ℚ) ^ n.factorization 2)⁻¹) *
          (∏ p ∈ n.primeFactors.erase 2, ((1 : ℚ) + ((p : ℚ) ^ n.factorization p)⁻¹)) := by
        rw [Nat.cast_ofNat] at hpeel5
        rw [hpeel5]
    _ = ∏ p ∈ n.primeFactors, ((1 : ℚ) + ((p : ℚ) ^ n.factorization p)⁻¹) := by
        rw [Nat.cast_ofNat] at hpeel2
        exact hpeel2
    _ = 2 := hfull
