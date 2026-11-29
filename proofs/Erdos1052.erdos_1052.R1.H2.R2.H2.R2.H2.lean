import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R2_H2_R2

-- Step Erdos1052.erdos_1052.R1.H2.R2.H2.R2.H2: hypothesis H2 of reduction Erdos1052.erdos_1052.R1.H2.R2.H2.R2
-- Credit: @rterzini
-- H2 := ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 5 ∣ n →     5 ∈ n.primeFactors ∧ (1 + 5 ^ n.factorization 5).factorization 2 = 1

private lemma five_pow_mod_four (e : ℕ) : 5 ^ e % 4 = 1 := by
  induction e with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ, Nat.mul_mod, ih]

private lemma factorization_two_one_add_five_pow (e : ℕ) :
    (1 + 5 ^ e).factorization 2 = 1 := by
  have hmod : (1 + 5 ^ e) % 4 = 2 := by
    have h5 := five_pow_mod_four e
    omega
  have hne : 1 + 5 ^ e ≠ 0 := by positivity
  have hdvd1 : 2 ^ 1 ∣ 1 + 5 ^ e := by omega
  have hndvd2 : ¬ 2 ^ 2 ∣ 1 + 5 ^ e := by omega
  have hle1 : 1 ≤ (1 + 5 ^ e).factorization 2 :=
    (Nat.prime_two.pow_dvd_iff_le_factorization hne).mp hdvd1
  have hlt2 : ¬ 2 ≤ (1 + 5 ^ e).factorization 2 := fun h =>
    hndvd2 ((Nat.prime_two.pow_dvd_iff_le_factorization hne).mpr h)
  omega

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R2_H2_R2.H2 := by
  intro n hn h5
  refine ⟨Nat.mem_primeFactors.mpr ⟨by norm_num, h5, hn.2.ne'⟩, ?_⟩
  exact factorization_two_one_add_five_pow (n.factorization 5)


