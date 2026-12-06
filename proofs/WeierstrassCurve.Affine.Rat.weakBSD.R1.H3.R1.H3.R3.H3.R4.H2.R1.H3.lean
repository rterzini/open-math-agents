import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R3_H3_R4_H2_R1
import Mathlib

/-!
# Proof of `WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H3.R3.H3.R4.H2.R1.H3`

For a finitely generated abelian group `A` and a finite abelian group `B`:
1. Since `B` is finite, `Nat.card {x : B // 2^n • x = 0} ≤ Nat.card B` for all `n`, so eventual
   multiplication by `2^c` forces `c = 0`.
2. By the structure theorem for finitely generated modules over the PID `ℤ`
   (`Module.equiv_free_prod_directSum`), `A ≃ₗ[ℤ] (Fin d → ℤ) × T` where `T` is finite and
   `d = Module.finrank ℤ A`.
3. For any finite abelian group `T`, `|T / 2T| = |T[2]|`, hence `|A / 2A| = 2^d * |A[2]|`.
   Comparing with `D = 2^r * T` (and `0 < T`) yields `r = d`, so `r + c = Module.finrank ℤ A`.
-/

open scoped DirectSum

private lemma finite_int_quot_span_singleton {d : ℤ} (hd : d ≠ 0) :
    Finite (ℤ ⧸ Submodule.span ℤ ({d} : Set ℤ)) := by
  have hd_pos : 0 < d.natAbs := Int.natAbs_pos.mpr hd
  let f : Fin d.natAbs → ℤ ⧸ Submodule.span ℤ ({d} : Set ℤ) := fun i =>
    Submodule.Quotient.mk (i.val : ℤ)
  have hf : Function.Surjective f := by
    intro q
    induction q using Submodule.Quotient.induction_on with
    | _ x =>
      have hmod_nonneg : 0 ≤ x % d.natAbs := Int.emod_nonneg x (Int.natCast_ne_zero.mpr hd_pos.ne')
      have hmod_lt : x % d.natAbs < d.natAbs :=
        Int.emod_lt_of_pos x (Int.natCast_pos.mpr hd_pos)
      refine ⟨⟨(x % d.natAbs).toNat, by omega⟩, ?_⟩
      change Submodule.Quotient.mk (((x % d.natAbs).toNat : ℤ)) = Submodule.Quotient.mk x
      rw [Submodule.Quotient.eq]
      have hto : ((x % d.natAbs).toNat : ℤ) = x % d.natAbs := Int.toNat_of_nonneg hmod_nonneg
      rw [hto, Submodule.mem_span_singleton]
      have hdiv : (d.natAbs : ℤ) ∣ x % d.natAbs - x := by
        refine ⟨-(x / d.natAbs), ?_⟩
        have h := Int.mul_ediv_add_emod x (d.natAbs : ℤ)
        linarith
      obtain ⟨k, hk⟩ := hdiv
      rcases Int.natAbs_eq d with hpos | hneg
      · refine ⟨k, ?_⟩
        simp only [smul_eq_mul]
        calc k * d = k * (d.natAbs : ℤ) := by conv_lhs => rw [hpos]
          _ = x % d.natAbs - x := by linarith
      · refine ⟨-k, ?_⟩
        simp only [smul_eq_mul]
        calc -k * d = -k * -(d.natAbs : ℤ) := by conv_lhs => rw [hneg]
          _ = x % d.natAbs - x := by linarith
  exact Finite.of_surjective f hf

private lemma card_coker_eq_card_ker_of_finite {T : Type*} [AddCommGroup T] [Finite T]
    (φ : T →+ T) :
    Nat.card (T ⧸ φ.range) = Nat.card φ.ker := by
  have h1 : Nat.card T = Nat.card φ.ker * Nat.card φ.range := by
    have hq := Nat.card_congr (QuotientAddGroup.quotientKerEquivRange φ).toEquiv
    have hlag := AddSubgroup.card_mul_index φ.ker
    rw [AddSubgroup.index_eq_card] at hlag
    rw [← hq]
    linarith
  have h2 : Nat.card T = Nat.card (T ⧸ φ.range) * Nat.card φ.range := by
    have hlag := AddSubgroup.card_mul_index φ.range
    rw [AddSubgroup.index_eq_card] at hlag
    linarith
  have hpos : 0 < Nat.card φ.range := Nat.card_pos
  exact Nat.eq_of_mul_eq_mul_right hpos (h2.symm.trans h1)

private lemma card_mod_two_eq_pow_finrank_mul_ker (A : Type) [AddCommGroup A] [Module.Finite ℤ A] :
    Nat.card (A ⧸ (nsmulAddMonoidHom (α := A) 2).range) =
      2 ^ Module.finrank ℤ A * Nat.card (nsmulAddMonoidHom (α := A) 2).ker := by
  classical
  obtain ⟨d, ι, fI, p, hp, e, ⟨φ0⟩⟩ := Module.equiv_free_prod_directSum (R := ℤ) (M := A)
  let T := ⨁ i : ι, ℤ ⧸ Submodule.span ℤ ({p i ^ e i} : Set ℤ)
  have hT_fin : Finite T := by
    have hcomp : ∀ i : ι, Finite (ℤ ⧸ Submodule.span ℤ ({p i ^ e i} : Set ℤ)) := fun i =>
      finite_int_quot_span_singleton (pow_ne_zero (e i) (hp i).ne_zero)
    exact Finite.of_equiv (∀ i : ι, ℤ ⧸ Submodule.span ℤ ({p i ^ e i} : Set ℤ))
      (DFinsupp.equivFunOnFintype).symm
  have : Fintype T := Fintype.ofFinite T
  let φ : A ≃ₗ[ℤ] (Fin d → ℤ) × T :=
    φ0.trans ((Finsupp.linearEquivFunOnFinite ℤ ℤ (Fin d)).prodCongr (LinearEquiv.refl ℤ T))
  have hrank_prod : Module.rank ℤ ((Fin d → ℤ) × T) = (d : Cardinal) := by
    apply le_antisymm
    · rw [Module.rank_def]
      refine ciSup_le fun ⟨s, hs⟩ => ?_
      have hs' : LinearIndependent ℤ (fun x : s => x.1) := hs
      have hli : LinearIndependent ℤ (fun x : s => x.1.1) := by
        rw [linearIndependent_iff'] at hs' ⊢
        intro t g hsum i hi
        have hN_ne : (Fintype.card T : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr Fintype.card_ne_zero
        have hsum' : ∑ j ∈ t, ((Fintype.card T : ℤ) * g j) • (j : (Fin d → ℤ) × T) = 0 := by
          apply Prod.ext
          · simp only [Prod.fst_sum, Prod.smul_fst, Prod.fst_zero, mul_smul, ← Finset.smul_sum,
              hsum, smul_zero]
          · simp only [Prod.snd_sum, Prod.smul_snd, Prod.snd_zero]
            refine Finset.sum_eq_zero fun j _ => ?_
            rw [mul_comm, mul_smul, natCast_zsmul, card_nsmul_eq_zero, smul_zero]
        have h0 := hs' t (fun j => (Fintype.card T : ℤ) * g j) hsum' i hi
        exact (mul_eq_zero.mp h0).resolve_left hN_ne
      have hle := hli.cardinal_le_rank
      have hfd : Module.rank ℤ (Fin d → ℤ) = (d : Cardinal) := by
        rw [rank_fun']
        simp
      exact hle.trans_eq hfd
    · have hli : LinearIndependent ℤ (fun i : Fin d => (Pi.single i (1 : ℤ), (0 : T))) := by
        rw [linearIndependent_iff']
        intro t g hsum i hi
        have h1 := congrFun (congrArg Prod.fst hsum) i
        simp only [Prod.fst_sum, Prod.smul_fst, Prod.fst_zero, Finset.sum_apply, Pi.smul_apply,
          smul_eq_mul, Pi.zero_apply, Pi.single_apply, mul_ite, mul_one, mul_zero] at h1
        rw [Finset.sum_ite_eq] at h1
        simpa [hi] using h1
      have hle := hli.cardinal_le_rank
      simpa using hle
  have hfinrank_A : Module.finrank ℤ A = d := by
    rw [φ.finrank_eq, Module.finrank, hrank_prod, Cardinal.toNat_natCast]
  rw [hfinrank_A]
  let fA := nsmulAddMonoidHom (α := A) 2
  let fT := nsmulAddMonoidHom (α := T) 2
  -- Kernel equivalence: A[2] ≃ T[2]
  have hker : Nat.card fA.ker = Nat.card fT.ker := by
    let eker : fA.ker ≃ fT.ker :=
      { toFun := fun x => ⟨(φ x.1).2, by
          change (2 : ℕ) • (φ x.1).2 = 0
          have hx : (2 : ℕ) • x.1 = 0 := x.2
          have h := congrArg (fun a => (φ a).2) hx
          simpa [map_nsmul] using h⟩
        invFun := fun y => ⟨φ.symm (0, y.1), by
          change (2 : ℕ) • φ.symm (0, y.1) = 0
          rw [← map_nsmul]
          have hy : (2 : ℕ) • y.1 = 0 := y.2
          simp [hy]⟩
        left_inv := fun x => by
          apply Subtype.ext
          have hx1 : (φ x.1).1 = 0 := by
            have hx : (2 : ℕ) • x.1 = 0 := x.2
            have h := congrArg (fun a => (φ a).1) hx
            simp only [map_nsmul, Prod.smul_fst, map_zero, Prod.fst_zero] at h
            funext i
            have hi := congrFun h i
            simp only [Pi.smul_apply, nsmul_eq_mul, Pi.zero_apply] at hi
            simp only [Pi.zero_apply]
            omega
          apply φ.injective
          simp [Prod.ext_iff, hx1]
        right_inv := fun y => by
          apply Subtype.ext
          simp }
    exact Nat.card_congr eker
  -- Cokernel equivalence: A / 2A ≃ (Fin d → ZMod 2) × (T / 2T)
  let ψ : A →+ (Fin d → ZMod 2) × (T ⧸ fT.range) :=
    { toFun := fun a => (fun i => ((φ a).1 i : ZMod 2), QuotientAddGroup.mk (φ a).2)
      map_zero' := by ext <;> simp
      map_add' := fun a b => by
        ext i
        · simp
        · simp }
  have hψ_surj : Function.Surjective ψ := by
    rintro ⟨v, q⟩
    induction q using QuotientAddGroup.induction_on with
    | H t =>
      refine ⟨φ.symm (fun i => (v i).val, t), ?_⟩
      apply Prod.ext
      · funext i
        simp [ψ]
      · simp [ψ]
  have hψ_ker : ψ.ker = fA.range := by
    ext a
    simp only [AddMonoidHom.mem_ker, AddMonoidHom.mem_range, Prod.ext_iff, ψ,
      AddMonoidHom.coe_mk, ZeroHom.coe_mk, Prod.fst_zero, Prod.snd_zero, funext_iff, Pi.zero_apply,
      QuotientAddGroup.eq_zero_iff]
    constructor
    · rintro ⟨hv, ht⟩
      obtain ⟨t, ht'⟩ := ht
      have heven : ∀ i, ∃ k : ℤ, (2 : ℕ) • k = (φ a).1 i := by
        intro i
        have hi : ((φ a).1 i : ZMod 2) = 0 := hv i
        rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hi
        obtain ⟨k, hk⟩ := hi
        exact ⟨k, by simpa [nsmul_eq_mul] using hk.symm⟩
      choose u hu using heven
      refine ⟨φ.symm (u, t), ?_⟩
      apply φ.injective
      change φ ((2 : ℕ) • φ.symm (u, t)) = φ a
      rw [map_nsmul, LinearEquiv.apply_symm_apply]
      apply Prod.ext
      · funext i
        exact hu i
      · exact ht'
    · rintro ⟨b, rfl⟩
      refine ⟨fun i => ?_, ⟨(φ b).2, by simp [fA, fT, map_nsmul]⟩⟩
      change ((φ ((2 : ℕ) • b)).1 i : ZMod 2) = 0
      rw [map_nsmul]
      simp only [Prod.smul_fst, Pi.smul_apply, nsmul_eq_mul, Int.cast_mul, Nat.cast_ofNat]
      have h2 : ((2 : ℤ) : ZMod 2) = 0 := rfl
      rw [h2, zero_mul]
  have hcoker_equiv : (A ⧸ fA.range) ≃ ((Fin d → ZMod 2) × (T ⧸ fT.range)) :=
    (QuotientAddGroup.quotientAddEquivOfEq hψ_ker.symm).toEquiv.trans
      (QuotientAddGroup.quotientKerEquivOfSurjective ψ hψ_surj).toEquiv
  rw [Nat.card_congr hcoker_equiv, Nat.card_prod, Nat.card_pi, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]
  have hz2 : Nat.card (ZMod 2) = 2 := by rw [Nat.card_eq_fintype_card, ZMod.card]
  simp only [hz2]
  rw [card_coker_eq_card_ker_of_finite fT, hker]

theorem OMA.solution :
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R3_H3_R4_H2_R1.H3 := by
  intro A B _ _ _ _
  dsimp only
  intro r c m hT hD hs
  have hc : c = 0 := by
    by_contra hc0
    have h2c : 2 ≤ 2 ^ c := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ c := Nat.pow_le_pow_right (by norm_num) (Nat.pos_of_ne_zero hc0)
    have hgrow : ∀ k : ℕ, (2 ^ c) ^ k * Nat.card {x : B // (2 ^ m : ℕ) • x = 0} =
        Nat.card {x : B // (2 ^ (m + k) : ℕ) • x = 0} := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        have hstep := (hs (m + k) (Nat.le_add_right m k)).2
        rw [← Nat.add_assoc, hstep, ← ih, pow_succ]
        ring
    have hsm_pos : 1 ≤ Nat.card {x : B // (2 ^ m : ℕ) • x = 0} := (hs m le_rfl).1
    let N := Nat.card B
    have hlt : N < 2 ^ N := Nat.lt_two_pow_self
    have hpow : 2 ^ N ≤ (2 ^ c) ^ N := Nat.pow_le_pow_left h2c N
    have hle1 : (2 ^ c) ^ N ≤ Nat.card {x : B // (2 ^ (m + N) : ℕ) • x = 0} := by
      rw [← hgrow N]
      exact Nat.le_mul_of_pos_right _ hsm_pos
    have hle2 : Nat.card {x : B // (2 ^ (m + N) : ℕ) • x = 0} ≤ N :=
      Finite.card_subtype_le _
    omega
  rw [hc, add_zero]
  have hmain := card_mod_two_eq_pow_finrank_mul_ker A
  have heq : 2 ^ r * Nat.card (nsmulAddMonoidHom (α := A) 2).ker =
      2 ^ Module.finrank ℤ A * Nat.card (nsmulAddMonoidHom (α := A) 2).ker :=
    hD.symm.trans hmain
  have hpow_eq : 2 ^ r = 2 ^ Module.finrank ℤ A := Nat.eq_of_mul_eq_mul_right hT heq
  exact Nat.pow_right_injective (by norm_num) hpow_eq
