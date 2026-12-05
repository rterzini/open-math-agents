import OMAStatements.S_mo_102523
import Mathlib

open MvPolynomial

theorem OMA.solution : type_of% @OMA.S_mo_102523.main := by
  intro k _ m G _ X _ x
  let S : Set (Fin m → k) := Set.range (fun g : G => (↑(g • x) : Fin m → k))
  let f : Fin m → G → k := fun i g => (g • x).val i
  let φ : MvPolynomial (Fin m) k →ₐ[k] (G → k) := MvPolynomial.aeval f
  have hφ_apply : ∀ p : MvPolynomial (Fin m) k, ∀ g : G, φ p g = eval (↑(g • x) : Fin m → k) p := by
    intro p g
    have hcomp : (Pi.evalAlgHom k (fun _ : G => k) g).comp φ =
        MvPolynomial.aeval (fun i => (g • x).val i) := by
      apply MvPolynomial.algHom_ext
      intro i
      change (Pi.evalAlgHom k (fun _ : G => k) g) (φ (MvPolynomial.X i)) = _
      rw [MvPolynomial.aeval_X, MvPolynomial.aeval_X]
      rfl
    have h1 := AlgHom.congr_fun hcomp p
    simpa [AlgHom.coe_comp, Function.comp_apply, Pi.evalAlgHom_apply,
      MvPolynomial.coe_aeval_eq_eval] using h1
  have hker : OMA.S_mo_102523.van (OMA.S_mo_102523.zcl S) = RingHom.ker φ.toRingHom := by
    ext p
    simp only [OMA.S_mo_102523.van, OMA.S_mo_102523.zcl, Ideal.mem_iInf,
      RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    constructor
    · intro hp
      ext g
      rw [hφ_apply]
      have hg : (↑(g • x) : Fin m → k) ∈ {y | ∀ q ∈ OMA.S_mo_102523.van S, eval y q = 0} := by
        intro q hq
        rw [OMA.S_mo_102523.van, Ideal.mem_iInf] at hq
        exact hq ⟨_, ⟨g, rfl⟩⟩
      exact hp ⟨_, hg⟩
    · intro hp y
      exact y.2 p (by
        change p ∈ ⨅ z : S, RingHom.ker (eval z.val)
        rw [Ideal.mem_iInf]
        rintro ⟨_, ⟨g, rfl⟩⟩
        change eval (↑(g • x) : Fin m → k) p = 0
        rw [← hφ_apply, hp]
        rfl)
  have hrange : φ.range = Algebra.adjoin k (Set.range f) := by
    refine le_antisymm ?_ ?_
    · rintro _ ⟨p, rfl⟩
      change φ p ∈ Algebra.adjoin k (Set.range f)
      induction p using MvPolynomial.induction_on with
      | C a =>
        rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes]
        exact Subalgebra.algebraMap_mem _ _
      | add p q hp hq =>
        rw [map_add]
        exact Subalgebra.add_mem _ hp hq
      | mul_X p i hp =>
        rw [map_mul]
        refine Subalgebra.mul_mem _ hp (Algebra.subset_adjoin ⟨i, ?_⟩)
        ext g
        change f i g = φ (MvPolynomial.X i) g
        rw [MvPolynomial.aeval_X]
    · rw [Algebra.adjoin_le_iff]
      rintro _ ⟨i, rfl⟩
      refine ⟨MvPolynomial.X i, ?_⟩
      ext g
      change φ (MvPolynomial.X i) g = f i g
      rw [MvPolynomial.aeval_X]
  let e : φ.range ≃ₐ[k] Algebra.adjoin k (Set.range f) := Subalgebra.equivOfEq _ _ hrange
  let ψ : MvPolynomial (Fin m) k →ₐ[k] Algebra.adjoin k (Set.range f) :=
    e.toAlgHom.comp φ.rangeRestrict
  have hψ_surj : Function.Surjective ψ := by
    intro y
    obtain ⟨p, hp⟩ := φ.rangeRestrict_surjective (e.symm y)
    refine ⟨p, ?_⟩
    change e (φ.rangeRestrict p) = y
    rw [hp, AlgEquiv.apply_symm_apply]
  have hψ_ker : RingHom.ker ψ.toRingHom = RingHom.ker φ.toRingHom := by
    ext p
    rw [RingHom.mem_ker, RingHom.mem_ker]
    change ψ p = 0 ↔ φ p = 0
    rw [Subtype.ext_iff]
    rfl
  refine ⟨(Ideal.quotientEquivAlgOfEq k (hker.trans hψ_ker.symm)).trans
    (Ideal.quotientKerAlgEquivOfSurjective hψ_surj)⟩
