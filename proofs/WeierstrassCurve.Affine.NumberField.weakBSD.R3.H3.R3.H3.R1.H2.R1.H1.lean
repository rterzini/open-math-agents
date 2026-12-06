import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H3_R3_H3_R1_H2_R1
import Mathlib

/-!
# Proof of `WeierstrassCurve.Affine.NumberField.weakBSD.R3.H3.R3.H3.R1.H2.R1.H1`

Shows `E.LFunction 1 = 1` for every elliptic curve `E` over a number field `K`.
Every local Euler factor satisfies `f p 1 = (PowerSeries.invOfUnit _ 1).constantCoeff = 1`,
hence every finite partial product evaluates to `1` at `1`; passing to the pointwise Euler
product (`tprod` in the discrete-pointwise topology on `ArithmeticFunction ℤ`) yields
`E.LFunction 1 = 1` whether or not the product converges.
-/

namespace WeakBSD_LFunctionOne

open Filter ArithmeticFunction

private lemma finset_prod_apply_one {ι R : Type*} [CommSemiring R]
    (f : ι → ArithmeticFunction R) (hf : ∀ i, f i 1 = 1) (s : Finset ι) :
    (∏ i ∈ s, f i) 1 = 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, ArithmeticFunction.mul_apply, Nat.divisorsAntidiagonal_one,
      Finset.sum_singleton, hf a, ih, mul_one]

private lemma eulerProduct_apply_one {ι R : Type*} [CommSemiring R]
    (f : ι → ArithmeticFunction R) (hf : ∀ i, f i 1 = 1) :
    ArithmeticFunction.eulerProduct f 1 = 1 := by
  let : UniformSpace R := ⊥
  let : UniformSpace (ArithmeticFunction R) :=
    .comap ((↑) : ArithmeticFunction R → (ℕ → R)) inferInstance
  have hcont : Continuous (fun g : ArithmeticFunction R => g 1) :=
    (continuous_apply (1 : ℕ)).comp continuous_induced_dom
  by_cases hmul : Multipliable f
  · have hlim : Tendsto (fun s : Finset ι => (∏ i ∈ s, f i) 1) atTop
        (nhds (ArithmeticFunction.eulerProduct f 1)) :=
      (hcont.tendsto _).comp hmul.hasProd
    have hconst : (fun s : Finset ι => (∏ i ∈ s, f i) 1) = fun _ => (1 : R) := by
      funext s
      exact finset_prod_apply_one f hf s
    rw [hconst] at hlim
    have : DiscreteTopology R := ⟨rfl⟩
    exact tendsto_nhds_unique hlim tendsto_const_nhds
  · rw [ArithmeticFunction.eulerProduct, tprod_eq_one_of_not_multipliable hmul]
    simp

private theorem target_proof :
    OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H3_R3_H3_R1_H2_R1.H1 := by
  intro K _ _ _ E _
  unfold WeierstrassCurve.LFunction
  apply eulerProduct_apply_one
  intro p
  unfold WeierstrassCurve.localEulerFactor WeierstrassCurve.localPowerSeries
  rw [ArithmeticFunction.ofPowerSeries_apply_one, PowerSeries.constantCoeff_invOfUnit]
  simp

end WeakBSD_LFunctionOne

theorem OMA.solution :
    OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H3_R3_H3_R1_H2_R1.H1 :=
  WeakBSD_LFunctionOne.target_proof
