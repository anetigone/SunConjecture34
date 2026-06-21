import SunFormalization.SunConjecture34.Reduction
import SunFormalization.SunConjecture34.Legendre
import SunFormalization.SunConjecture34.GaussSums
import SunFormalization.SunConjecture34.RootSums
import SunFormalization.SunConjecture34.VsemirnovProducts
import SunFormalization.SunConjecture34.VsemirnovFactorization
import SunFormalization.SunConjecture34.VsemirnovScalars
import Mathlib.RingTheory.RootsOfUnity.Complex

set_option linter.style.header false

/-!
Temporary axiom boundary for the remaining inverse-data part of the paper proof.

The theorem below derives the main statement from a single explicit block
inverse-data axiom matching the remaining Vsemirnov/Schur-Pfaffian part of the
paper: determinant of the full Chapman matrix, the Schur comparison that
translates the right-bottom inverse entry to the first upper-right entry
(now derived from a concrete full Chapman inverse-entry equality), the full
Vsemirnov `λVDUDV` factorization supplying the `d` and `r` entries, the endpoint
resolvent/product identities giving `L_{-1}` and `L_1`, and formal scalar
resolvent series coefficient comparisons leading to `L_3`, `M_1`, and `M_3`.
The upper-right entries themselves, the `γ=C⁻¹1` entries, the full
right-bottom skew block, `d^2=1`, `γ_n^2=1`, and the conversion from ratio data
to the reduction's product/equality data are now derived from definitions,
skew-symmetry, the full factorization, and scalar algebra. This file is useful
for wiring cssc and downstream imports, but it is not a complete formal
verification.
-/

namespace SunFormalization
namespace SunConjecture34

noncomputable section

open AddChar MulChar ZMod

lemma reductionFullBlock_vsemirnov_factorized_entries
    {p n : Nat} [Fact p.Prime] (omega lambda Delta : Complex)
    [Invertible (vsemirnovSchurMatrix p n omega)]
    (hn1 : 1 <= n) (hn2 : 2 <= n)
    (hp : p = 2 * n + 1) (homega : IsPrimitiveRoot omega p)
    (hlambda : lambda ≠ 0) (hnodd : Odd n)
    (hDelta : Delta = ∏ j ∈ Finset.range (n + 1), vsemirnovA p omega j)
    (hC :
      chapmanBlock p (n + 1) = lambda •
        (vsemirnovV n omega * vsemirnovD n omega *
          vsemirnovU p n omega * vsemirnovD n omega * vsemirnovV n omega)) :
    (reductionFullBlock p n hn1)⁻¹.toBlocks₁₂
        (⟨0, by omega⟩ : Fin (n - 1)) 1 =
      lambda⁻¹ *
        dotProduct
          ((-(Delta ^ 2)) •
            schurInvPowerVector (fun k : Fin (n + 1) => vsemirnovA p omega k.val))
          ((vsemirnovSchurMatrix p n omega)⁻¹.mulVec
            (schurPowerVector (fun k : Fin (n + 1) => vsemirnovA p omega k.val) 1)) ∧
    (reductionFullBlock p n hn1)⁻¹.toBlocks₁₂
        (⟨0, by omega⟩ : Fin (n - 1)) 0 =
      lambda⁻¹ *
        dotProduct
          ((-(Delta ^ 2)) •
            schurInvPowerVector (fun k : Fin (n + 1) => vsemirnovA p omega k.val))
          ((vsemirnovSchurMatrix p n omega)⁻¹.mulVec
            (schurPowerVector (fun k : Fin (n + 1) => vsemirnovA p omega k.val) 3 -
              (∑ j ∈ Finset.range (n + 1), omega ^ (2 * j)) •
                schurPowerVector (fun k : Fin (n + 1) => vsemirnovA p omega k.val) 1)) := by
  constructor
  · rw [reductionFullBlock_inv_toBlocks₁₂_zero_one p n hn1 hn2]
    exact vsemirnov_factorized_inverse_zero_top_entry_of_factorization
      omega lambda Delta (chapmanBlock p (n + 1)) hp homega hlambda
      hnodd hDelta hC
  · rw [reductionFullBlock_inv_toBlocks₁₂_zero_zero p n hn1 hn2]
    exact vsemirnov_factorized_inverse_zero_pred_entry_of_factorization
      omega lambda Delta (chapmanBlock p (n + 1)) hp homega hlambda
      (by omega) hnodd hDelta hC

lemma reductionFullBlock_vsemirnov_bottom_entry
    {p n : Nat} [Fact p.Prime] (omega lambda : Complex)
    [Invertible (vsemirnovSchurMatrix p n omega)]
    (hn1 : 1 <= n)
    (hp : p = 2 * n + 1) (homega : IsPrimitiveRoot omega p)
    (hlambda : lambda ≠ 0) (hn : 0 < n)
    (hC :
      chapmanBlock p (n + 1) = lambda •
        (vsemirnovV n omega * vsemirnovD n omega *
          vsemirnovU p n omega * vsemirnovD n omega * vsemirnovV n omega)) :
    (reductionFullBlock p n hn1)⁻¹.toBlocks₂₂ 0 1 =
      lambda⁻¹ *
        dotProduct
          (schurPowerVector (fun k : Fin (n + 1) => vsemirnovA p omega k.val) 3 -
            (∑ j ∈ Finset.range (n + 1), omega ^ (2 * j)) •
              schurPowerVector (fun k : Fin (n + 1) => vsemirnovA p omega k.val) 1)
          ((vsemirnovSchurMatrix p n omega)⁻¹.mulVec
            (schurPowerVector (fun k : Fin (n + 1) => vsemirnovA p omega k.val) 1)) := by
  rw [reductionFullBlock_inv_toBlocks₂₂_zero_one p n hn1]
  exact vsemirnov_factorized_inverse_pred_top_entry_of_factorization
    omega lambda (chapmanBlock p (n + 1)) hp homega hlambda hn hC

lemma reductionFullBlock_entry_eq_of_chapmanBlock_entry_eq
    {p n : Nat} [Fact p.Prime] (hn1 : 1 <= n) (hn2 : 2 <= n)
    (hentry :
      (chapmanBlock p (n + 1))⁻¹
          (⟨n - 1, by omega⟩ : Fin (n + 1)) (Fin.last n) =
        (chapmanBlock p (n + 1))⁻¹
          (⟨0, by omega⟩ : Fin (n + 1)) (Fin.last n)) :
    (reductionFullBlock p n hn1)⁻¹.toBlocks₂₂ 0 1 =
      (reductionFullBlock p n hn1)⁻¹.toBlocks₁₂
        (⟨0, by omega⟩ : Fin (n - 1)) 1 := by
  rw [reductionFullBlock_inv_toBlocks₂₂_zero_one p n hn1]
  rw [reductionFullBlock_inv_toBlocks₁₂_zero_one p n hn1 hn2]
  exact hentry

lemma vsemirnov_translated_entry_of_reductionFullBlock_entry
    {p n : Nat} [Fact p.Prime] (omega lambda Delta : Complex)
    [Invertible (vsemirnovSchurMatrix p n omega)]
    (hn1 : 1 <= n) (hn2 : 2 <= n)
    (hp : p = 2 * n + 1) (homega : IsPrimitiveRoot omega p)
    (hlambda : lambda ≠ 0) (hnodd : Odd n)
    (hDelta : Delta = ∏ j ∈ Finset.range (n + 1), vsemirnovA p omega j)
    (hC :
      chapmanBlock p (n + 1) = lambda •
        (vsemirnovV n omega * vsemirnovD n omega *
          vsemirnovU p n omega * vsemirnovD n omega * vsemirnovV n omega))
    (hentry :
      (reductionFullBlock p n hn1)⁻¹.toBlocks₂₂ 0 1 =
        (reductionFullBlock p n hn1)⁻¹.toBlocks₁₂
          (⟨0, by omega⟩ : Fin (n - 1)) 1) :
    dotProduct
        (schurPowerVector (fun k : Fin (n + 1) => vsemirnovA p omega k.val) 3)
        ((vsemirnovSchurMatrix p n omega)⁻¹.mulVec
          (schurPowerVector (fun k : Fin (n + 1) => vsemirnovA p omega k.val) 1)) =
      -(Delta ^ 2) *
        schurInvLeftPowerScalar (vsemirnovSchurMatrix p n omega)
          (fun k : Fin (n + 1) => vsemirnovA p omega k.val) 1 := by
  let a : Fin (n + 1) → Complex := fun k => vsemirnovA p omega k.val
  let K : Matrix (Fin (n + 1)) (Fin (n + 1)) Complex :=
    vsemirnovSchurMatrix p n omega
  let S : Complex := ∑ j ∈ Finset.range (n + 1), omega ^ (2 * j)
  have hbottom :
      (reductionFullBlock p n hn1)⁻¹.toBlocks₂₂ 0 1 =
        lambda⁻¹ *
          dotProduct
            (schurPowerVector a 3 - S • schurPowerVector a 1)
            (K⁻¹.mulVec (schurPowerVector a 1)) := by
    simpa [K, a, S] using
      reductionFullBlock_vsemirnov_bottom_entry
        (p := p) (n := n) omega lambda hn1 hp homega hlambda
        (by omega : 0 < n) hC
  have htop :
      (reductionFullBlock p n hn1)⁻¹.toBlocks₁₂
          (⟨0, by omega⟩ : Fin (n - 1)) 1 =
        lambda⁻¹ *
          dotProduct
            ((-(Delta ^ 2)) • schurInvPowerVector a)
            (K⁻¹.mulVec (schurPowerVector a 1)) := by
    simpa [K, a, S] using
      (reductionFullBlock_vsemirnov_factorized_entries
        (p := p) (n := n) omega lambda Delta hn1 hn2 hp homega
        hlambda hnodd hDelta hC).1
  have hraw :
      lambda⁻¹ *
          dotProduct
            (schurPowerVector a 3 - S • schurPowerVector a 1)
            (K⁻¹.mulVec (schurPowerVector a 1)) =
        lambda⁻¹ *
          dotProduct
            ((-(Delta ^ 2)) • schurInvPowerVector a)
            (K⁻¹.mulVec (schurPowerVector a 1)) := by
    calc
      lambda⁻¹ *
          dotProduct
            (schurPowerVector a 3 - S • schurPowerVector a 1)
            (K⁻¹.mulVec (schurPowerVector a 1)) =
          (reductionFullBlock p n hn1)⁻¹.toBlocks₂₂ 0 1 := hbottom.symm
      _ = (reductionFullBlock p n hn1)⁻¹.toBlocks₁₂
          (⟨0, by omega⟩ : Fin (n - 1)) 1 := hentry
      _ = lambda⁻¹ *
          dotProduct
            ((-(Delta ^ 2)) • schurInvPowerVector a)
            (K⁻¹.mulVec (schurPowerVector a 1)) := htop
  have hdot :
      dotProduct
          (schurPowerVector a 3 - S • schurPowerVector a 1)
          (K⁻¹.mulVec (schurPowerVector a 1)) =
        dotProduct
          ((-(Delta ^ 2)) • schurInvPowerVector a)
          (K⁻¹.mulVec (schurPowerVector a 1)) :=
    mul_left_cancel₀ (inv_ne_zero hlambda) hraw
  have hKinvSkew : K⁻¹.transpose = -K⁻¹ := by
    simpa [K] using vsemirnovSchurMatrix_inv_transpose p n omega
  have hdrop :
      dotProduct
          (schurPowerVector a 3 - S • schurPowerVector a 1)
          (K⁻¹.mulVec (schurPowerVector a 1)) =
        dotProduct (schurPowerVector a 3)
          (K⁻¹.mulVec (schurPowerVector a 1)) :=
    dotProduct_sub_smul_self_inv_mulVec_eq_of_inv_skew K
      (schurPowerVector a 1) (schurPowerVector a 3) S hKinvSkew
  have hrhs :
      dotProduct
          ((-(Delta ^ 2)) • schurInvPowerVector a)
          (K⁻¹.mulVec (schurPowerVector a 1)) =
        -(Delta ^ 2) * schurInvLeftPowerScalar K a 1 :=
    schurFactorizedDEntry_eq_invLeftScalar K a Delta
  rw [hdrop, hrhs] at hdot
  simpa [K, a] using hdot

lemma reductionFullBlock_vsemirnov_gamma_entries
    {p n : Nat} [Fact p.Prime] (omega lambda Delta : Complex)
    [Invertible (vsemirnovSchurMatrix p n omega)]
    (hn1 : 1 <= n) (hn2 : 2 <= n)
    (hp : p = 2 * n + 1) (homega : IsPrimitiveRoot omega p)
    (hlambda : lambda ≠ 0) (hnodd : Odd n)
    (hDelta : Delta = ∏ j ∈ Finset.range (n + 1), vsemirnovA p omega j)
    (hC :
      chapmanBlock p (n + 1) = lambda •
        (vsemirnovV n omega * vsemirnovD n omega *
          vsemirnovU p n omega * vsemirnovD n omega * vsemirnovV n omega)) :
    ((reductionFullBlock p n hn1)⁻¹.mulVec
        (fun _ : Fin (n - 1) ⊕ Fin 2 => (1 : Complex))) (Sum.inr (1 : Fin 2)) =
      ((vsemirnovGPoly n omega).derivative.eval 1) / lambda *
        schurLScalar (vsemirnovSchurMatrix p n omega)
          (fun k : Fin (n + 1) => vsemirnovA p omega k.val)
          (0 : Fin (n + 1)) 1 ∧
    ((reductionFullBlock p n hn1)⁻¹.mulVec
        (fun _ : Fin (n - 1) ⊕ Fin 2 => (1 : Complex))) (Sum.inr (0 : Fin 2)) =
      ((vsemirnovGPoly n omega).derivative.eval 1) / lambda *
        (schurLScalar (vsemirnovSchurMatrix p n omega)
            (fun k : Fin (n + 1) => vsemirnovA p omega k.val)
            (0 : Fin (n + 1)) 3 -
          (∑ j ∈ Finset.range (n + 1), omega ^ (2 * j)) *
            schurLScalar (vsemirnovSchurMatrix p n omega)
              (fun k : Fin (n + 1) => vsemirnovA p omega k.val)
              (0 : Fin (n + 1)) 1) ∧
    ((reductionFullBlock p n hn1)⁻¹.mulVec
        (fun _ : Fin (n - 1) ⊕ Fin 2 => (1 : Complex)))
        (Sum.inl (⟨0, by omega⟩ : Fin (n - 1))) =
      -((((vsemirnovGPoly n omega).derivative.eval 1) * Delta ^ 2) / lambda) *
        schurInvPowerLScalar (vsemirnovSchurMatrix p n omega)
          (fun k : Fin (n + 1) => vsemirnovA p omega k.val)
          (0 : Fin (n + 1)) := by
  constructor
  · rw [reductionFullBlock_inv_mulVec_one_inr_one p n hn1]
    exact vsemirnov_factorized_inverse_mulVec_one_top_of_factorization
      omega lambda (chapmanBlock p (n + 1)) hp homega hlambda hC
  constructor
  · rw [reductionFullBlock_inv_mulVec_one_inr_zero p n hn1]
    exact vsemirnov_factorized_inverse_mulVec_one_pred_of_factorization
      omega lambda (chapmanBlock p (n + 1)) hp homega hlambda (by omega) hC
  · rw [reductionFullBlock_inv_mulVec_one_inl_zero p n hn1 hn2]
    exact vsemirnov_factorized_inverse_mulVec_one_zero_of_factorization
      omega lambda Delta (chapmanBlock p (n + 1)) hp homega hlambda hnodd hDelta hC

axiom block_inverse_data_axiom
    (p : Nat) [Fact p.Prime] [NeZero p] (hp7 : 7 <= p) (hp4 : p % 4 = 3) :
    let chi : MulChar (ZMod p) Complex :=
      (quadraticChar (ZMod p)).ringHomComp (Int.castRingHom Complex)
    let omega : Complex := Complex.exp (2 * (Real.pi : Complex) * Complex.I / (p : Complex))
    let homegaPrim : IsPrimitiveRoot omega p := by
      dsimp [omega]
      simpa using Complex.isPrimitiveRoot_exp p (by omega : p ≠ 0)
    let psi : AddChar (ZMod p) Complex :=
      AddChar.zmodChar p homegaPrim.pow_eq_one
    let tau2 : Complex := gaussSum chi (psi.mulShift (2 : ZMod p))
    let Delta : Complex :=
      ∏ i ∈ Finset.range (p / 2 + 1), vsemirnovA p omega i
    let eta : Complex := omega⁻¹ ^ ((p + 1) / 4)
    let lambda : Complex := -tau2 * eta
    let a : Fin (p / 2 + 1) → Complex :=
      fun k => vsemirnovA p omega k.val
    let K : Matrix (Fin (p / 2 + 1)) (Fin (p / 2 + 1)) Complex :=
      vsemirnovSchurMatrix p (p / 2) omega
    let e0 : Fin (p / 2 + 1) := ⟨0, by omega⟩
    let LSeries : PowerSeries Complex :=
      PowerSeries.C Delta *
        schurNormalizedResolventProductSeries
          (Finset.univ : Finset (Fin (p / 2 + 1)))
          a
    let E0Series : PowerSeries Complex :=
      schurResolventScalarSeries K a (Pi.single e0 (1 : Complex))
    let MSeries : PowerSeries Complex :=
      schurOneSubNormalizedResolventProductDivXSeries
        (Finset.univ : Finset (Fin (p / 2 + 1)))
        a
    let InvLeftSeries : PowerSeries Complex :=
      schurInvLeftResolventScalarSeries K a
    (chapmanBlock p (p / 2 + 1)).det = 1 ∧
    (chapmanBlock p (p / 2 + 1))⁻¹
        (⟨p / 2 - 1, by omega⟩ : Fin (p / 2 + 1)) (Fin.last (p / 2)) =
      (chapmanBlock p (p / 2 + 1))⁻¹
        (⟨0, by omega⟩ : Fin (p / 2 + 1)) (Fin.last (p / 2)) ∧
    chapmanBlock p (p / 2 + 1) =
      lambda •
        (vsemirnovV (p / 2) omega * vsemirnovD (p / 2) omega *
          vsemirnovU p (p / 2) omega * vsemirnovD (p / 2) omega *
          vsemirnovV (p / 2) omega) ∧
    schurResolventScalar K a (Pi.single e0 (1 : Complex)) 0 =
      schurResolventProduct (Finset.univ : Finset (Fin (p / 2 + 1))) a 0 ∧
    schurResolventScalarInfinity K a (Pi.single e0 (1 : Complex)) =
      schurResolventProductInfinity
        (Finset.univ : Finset (Fin (p / 2 + 1))) a ∧
    PowerSeries.coeff 2 E0Series =
      PowerSeries.coeff 2 LSeries ∧
    PowerSeries.coeff 0 InvLeftSeries =
      PowerSeries.coeff 0 MSeries ∧
    PowerSeries.coeff 2 InvLeftSeries =
      PowerSeries.coeff 2 MSeries

theorem sun_conjecture_3_4_from_axiom
    (p : Nat) [Fact p.Prime] (hp7 : 7 <= p) (hp4 : p % 4 = 3) :
    Statement p := by
  haveI : NeZero p := ⟨by omega⟩
  let chi : MulChar (ZMod p) Complex :=
    (quadraticChar (ZMod p)).ringHomComp (Int.castRingHom Complex)
  let omega : Complex := Complex.exp (2 * (Real.pi : Complex) * Complex.I / (p : Complex))
  have homegaPrim : IsPrimitiveRoot omega p := by
    dsimp [omega]
    simpa using Complex.isPrimitiveRoot_exp p (by omega : p ≠ 0)
  let psi : AddChar (ZMod p) Complex := AddChar.zmodChar p homegaPrim.pow_eq_one
  let tau : Complex := gaussSum chi psi
  let tau2 : Complex := gaussSum chi (psi.mulShift (2 : ZMod p))
  let A : Matrix (Fin (p / 2 - 1) ⊕ Fin 2) (Fin (p / 2 - 1) ⊕ Fin 2) Complex :=
    reductionFullBlock p (p / 2) (by omega : 1 <= p / 2)
  let i0 : Fin (p / 2 - 1) := ⟨0, by omega⟩
  let d : Complex := A⁻¹.toBlocks₁₂ i0 1
  let r : Complex := A⁻¹.toBlocks₁₂ i0 0
  let Delta : Complex := ∏ i ∈ Finset.range (p / 2 + 1), vsemirnovA p omega i
  let h : Complex := (vsemirnovGPoly (p / 2) omega).derivative.eval 1
  let a : Fin (p / 2 + 1) → Complex :=
    fun k => vsemirnovA p omega k.val
  let K : Matrix (Fin (p / 2 + 1)) (Fin (p / 2 + 1)) Complex :=
    vsemirnovSchurMatrix p (p / 2) omega
  let e0 : Fin (p / 2 + 1) := ⟨0, by omega⟩
  have hdata := block_inverse_data_axiom p hp7 hp4
  dsimp only at hdata
  rcases hdata with ⟨
    hdetC, hReductionEntryRaw, hVsemirnovFactorizationRaw, hSchurSingleZeroRaw,
    hSchurSingleInfinityRaw, hSchurL3CoeffRaw,
    hInvM1ResolventRaw, hInvM3CoeffRaw⟩
  let S : Complex := ∑ i ∈ Finset.range (p / 2 + 1), omega ^ (2 * i)
  let delta2 : Complex :=
    ∑ i ∈ Finset.range (p / 2 + 1),
      (vsemirnovA p omega i ^ 2 - (vsemirnovA p omega i)⁻¹ ^ 2)
  let delta1 : Complex :=
    ∑ i ∈ Finset.range (p / 2 + 1),
      (vsemirnovA p omega i - (vsemirnovA p omega i)⁻¹)
  let delta3 : Complex :=
    ∑ i ∈ Finset.range (p / 2 + 1),
      (vsemirnovA p omega i ^ 3 - (vsemirnovA p omega i)⁻¹ ^ 3)
  let rho1 : Complex := delta1
  let rho2 : Complex := (delta1 ^ 2 + delta2) / 2
  let rho3 : Complex := (delta1 ^ 3 + 3 * delta1 * delta2 + 2 * delta3) / 6
  let z : Complex := omega ^ (p / 2)
  let eta : Complex := omega⁻¹ ^ ((p + 1) / 4)
  let lambda : Complex := -tau2 * eta
  have hVsemirnovFactorization :
      chapmanBlock p (p / 2 + 1) =
        lambda •
          (vsemirnovV (p / 2) omega * vsemirnovD (p / 2) omega *
            vsemirnovU p (p / 2) omega * vsemirnovD (p / 2) omega *
            vsemirnovV (p / 2) omega) := by
    simpa [lambda, tau2, eta, omega] using hVsemirnovFactorizationRaw
  have hKdet : IsUnit (vsemirnovSchurMatrix p (p / 2) omega).det :=
    vsemirnovSchurMatrix_det_isUnit_of_vdu_factorization omega lambda
      (chapmanBlock p (p / 2 + 1))
      (eq_two_mul_half_add_one_of_mod_four_eq_three hp4) homegaPrim
      hdetC hVsemirnovFactorization
  letI : Invertible (vsemirnovSchurMatrix p (p / 2) omega).det :=
    hKdet.invertible
  letI : Invertible (vsemirnovSchurMatrix p (p / 2) omega) :=
    Matrix.invertibleOfDetInvertible (vsemirnovSchurMatrix p (p / 2) omega)
  let LSeries : PowerSeries Complex :=
    PowerSeries.C Delta *
      schurNormalizedResolventProductSeries
        (Finset.univ : Finset (Fin (p / 2 + 1)))
        a
  let E0Series : PowerSeries Complex :=
    schurResolventScalarSeries K a (Pi.single e0 (1 : Complex))
  let L1 : Complex := -(PowerSeries.coeff 0 LSeries)
  let L3 : Complex := L1 - PowerSeries.coeff 2 LSeries
  let Lm1 : Complex := -1 / Delta
  let MSeries : PowerSeries Complex :=
    schurOneSubNormalizedResolventProductDivXSeries
      (Finset.univ : Finset (Fin (p / 2 + 1)))
      a
  let InvLeftSeries : PowerSeries Complex := schurInvLeftResolventScalarSeries K a
  let M1 : Complex := -(PowerSeries.coeff 0 MSeries)
  let M3 : Complex := M1 - PowerSeries.coeff 2 MSeries
  have hpC : ((p : Complex) ≠ 0) := by
    exact_mod_cast (by omega : p ≠ 0)
  have htau : tau * tau = -((p : Complex)) := by
    have hsq := zmod_quadratic_gaussSum_zmodChar_sq_complex_mod_four_three
      p hp4 omega homegaPrim
    dsimp only at hsq
    simpa [tau, chi, psi, pow_two] using hsq
  have htau2 : tau2 * tau2 = -((p : Complex)) := by
    have hsq := zmod_quadratic_gaussSum_zmodChar_mulShift_two_sq_complex_mod_four_three
      p hp4 omega homegaPrim
    dsimp only at hsq
    simpa [tau2, chi, psi, pow_two] using hsq
  have homegaPow : omega ^ p = 1 := homegaPrim.pow_eq_one
  have heta : eta * eta = z := by
    dsimp [eta, z]
    exact inverse_quarter_power_sq_eq_half_power p omega hp4 homegaPow
  have hlambdaFormula : lambda = -tau2 * eta := by
    rfl
  have hlambda : lambda * lambda = -((p : Complex)) * z :=
    lambda_square_of_shifted_gauss_factor tau2 eta lambda z (p : Complex)
      htau2 heta hlambdaFormula
  have hdelta1 : delta1 = tau := by
    have h :=
      sum_vsemirnovA_sub_inv_range_eq_zmodChar_gaussSum
        (p := p) (n := p / 2) omega
        (eq_two_mul_half_add_one_of_mod_four_eq_three hp4) hp4 homegaPrim
    simpa [delta1, tau, chi, psi] using h
  have hdelta3 : delta3 = legendreComplex p 3 * tau := by
    have h :=
      sum_vsemirnovA_cube_sub_inv_cube_range_eq_legendre_three_mul_sum_sub_inv
        (p := p) (n := p / 2) omega
        (eq_two_mul_half_add_one_of_mod_four_eq_three hp4) hp7 hp4 homegaPrim
    simpa [delta3, delta1, hdelta1] using h
  have hLData :=
    vsemirnov_L1_L3_of_normalized_product_coefficients
      (p := p) omega hp4 homegaPrim Delta L1 L3 LSeries
      (by
        dsimp [L1]
        ring)
      (by
        dsimp [L3]
        ring)
      (by rfl)
  have hL1 : L1 = -Delta := by
    exact hLData.1
  have hL3 : L3 = -Delta * (1 + rho2) := by
    simpa [rho2, delta1, delta2] using hLData.2
  have hCprod :
      (∏ x ∈ Finset.range (p / 2 + 1),
          PowerSeries.C (vsemirnovA p omega x)) = PowerSeries.C Delta := by
    dsimp [Delta]
    exact
      (map_prod (PowerSeries.C : Complex →+* PowerSeries Complex)
        (fun x => vsemirnovA p omega x) (Finset.range (p / 2 + 1))).symm
  have hSchurSingleZero :
      schurResolventScalar K a (Pi.single e0 (1 : Complex)) 0 =
        schurResolventProduct (Finset.univ : Finset (Fin (p / 2 + 1))) a 0 := by
    simpa [K, a, e0, Delta, lambda, eta, omega] using hSchurSingleZeroRaw
  have hSchurSingleInfinity :
      schurResolventScalarInfinity K a (Pi.single e0 (1 : Complex)) =
        schurResolventProductInfinity
          (Finset.univ : Finset (Fin (p / 2 + 1))) a := by
    simpa [K, a, e0, Delta, lambda, eta, omega] using hSchurSingleInfinityRaw
  have hSchurL1Raw : schurLScalar K a e0 1 = -Delta := by
    simpa [K, a, e0, Delta, lambda, eta, omega] using
      vsemirnovSchurLScalar_one_eq_neg_delta_of_resolventScalar_zero
        (p := p) omega Delta hp4 (by rfl) hSchurSingleZero
  have hSchurLm1Raw : schurInvPowerLScalar K a e0 = -Delta⁻¹ := by
    simpa [K, a, e0, Delta, lambda, eta, omega] using
      vsemirnovSchurInvPowerLScalar_eq_neg_inv_delta_of_resolventScalarInfinity
        (p := p) omega Delta hp4 (by rfl) hSchurSingleInfinity
  have hSchurL1 : schurLScalar K a e0 1 = L1 := by
    have hraw : schurLScalar K a e0 1 = -Delta := by
      simpa [K, a, e0, Delta, lambda, eta, omega] using hSchurL1Raw
    rw [hraw, hL1]
  have hSchurL3 : schurLScalar K a e0 3 = L3 := by
    have hcoeff :
        schurLScalar K a e0 1 - schurLScalar K a e0 3 =
          PowerSeries.coeff 2 LSeries := by
      have hseries :
          PowerSeries.coeff 2
              (schurResolventScalarSeries K a (Pi.single e0 (1 : Complex))) =
            PowerSeries.coeff 2 LSeries := by
        simpa [K, a, e0, LSeries, E0Series, lambda, eta, omega, hCprod] using
          hSchurL3CoeffRaw
      exact
        schurLScalar_one_sub_three_eq_of_resolventScalarSeries_coeff_two
          K a e0 LSeries hseries
    exact
      schurLScalar_three_eq_of_second_coeff K a e0 L1 L3
        (PowerSeries.coeff 2 LSeries) hSchurL1 (by rfl) hcoeff
  have hSchurLm1 : schurInvPowerLScalar K a e0 = Lm1 := by
    have hraw : schurInvPowerLScalar K a e0 = -Delta⁻¹ := by
      simpa [K, a, e0, Delta, lambda, eta, omega] using hSchurLm1Raw
    rw [hraw]
    dsimp [Lm1]
    ring_nf
  have hMData :=
    vsemirnov_invLeftScalars_of_one_sub_normalized_product_coefficients
      (p := p) omega hp4 homegaPrim M1 M3 MSeries
      (by
        dsimp [M1]
        ring)
      (by
        dsimp [M3]
        ring)
      (by rfl)
  have hM1 : M1 = delta1 := by
    simpa [delta1] using hMData.1
  have hM3 : M3 = delta1 + rho3 := by
    simpa [rho3, delta1, delta2, delta3] using hMData.2
  have hInvM1Raw :
      schurInvLeftPowerScalar K a 1 = -(PowerSeries.coeff 0 MSeries) := by
    have hseries :
        PowerSeries.coeff 0 (schurInvLeftResolventScalarSeries K a) =
          PowerSeries.coeff 0 MSeries := by
      simpa [K, a, MSeries, InvLeftSeries, lambda, eta, omega] using
        hInvM1ResolventRaw
    exact
      schurInvLeftPowerScalar_one_eq_neg_coeff_of_series_coeff_zero
        K a MSeries hseries
  have hInvM1 : schurInvLeftPowerScalar K a 1 = M1 := by
    have hraw :
        schurInvLeftPowerScalar K a 1 = -(PowerSeries.coeff 0 MSeries) := by
      simpa [K, a, MSeries, lambda, eta, omega] using hInvM1Raw
    rw [hraw]
  have hInvM3 : schurInvLeftPowerScalar K a 3 = M3 := by
    have hcoeff :
        schurInvLeftPowerScalar K a 1 - schurInvLeftPowerScalar K a 3 =
          PowerSeries.coeff 2 MSeries := by
      have hseries :
          PowerSeries.coeff 2 (schurInvLeftResolventScalarSeries K a) =
            PowerSeries.coeff 2 MSeries := by
        simpa [K, a, MSeries, InvLeftSeries, lambda, eta, omega] using hInvM3CoeffRaw
      exact schurInvLeftPowerScalar_one_sub_three_eq_of_series_coeff_two
        K a MSeries hseries
    exact
      schurInvLeftPowerScalar_three_eq_of_second_coeff K a M1 M3
        (PowerSeries.coeff 2 MSeries) hInvM1 (by rfl) hcoeff
  have hrho1 : rho1 = tau := by
    simpa [rho1] using hdelta1
  have hrho2 : rho2 = (tau ^ 2 + delta2) / 2 := by
    dsimp [rho2]
    rw [hdelta1]
  have hrho3 : rho3 = (tau ^ 3 + 3 * tau * delta2 + 2 * delta3) / 6 := by
    dsimp [rho3]
    rw [hdelta1]
  have hLm1 : Lm1 = -1 / Delta := by
    rfl
  have homega2 : omega ^ 2 ≠ 1 :=
    homegaPrim.pow_ne_one_of_pos_of_lt (by norm_num : (2 : Nat) ≠ 0)
      (by omega : 2 < p)
  have homega_ne : omega ≠ 0 := by
    intro homegaZero
    have hp0 : p ≠ 0 := by omega
    rw [homegaZero, zero_pow hp0] at homegaPow
    norm_num at homegaPow
  have hz : z ≠ 0 := by
    dsimp [z]
    exact pow_ne_zero (p / 2) homega_ne
  have homegaDen : 1 + omega ≠ 0 := by
    intro homegaZero
    have homega : omega = -1 := by linear_combination homegaZero
    exact homega2 (by rw [homega]; norm_num)
  have homegaPowHalf : omega ^ (2 * (p / 2) + 1) = 1 := by
    rwa [← eq_two_mul_half_add_one_of_mod_four_eq_three hp4]
  have hDeltaAProd :
      Delta ^ 2 =
        (∏ i ∈ Finset.range (p / 2 + 1), vsemirnovA p omega i ^ 2) := by
    dsimp [Delta]
    rw [Finset.prod_pow]
  have hDeltaProd :
      Delta ^ 2 = (∏ i ∈ Finset.range (p / 2 + 1), omega ^ (2 * i)) := by
    rw [hDeltaAProd]
    exact prod_vsemirnovA_sq_range_eq_prod_even_powers omega
      (eq_two_mul_half_add_one_of_mod_four_eq_three hp4)
  have hDeltaSq : Delta ^ 2 = omega ^ ((p / 2) * (p / 2 + 1)) := by
    rw [hDeltaProd]
    exact prod_even_powers_range_eq_half_mul_succ (p / 2) omega
  have hh : h * h = -((p : Complex)) * Delta ^ 2 := by
    have hhRaw :=
      hProduct_sq_eq_neg_natCast_mul_prod_even_powers
        (p := p) (n := p / 2) omega
        (eq_two_mul_half_add_one_of_mod_four_eq_three hp4)
        (odd_index_of_eq_two_mul_add_one_mod_four_eq_three
          (eq_two_mul_half_add_one_of_mod_four_eq_three hp4) hp4)
        homegaPrim
    dsimp [h] at hhRaw
    rw [← vsemirnovGPoly_derivative_eval_one_eq_hProduct (p / 2) omega] at hhRaw
    rw [← hDeltaProd] at hhRaw
    exact hhRaw
  have hDelta : Delta ^ 4 = z := by
    rw [show Delta ^ 4 = (Delta ^ 2) ^ 2 by ring]
    dsimp [z]
    rw [hDeltaSq]
    exact half_mul_succ_power_sq_eq_half_power (p / 2) omega homegaPowHalf
  have htau_ne : tau ≠ 0 := by
    intro hzero
    rw [hzero, zero_mul] at htau
    exact hpC (neg_eq_zero.mp htau.symm)
  have hDelta_ne : Delta ≠ 0 := by
    intro hzero
    rw [hzero, zero_pow (by norm_num : (4 : Nat) ≠ 0)] at hDelta
    exact hz hDelta.symm
  have hlambda_ne : lambda ≠ 0 := by
    intro hzero
    have hprodZero : -((p : Complex)) * z = 0 := by
      simpa [hzero] using hlambda.symm
    exact (mul_ne_zero (neg_ne_zero.mpr hpC) hz) hprodZero
  have hInvM1Tau : schurInvLeftPowerScalar K a 1 = tau := by
    rw [hInvM1, hM1, hdelta1]
  have hInvM1ne : schurInvLeftPowerScalar K a 1 ≠ 0 := by
    rw [hInvM1Tau]
    exact htau_ne
  have hhalfOdd : Odd (p / 2) :=
    odd_index_of_eq_two_mul_add_one_mod_four_eq_three
      (eq_two_mul_half_add_one_of_mod_four_eq_three hp4) hp4
  have hReductionEntry :
      (reductionFullBlock p (p / 2) (by omega : 1 <= p / 2))⁻¹.toBlocks₂₂ 0 1 =
        (reductionFullBlock p (p / 2) (by omega : 1 <= p / 2))⁻¹.toBlocks₁₂
          (⟨0, by omega⟩ : Fin (p / 2 - 1)) 1 := by
    exact
      reductionFullBlock_entry_eq_of_chapmanBlock_entry_eq
        (p := p) (n := p / 2)
        (by omega : 1 <= p / 2) (by omega : 2 <= p / 2)
        (by simpa [lambda, eta, omega] using hReductionEntryRaw)
  have hTranslatedEntry :
      dotProduct (schurPowerVector a 3)
          (K⁻¹.mulVec (schurPowerVector a 1)) =
        -(Delta ^ 2) * schurInvLeftPowerScalar K a 1 := by
    simpa [K, a, Delta, lambda, eta, omega] using
      vsemirnov_translated_entry_of_reductionFullBlock_entry
        (p := p) (n := p / 2) omega lambda Delta
        (by omega : 1 <= p / 2) (by omega : 2 <= p / 2)
        (eq_two_mul_half_add_one_of_mod_four_eq_three hp4) homegaPrim
        hlambda_ne hhalfOdd (by rfl) hVsemirnovFactorization hReductionEntry
  have hVentries := reductionFullBlock_vsemirnov_factorized_entries
    (p := p) (n := p / 2) omega lambda Delta
    (by omega : 1 <= p / 2) (by omega : 2 <= p / 2)
    (eq_two_mul_half_add_one_of_mod_four_eq_three hp4) homegaPrim
    hlambda_ne hhalfOdd (by rfl) hVsemirnovFactorization
  have hGammaEntries := reductionFullBlock_vsemirnov_gamma_entries
    (p := p) (n := p / 2) omega lambda Delta
    (by omega : 1 <= p / 2) (by omega : 2 <= p / 2)
    (eq_two_mul_half_add_one_of_mod_four_eq_three hp4) homegaPrim
    hlambda_ne hhalfOdd (by rfl) hVsemirnovFactorization
  have hgammaFormula :
      (A⁻¹.mulVec (fun _ => (1 : Complex))) (Sum.inr 1) = h / lambda * L1 := by
    have hgammaSchur :
        (A⁻¹.mulVec (fun _ => (1 : Complex))) (Sum.inr 1) =
          h / lambda * schurLScalar K a e0 1 := by
      simpa [A, K, a, e0, h, lambda, eta, omega] using hGammaEntries.1
    rw [hgammaSchur, hSchurL1]
  have hgammaLastFormula :
      (A⁻¹.mulVec (fun _ => (1 : Complex))) (Sum.inr 0) =
        h / lambda * (L3 - S * L1) := by
    have hgammaLastSchur :
        (A⁻¹.mulVec (fun _ => (1 : Complex))) (Sum.inr 0) =
          h / lambda * (schurLScalar K a e0 3 - S * schurLScalar K a e0 1) := by
      simpa [A, K, a, e0, S, h, lambda, eta, omega] using hGammaEntries.2.1
    rw [hgammaLastSchur, hSchurL1, hSchurL3]
  have hgamma0Formula :
      (A⁻¹.mulVec (fun _ => (1 : Complex))) (Sum.inl i0) =
        -((h * Delta ^ 2) / lambda) * Lm1 := by
    have hgamma0Schur :
        (A⁻¹.mulVec (fun _ => (1 : Complex))) (Sum.inl i0) =
          -((h * Delta ^ 2) / lambda) * schurInvPowerLScalar K a e0 := by
      simpa [A, i0, K, a, e0, Delta, h, lambda, eta, omega] using hGammaEntries.2.2
    rw [hgamma0Schur, hSchurLm1]
  have hBottomFactor :
      A⁻¹.toBlocks₂₂ 0 1 =
        lambda⁻¹ *
          dotProduct (schurPowerVector a 3 - S • schurPowerVector a 1)
            (K⁻¹.mulVec (schurPowerVector a 1)) := by
    simpa [A, K, a, S, lambda, eta, omega] using
      reductionFullBlock_vsemirnov_bottom_entry
        (p := p) (n := p / 2) omega lambda
        (by omega : 1 <= p / 2)
        (eq_two_mul_half_add_one_of_mod_four_eq_three hp4) homegaPrim
        hlambda_ne (by omega : 0 < p / 2) hVsemirnovFactorization
  have hdFactor :
      d =
        lambda⁻¹ *
          dotProduct ((-(Delta ^ 2)) • schurInvPowerVector a)
            (K⁻¹.mulVec (schurPowerVector a 1)) := by
    simpa [A, i0, d, K, a, Delta, lambda, eta, omega] using hVentries.1
  have hDEntry : A⁻¹.toBlocks₂₂ 0 1 = d := by
    rw [hBottomFactor, hdFactor]
    have hKinvSkew : K⁻¹.transpose = -K⁻¹ := by
      simpa [K] using vsemirnovSchurMatrix_inv_transpose p (p / 2) omega
    have hdropS :
        dotProduct (schurPowerVector a 3 - S • schurPowerVector a 1)
            (K⁻¹.mulVec (schurPowerVector a 1)) =
          dotProduct (schurPowerVector a 3)
            (K⁻¹.mulVec (schurPowerVector a 1)) :=
      dotProduct_sub_smul_self_inv_mulVec_eq_of_inv_skew K
        (schurPowerVector a 1) (schurPowerVector a 3) S hKinvSkew
    rw [hdropS]
    rw [schurFactorizedDEntry_eq_invLeftScalar K a Delta]
    have htranslated :
        dotProduct (schurPowerVector a 3)
            (K⁻¹.mulVec (schurPowerVector a 1)) =
          -(Delta ^ 2) * schurInvLeftPowerScalar K a 1 := by
      exact hTranslatedEntry
    rw [htranslated]
  have hrFactor :
      r =
        lambda⁻¹ *
          dotProduct ((-(Delta ^ 2)) • schurInvPowerVector a)
            (K⁻¹.mulVec (schurPowerVector a 3 - S • schurPowerVector a 1)) := by
    simpa [A, i0, r, K, a, S, Delta, lambda, eta, omega] using hVentries.2
  have hdformula : d = -(Delta ^ 2 * tau) / lambda :=
    d_formula_of_factorized_invLeftScalar K a Delta lambda tau d hdFactor hInvM1Tau
  have hrdiv' : r / d = 1 - S + rho3 / rho1 := by
    have hrawInv :
        r / d =
          1 - S +
            (schurInvLeftPowerScalar K a 3 - schurInvLeftPowerScalar K a 1) /
              schurInvLeftPowerScalar K a 1 :=
      r_over_d_formula_of_factorized_invLeftScalars K a Delta lambda S d r
        hlambda_ne hDelta_ne hInvM1ne hdFactor hrFactor
    have hraw : r / d = 1 - S + (M3 - M1) / M1 := by
      simpa [hInvM1, hInvM3] using hrawInv
    have hdelta : r / d = 1 - S + rho3 / delta1 :=
      r_over_d_resolvent_formula_of_invLeft_scalar_values
        (r / d) S delta1 rho3 M1 M3 hraw hM1 hM3
    simpa [rho1] using hdelta
  have hSFormula : S = 1 / (1 + omega) := by
    dsimp [S]
    exact half_geometric_sum_forward (p / 2) omega homegaPowHalf homega2
  have hInvSum :
      (∑ i ∈ Finset.range (p / 2 + 1), omega⁻¹ ^ (2 * i)) =
        omega / (1 + omega) :=
    half_geometric_sum_inverse (p / 2) omega homegaPowHalf homega2
  have hdelta2Sum :
      delta2 = S - (∑ i ∈ Finset.range (p / 2 + 1), omega⁻¹ ^ (2 * i)) := by
    dsimp [S]
    exact sum_vsemirnovA_sq_sub_inv_sq_range_eq_even_power_difference omega
      (eq_two_mul_half_add_one_of_mod_four_eq_three hp4)
  have hdelta2Formula : delta2 = (1 - omega) / (1 + omega) := by
    rw [hdelta2Sum, hSFormula, hInvSum]
    field_simp [homegaDen]
  have hS : 1 - S + delta2 / 2 = 1 / 2 :=
    S_delta2_half_of_geometric_values omega S delta2 homegaDen hSFormula hdelta2Formula
  have hd : d * d = 1 :=
    d_square_of_vsemirnov_scalar_data Delta tau lambda z (p : Complex) d
      hpC hz hDelta htau hlambda hdformula
  have hgammaLData := gamma_formula_data_of_L_scalars
    Delta h lambda z (p : Complex) S rho2
    (((A⁻¹.mulVec (fun _ => (1 : Complex))) (Sum.inl i0)))
    (((A⁻¹.mulVec (fun _ => (1 : Complex))) (Sum.inr 0)))
    (((A⁻¹.mulVec (fun _ => (1 : Complex))) (Sum.inr 1)))
    Lm1 L1 L3 hpC hz hDelta hh hlambda
    (by simpa [A] using hgammaFormula)
    (by simpa [A, S] using hgammaLastFormula)
    (by simpa [A, i0] using hgamma0Formula)
    hL1 hL3 hLm1
  have hgammaSq :
      (A⁻¹.mulVec (fun _ => (1 : Complex))) (Sum.inr 1) *
        (A⁻¹.mulVec (fun _ => (1 : Complex))) (Sum.inr 1) = 1 :=
    gamma_square_of_vsemirnov_scalar_data Delta h lambda z (p : Complex)
      ((A⁻¹.mulVec (fun _ => (1 : Complex))) (Sum.inr 1))
      hpC hz hDelta hh hlambda hgammaLData.1
  have hgamma0 :
      (A⁻¹.mulVec (fun _ => (1 : Complex))) (Sum.inl i0) =
        -((A⁻¹.mulVec (fun _ => (1 : Complex))) (Sum.inr 1)) := by
    rw [hgammaLData.2.1, hgammaLData.1]
    ring
  have hgamma0ratio :
      (A⁻¹.mulVec (fun _ => (1 : Complex))) (Sum.inl i0) /
        (A⁻¹.mulVec (fun _ => (1 : Complex))) (Sum.inr 1) = -1 := by
    have hgne :
        (A⁻¹.mulVec (fun _ => (1 : Complex))) (Sum.inr 1) ≠ 0 := by
      intro hzero
      rw [hzero, zero_mul] at hgammaSq
      norm_num at hgammaSq
    rw [hgamma0]
    field_simp [hgne]
  have hpCeq : (p : Complex) = 2 * (((p / 2 : Nat) : Complex)) + 1 := by
    exact_mod_cast (eq_two_mul_half_add_one_of_mod_four_eq_three hp4)
  have hgammaLastratio :
      (A⁻¹.mulVec (fun _ => (1 : Complex))) (Sum.inr 0) /
        (A⁻¹.mulVec (fun _ => (1 : Complex))) (Sum.inr 1) =
          -(((p / 2 : Nat) : Complex)) :=
    gamma_last_ratio_of_resolvent_scalars (p / 2) (p : Complex)
      (((A⁻¹.mulVec (fun _ => (1 : Complex))) (Sum.inr 0)) /
        ((A⁻¹.mulVec (fun _ => (1 : Complex))) (Sum.inr 1)))
      S rho2 delta2 tau hpCeq hgammaLData.2.2 hrho2 htau hS
  have hgammaValues := gamma_values_of_ratio_data (p / 2)
    (((A⁻¹.mulVec (fun _ => (1 : Complex))) (Sum.inl i0)))
    (((A⁻¹.mulVec (fun _ => (1 : Complex))) (Sum.inr 0)))
    (((A⁻¹.mulVec (fun _ => (1 : Complex))) (Sum.inr 1)))
    hgammaSq
    hgamma0ratio
    (by simpa [A] using hgammaLastratio)
  have hrpre :
      r / d = (1 / 2 : Complex) - (p : Complex) / 6 + legendreComplex p 3 / 3 :=
    r_over_d_pre_reciprocity_of_resolvent_scalars (p : Complex)
      (r / d) S rho1 rho3 delta2 delta3 tau (legendreComplex p 3)
      hpC hrdiv' hrho1 hrho3 hdelta3 htau hS
  have hrdivFloor : r / d = -(((((p / 2) / 3 : Nat)) : Complex)) := by
    rw [hrpre]
    exact rOverD_pre_reciprocity_eq_neg_floor
      (p := p) (n := p / 2)
      (eq_two_mul_half_add_one_of_mod_four_eq_three hp4) hp7 hp4
  have hr : r * d = -(((((p / 2) / 3 : Nat)) : Complex)) :=
    mul_eq_of_div_eq_of_mul_self_eq_one_complex d r
      (-(((((p / 2) / 3 : Nat)) : Complex))) hd hrdivFloor
  exact statement_of_inverse_entry_data p hp7 hp4 d r hdetC
    (by simpa [A, i0, d] using hDEntry) hd
    (by simp [A, i0, r])
    (by simp [A, i0, d])
    (by simpa [A, i0] using hgammaValues.1)
    (by simpa [A] using hgammaValues.2)
    hr hgammaSq

end

end SunConjecture34
end SunFormalization
