import Mathlib.Algebra.Field.GeomSum
import Mathlib.FieldTheory.KummerExtension
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Tactic

set_option linter.style.header false

/-!
Elementary finite geometric sums for the cyclotomic scalars appearing in
Vsemirnov's calculation.
-/

namespace SunFormalization
namespace SunConjecture34

noncomputable section

open Finset

lemma half_geometric_sum_forward
    (n : Nat) (zeta : Complex)
    (hzetaPow : zeta ^ (2 * n + 1) = 1)
    (hzeta2 : zeta ^ 2 ≠ 1) :
    (∑ i ∈ range (n + 1), zeta ^ (2 * i)) = 1 / (1 + zeta) := by
  have hpow : (zeta ^ 2) ^ (n + 1) = zeta := by
    rw [← pow_mul]
    have hexp : 2 * (n + 1) = (2 * n + 1) + 1 := by omega
    rw [hexp, pow_succ, hzetaPow, one_mul]
  have hsum :
      (∑ i ∈ range (n + 1), zeta ^ (2 * i)) =
        ∑ i ∈ range (n + 1), (zeta ^ 2) ^ i := by
    refine sum_congr rfl ?_
    intro i hi
    rw [pow_mul]
  have hden : 1 + zeta ≠ 0 := by
    intro h
    have hzeta : zeta = -1 := by linear_combination h
    exact hzeta2 (by rw [hzeta]; norm_num)
  rw [hsum, geom_sum_eq hzeta2 (n + 1), hpow]
  field_simp [hden, sub_ne_zero.mpr hzeta2]
  ring

lemma half_geometric_sum_inverse
    (n : Nat) (zeta : Complex)
    (hzetaPow : zeta ^ (2 * n + 1) = 1)
    (hzeta2 : zeta ^ 2 ≠ 1) :
    (∑ i ∈ range (n + 1), zeta⁻¹ ^ (2 * i)) = zeta / (1 + zeta) := by
  have hzeta_ne : zeta ≠ 0 := by
    intro hzero
    rw [hzero] at hzetaPow
    norm_num at hzetaPow
  have hpow : (zeta⁻¹ ^ 2) ^ (n + 1) = zeta⁻¹ := by
    rw [← pow_mul]
    have hexp : 2 * (n + 1) = (2 * n + 1) + 1 := by omega
    rw [hexp, pow_succ]
    rw [inv_pow, hzetaPow]
    simp
  have hx : zeta⁻¹ ^ 2 ≠ 1 := by
    intro h
    apply hzeta2
    have hmul := congrArg (fun w : Complex => w * zeta ^ 2) h
    field_simp [hzeta_ne] at hmul
    simpa [mul_comm, mul_left_comm, mul_assoc] using hmul.symm
  have hsum :
      (∑ i ∈ range (n + 1), zeta⁻¹ ^ (2 * i)) =
        ∑ i ∈ range (n + 1), (zeta⁻¹ ^ 2) ^ i := by
    refine sum_congr rfl ?_
    intro i hi
    rw [pow_mul]
  have hden : 1 + zeta ≠ 0 := by
    intro h
    have hzeta : zeta = -1 := by linear_combination h
    exact hzeta2 (by rw [hzeta]; norm_num)
  rw [hsum, geom_sum_eq hx (n + 1), hpow]
  have hden2 : 1 - zeta ^ 2 ≠ 0 := sub_ne_zero.mpr (Ne.symm hzeta2)
  field_simp [hzeta_ne, hden, hden2, sub_ne_zero.mpr hx]
  ring

lemma inverse_pow_eq_pow_of_add
    (omega : Complex) {a b p : Nat}
    (hpow : omega ^ p = 1) (hsum : a + b = p) :
    omega⁻¹ ^ a = omega ^ b := by
  rw [inv_pow]
  exact inv_eq_of_mul_eq_one_right (by rw [← pow_add, hsum, hpow])

lemma inverse_quarter_power_sq_eq_half_power
    (p : Nat) (omega : Complex)
    (hp4 : p % 4 = 3) (hpow : omega ^ p = 1) :
    (omega⁻¹ ^ ((p + 1) / 4)) * (omega⁻¹ ^ ((p + 1) / 4)) =
      omega ^ (p / 2) := by
  rw [← pow_add]
  have hsum : (p + 1) / 4 + (p + 1) / 4 = 2 * ((p + 1) / 4) := by omega
  rw [hsum]
  have hsum' : 2 * ((p + 1) / 4) + p / 2 = p := by omega
  exact inverse_pow_eq_pow_of_add omega hpow hsum'

lemma half_mul_succ_power_sq_eq_half_power
    (n : Nat) (omega : Complex)
    (hpow : omega ^ (2 * n + 1) = 1) :
    (omega ^ (n * (n + 1))) ^ 2 = omega ^ n := by
  rw [← pow_mul]
  have hexp : n * (n + 1) * 2 = (2 * n + 1) * n + n := by ring
  rw [hexp, pow_add, pow_mul, hpow, one_pow, one_mul]

lemma prod_even_powers_range_eq_half_mul_succ
    (n : Nat) (omega : Complex) :
    (∏ i ∈ range (n + 1), omega ^ (2 * i)) = omega ^ (n * (n + 1)) := by
  rw [Finset.prod_pow_eq_pow_sum]
  congr 1
  calc
    (∑ i ∈ range (n + 1), 2 * i) = (∑ i ∈ range (n + 1), i) * 2 := by
      rw [Finset.sum_mul]
      refine sum_congr rfl ?_
      intro i hi
      ring
    _ = n * (n + 1) := by
      have h := Finset.sum_range_id_mul_two (n + 1)
      simp only [Nat.add_sub_cancel_right] at h
      rw [h]
      ring

lemma prod_range_two_mul_pair {M : Type*} [CommMonoid M]
    (n : Nat) (f : Nat → M) :
    (∏ i ∈ range (2 * n), f (i + 1)) =
      (∏ i ∈ range n, f (2 * (i + 1))) *
        ∏ i ∈ range n, f (2 * i + 1) := by
  induction n with
  | zero =>
      simp
  | succ n ih =>
      rw [show 2 * (n + 1) = 2 * n + 2 by omega]
      rw [show 2 * n + 2 = (2 * n + 1) + 1 by omega]
      rw [Finset.prod_range_succ]
      rw [show 2 * n + 1 = 2 * n + 1 by rfl]
      rw [Finset.prod_range_succ]
      rw [ih]
      rw [Finset.prod_range_succ (fun i => f (2 * (i + 1))) n]
      rw [Finset.prod_range_succ (fun i => f (2 * i + 1)) n]
      rw [show 2 * (n + 1) = 2 * n + 2 by omega]
      rw [show 2 * n + 1 + 1 = 2 * n + 2 by omega]
      ac_rfl

lemma prod_range_reflect {M : Type*} [CommMonoid M]
    (n : Nat) (f : Nat → M) :
    (∏ i ∈ range n, f (n - 1 - i)) = ∏ i ∈ range n, f i := by
  cases n with
  | zero =>
      simp
  | succ n =>
      have h := prod_Ico_reflect (f := f) (k := 0) (m := n + 1) (n := n) (by omega)
      simpa [prod_Ico_eq_prod_range] using h

lemma prod_one_sub_powers_erase_zero_eq_even_odd
    (n : Nat) (omega : Complex) :
    (∏ i ∈ (range (2 * n + 1)).erase 0, (1 - omega ^ i)) =
      (∏ i ∈ range n, (1 - omega ^ (2 * (i + 1)))) *
        ∏ i ∈ range n, (1 - omega ^ (2 * i + 1)) := by
  rw [← Finset.sdiff_singleton_eq_erase, Finset.range_sdiff_zero]
  rw [Finset.prod_image]
  · exact prod_range_two_mul_pair n (fun i => 1 - omega ^ i)
  · intro a _ b _ h
    exact Nat.succ.inj h

lemma prod_odd_powers_eq_prod_reflected_sub
    (n : Nat) (omega : Complex) :
    (∏ i ∈ range n, (1 - omega ^ (2 * i + 1))) =
      ∏ i ∈ range n, (1 - omega ^ (2 * n + 1 - 2 * (i + 1))) := by
  rw [← prod_range_reflect n (fun i => 1 - omega ^ (2 * i + 1))]
  refine Finset.prod_congr rfl ?_
  intro i hi
  have hi_lt : i < n := mem_range.mp hi
  congr 2
  omega

lemma prod_odd_powers_eq_prod_one_sub_inv_even
    (n : Nat) (omega : Complex)
    (hpow : omega ^ (2 * n + 1) = 1) :
    (∏ i ∈ range n, (1 - omega ^ (2 * i + 1))) =
      ∏ i ∈ range n, (1 - omega⁻¹ ^ (2 * (i + 1))) := by
  rw [prod_odd_powers_eq_prod_reflected_sub n omega]
  refine Finset.prod_congr rfl ?_
  intro i hi
  have hi_lt : i < n := mem_range.mp hi
  have hsum : 2 * (i + 1) + (2 * n + 1 - 2 * (i + 1)) = 2 * n + 1 := by
    omega
  have hinv := inverse_pow_eq_pow_of_add omega hpow hsum
  rw [← hinv]

lemma prod_one_sub_inv_even_eq_neg_inv_prod_mul
    (n : Nat) (omega : Complex) (homega_ne : omega ≠ 0) :
    (∏ i ∈ range n, (1 - omega⁻¹ ^ (2 * (i + 1)))) =
      (-1 : Complex) ^ n *
        (∏ i ∈ range n, omega ^ (2 * (i + 1)))⁻¹ *
          ∏ i ∈ range n, (1 - omega ^ (2 * (i + 1))) := by
  calc
    (∏ i ∈ range n, (1 - omega⁻¹ ^ (2 * (i + 1)))) =
        ∏ i ∈ range n,
          ((-omega⁻¹ ^ (2 * (i + 1))) * (1 - omega ^ (2 * (i + 1)))) := by
      refine Finset.prod_congr rfl ?_
      intro i hi
      have hpow_ne : omega ^ (2 * (i + 1)) ≠ 0 :=
        pow_ne_zero (2 * (i + 1)) homega_ne
      rw [inv_pow]
      field_simp [hpow_ne]
      ring
    _ =
        (∏ i ∈ range n, (-omega⁻¹ ^ (2 * (i + 1)))) *
          ∏ i ∈ range n, (1 - omega ^ (2 * (i + 1))) := by
      rw [Finset.prod_mul_distrib]
    _ =
        ((-1 : Complex) ^ n * ∏ i ∈ range n, omega⁻¹ ^ (2 * (i + 1))) *
          ∏ i ∈ range n, (1 - omega ^ (2 * (i + 1))) := by
      rw [Finset.prod_neg]
      simp [Finset.card_range]
    _ =
        (-1 : Complex) ^ n *
          (∏ i ∈ range n, omega ^ (2 * (i + 1)))⁻¹ *
            ∏ i ∈ range n, (1 - omega ^ (2 * (i + 1))) := by
      have hprodInv :
          (∏ i ∈ range n, omega⁻¹ ^ (2 * (i + 1))) =
            (∏ i ∈ range n, omega ^ (2 * (i + 1)))⁻¹ := by
        rw [← Finset.prod_inv_distrib]
        refine Finset.prod_congr rfl ?_
        intro i hi
        rw [inv_pow]
      rw [hprodInv]

lemma prod_even_powers_shift_range_eq_range_succ
    (n : Nat) (omega : Complex) :
    (∏ i ∈ range n, omega ^ (2 * (i + 1))) =
      ∏ i ∈ range (n + 1), omega ^ (2 * i) := by
  rw [Finset.prod_range_succ' (fun i => omega ^ (2 * i)) n]
  simp

lemma derivative_prod_powers_eval_one
    (p : Nat) (omega : Complex) (hp : 0 < p) :
    ((∏ i ∈ range p, (Polynomial.X - Polynomial.C (omega ^ i))).derivative.eval
      (1 : Complex)) =
      ∏ i ∈ (range p).erase 0, (1 - omega ^ i) := by
  rw [Polynomial.derivative_prod_finset]
  simp only [Polynomial.eval_finsetSum, Polynomial.derivative_sub,
    Polynomial.derivative_X, Polynomial.derivative_C, sub_zero, mul_one,
    Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
  refine Finset.sum_eq_single 0 ?_ ?_
  · intro j hj hj0
    rw [Finset.prod_eq_zero_iff]
    refine ⟨0, mem_erase.mpr ⟨Ne.symm hj0, mem_range.mpr hp⟩, by simp⟩
  · intro hnot
    exact False.elim (hnot (mem_range.mpr hp))

lemma prod_one_sub_powers_erase_zero_eq_natCast
    {p : Nat} (omega : Complex) (hp : 0 < p) (homega : IsPrimitiveRoot omega p) :
    (∏ i ∈ (range p).erase 0, (1 - omega ^ i)) = (p : Complex) := by
  have hpoly :
      (Polynomial.X ^ p - Polynomial.C (1 : Complex)) =
        ∏ i ∈ range p, (Polynomial.X - Polynomial.C (omega ^ i)) := by
    simpa using
      (X_pow_sub_C_eq_prod (R := Complex) (ζ := omega) (n := p)
        homega hp (show (1 : Complex) ^ p = (1 : Complex) by simp))
  have hder := congrArg
    (fun P : Polynomial Complex => P.derivative.eval (1 : Complex)) hpoly
  have hder' :
      Polynomial.eval (1 : Complex)
          (Polynomial.derivative (∏ i ∈ range p, (Polynomial.X - Polynomial.C (omega ^ i)))) =
        Polynomial.eval (1 : Complex)
          (Polynomial.derivative (Polynomial.X ^ p - Polynomial.C (1 : Complex))) := by
    exact hder.symm
  rw [← derivative_prod_powers_eval_one p omega hp]
  rw [hder']
  simp [Polynomial.derivative_pow]

lemma hProduct_sq_eq_neg_natCast_mul_prod_even_powers
    {p n : Nat} (omega : Complex)
    (hp : p = 2 * n + 1) (hnodd : Odd n) (homega : IsPrimitiveRoot omega p) :
    let h : Complex := ∏ i ∈ range n, (1 - omega ^ (2 * (i + 1)))
    h * h = -((p : Complex)) * (∏ i ∈ range (n + 1), omega ^ (2 * i)) := by
  dsimp
  let H : Complex := ∏ i ∈ range n, (1 - omega ^ (2 * (i + 1)))
  let E : Complex := ∏ i ∈ range n, omega ^ (2 * (i + 1))
  have hp_pos : 0 < p := by omega
  have hp0 : p ≠ 0 := by omega
  have hpow : omega ^ (2 * n + 1) = 1 := by
    rw [← hp]
    exact homega.pow_eq_one
  have homega_ne : omega ≠ 0 := IsPrimitiveRoot.ne_zero homega hp0
  have hAll :
      (∏ i ∈ (range (2 * n + 1)).erase 0, (1 - omega ^ i)) = (p : Complex) := by
    simpa [hp] using
      prod_one_sub_powers_erase_zero_eq_natCast omega hp_pos homega
  have hsplit := prod_one_sub_powers_erase_zero_eq_even_odd n omega
  have hodd := prod_odd_powers_eq_prod_one_sub_inv_even n omega hpow
  have hinv := prod_one_sub_inv_even_eq_neg_inv_prod_mul n omega homega_ne
  have hcalc :
      (∏ i ∈ (range (2 * n + 1)).erase 0, (1 - omega ^ i)) =
        H * (((-1 : Complex) ^ n * E⁻¹) * H) := by
    dsimp [H, E]
    rw [hsplit, hodd, hinv]
  have hmain : H * (((-1 : Complex) ^ n * E⁻¹) * H) = (p : Complex) := by
    rw [← hcalc]
    exact hAll
  have hE_ne : E ≠ 0 := by
    dsimp [E]
    exact Finset.prod_ne_zero_iff.mpr fun i hi =>
      pow_ne_zero (2 * (i + 1)) homega_ne
  have hsign : (-1 : Complex) ^ n = -1 := Odd.neg_one_pow hnodd
  have hmulE := congrArg (fun x : Complex => x * E) hmain
  rw [hsign] at hmulE
  field_simp [hE_ne] at hmulE
  have hHsq : H * H = -((p : Complex)) * E := by
    linear_combination -hmulE
  have hEfull : E = ∏ i ∈ range (n + 1), omega ^ (2 * i) := by
    dsimp [E]
    exact prod_even_powers_shift_range_eq_range_succ n omega
  simpa [H, hEfull] using hHsq

end

end SunConjecture34
end SunFormalization
