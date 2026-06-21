import SunFormalization.SunConjecture34.GaussSums
import SunFormalization.SunConjecture34.Legendre
import SunFormalization.SunConjecture34.RootSums

set_option linter.style.header false

/-!
Elementary products around the `a_i` scalars in Vsemirnov's factorization.
-/

namespace SunFormalization
namespace SunConjecture34

noncomputable section

open Finset

def vsemirnovA (p : Nat) [Fact p.Prime] (omega : Complex) (i : Nat) : Complex :=
  if i = 0 then 1 else legendreComplex p i * omega ^ i

lemma prime_coprime_two_of_eq_two_mul_add_one
    {p n : Nat} [Fact p.Prime] (hp : p = 2 * n + 1) :
    p.Coprime 2 := by
  have hpprime : p.Prime := Fact.out
  refine hpprime.coprime_iff_not_dvd.mpr ?_
  intro hpdvd
  have hp_le_two : p ≤ 2 := Nat.le_of_dvd (by norm_num) hpdvd
  have hp_gt_one : 1 < p := hpprime.one_lt
  omega

lemma vsemirnovA_sq_eq_even_power
    {p n i : Nat} [Fact p.Prime] (omega : Complex)
    (hp : p = 2 * n + 1) (hi : i ∈ range (n + 1)) :
    vsemirnovA p omega i ^ 2 = omega ^ (2 * i) := by
  by_cases hi0 : i = 0
  · simp [vsemirnovA, hi0]
  have hi_lt : i < n + 1 := mem_range.mp hi
  have hi_pos : 0 < i := Nat.pos_of_ne_zero hi0
  have hi_lt_p : i < p := by omega
  have hnotdvd : ¬p ∣ i := by
    intro hdiv
    have hle : p ≤ i := Nat.le_of_dvd hi_pos hdiv
    omega
  have hzi : (i : ZMod p) ≠ 0 := by
    simpa [ZMod.natCast_eq_zero_iff] using hnotdvd
  have hleg : legendreComplex p i * legendreComplex p i = 1 :=
    legendreComplex_mul_self_eq_one_of_zmod_ne_zero p i hzi
  rw [vsemirnovA, if_neg hi0, pow_two]
  calc
    (legendreComplex p i * omega ^ i) * (legendreComplex p i * omega ^ i) =
        (legendreComplex p i * legendreComplex p i) * (omega ^ i * omega ^ i) := by
      ring
    _ = omega ^ i * omega ^ i := by rw [hleg]; ring
    _ = omega ^ (2 * i) := by
      rw [← pow_two, ← pow_mul]
      congr 1
      omega

lemma legendreComplex_mul_self_eq_one_of_mem_range_pos
    {p n i : Nat} [Fact p.Prime]
    (hp : p = 2 * n + 1) (hi : i ∈ range (n + 1)) (hi_pos : 0 < i) :
    legendreComplex p i * legendreComplex p i = 1 := by
  have hi_lt : i < n + 1 := mem_range.mp hi
  have hi_lt_p : i < p := by omega
  have hnotdvd : ¬p ∣ i := by
    intro hdiv
    have hle : p ≤ i := Nat.le_of_dvd hi_pos hdiv
    omega
  have hzi : (i : ZMod p) ≠ 0 := by
    simpa [ZMod.natCast_eq_zero_iff] using hnotdvd
  exact legendreComplex_mul_self_eq_one_of_zmod_ne_zero p i hzi

lemma prod_vsemirnovA_sq_range_eq_prod_even_powers
    {p n : Nat} [Fact p.Prime] (omega : Complex)
    (hp : p = 2 * n + 1) :
    (∏ i ∈ range (n + 1), vsemirnovA p omega i ^ 2) =
      ∏ i ∈ range (n + 1), omega ^ (2 * i) := by
  refine prod_congr rfl ?_
  intro i hi
  exact vsemirnovA_sq_eq_even_power omega hp hi

lemma sum_vsemirnovA_sq_range_eq_sum_even_powers
    {p n : Nat} [Fact p.Prime] (omega : Complex)
    (hp : p = 2 * n + 1) :
    (∑ i ∈ range (n + 1), vsemirnovA p omega i ^ 2) =
      ∑ i ∈ range (n + 1), omega ^ (2 * i) := by
  refine sum_congr rfl ?_
  intro i hi
  exact vsemirnovA_sq_eq_even_power omega hp hi

lemma vsemirnovA_inj_on_range
    {p n : Nat} [Fact p.Prime] (omega : Complex)
    (hp : p = 2 * n + 1) (homega : IsPrimitiveRoot omega p)
    {i j : Nat} (hi : i ∈ range (n + 1)) (hj : j ∈ range (n + 1))
    (hij : vsemirnovA p omega i = vsemirnovA p omega j) :
    i = j := by
  have hsq :
      vsemirnovA p omega i ^ 2 = vsemirnovA p omega j ^ 2 := by
    rw [hij]
  rw [vsemirnovA_sq_eq_even_power omega hp hi,
    vsemirnovA_sq_eq_even_power omega hp hj] at hsq
  have hi_lt : 2 * i < p := by
    have hi' : i < n + 1 := mem_range.mp hi
    omega
  have hj_lt : 2 * j < p := by
    have hj' : j < n + 1 := mem_range.mp hj
    omega
  have htwo : 2 * i = 2 * j := homega.pow_inj hi_lt hj_lt hsq
  omega

lemma vsemirnovA_mul_ne_one_of_ne
    {p n : Nat} [Fact p.Prime] (omega : Complex)
    (hp : p = 2 * n + 1) (homega : IsPrimitiveRoot omega p)
    {i j : Nat} (hi : i ∈ range (n + 1)) (hj : j ∈ range (n + 1))
    (hij : i ≠ j) :
    vsemirnovA p omega i * vsemirnovA p omega j ≠ 1 := by
  intro hprod
  have hpow' :
      (vsemirnovA p omega i * vsemirnovA p omega j) ^ 2 =
        omega ^ (2 * (i + j)) := by
    calc
      (vsemirnovA p omega i * vsemirnovA p omega j) ^ 2 =
          vsemirnovA p omega i ^ 2 * vsemirnovA p omega j ^ 2 := by
        ring
      _ = omega ^ (2 * i) * omega ^ (2 * j) := by
        rw [vsemirnovA_sq_eq_even_power omega hp hi,
          vsemirnovA_sq_eq_even_power omega hp hj]
      _ = omega ^ (2 * (i + j)) := by
        rw [← pow_add]
        congr 1
        omega
  have hpow : omega ^ (2 * (i + j)) = 1 := by
    rw [← hpow']
    rw [hprod]
    norm_num
  have hdiv : p ∣ 2 * (i + j) := (homega.pow_eq_one_iff_dvd _).mp hpow
  have hpcoprime : p.Coprime 2 := prime_coprime_two_of_eq_two_mul_add_one hp
  have hp_dvd_sum : p ∣ i + j := by
    apply hpcoprime.dvd_of_dvd_mul_right
    simpa [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using hdiv
  have hsum_lt : i + j < p := by
    have hi' : i < n + 1 := mem_range.mp hi
    have hj' : j < n + 1 := mem_range.mp hj
    omega
  have hsum_zero : i + j = 0 := Nat.eq_zero_of_dvd_of_lt hp_dvd_sum hsum_lt
  have hi_zero : i = 0 := by omega
  have hj_zero : j = 0 := by omega
  exact hij (by rw [hi_zero, hj_zero])

lemma vsemirnovA_mul_ne_one_of_pos
    {p n : Nat} [Fact p.Prime] (omega : Complex)
    (hp : p = 2 * n + 1) (homega : IsPrimitiveRoot omega p)
    {i j : Nat} (hi : i ∈ range (n + 1)) (hj : j ∈ range (n + 1))
    (hi_pos : 0 < i) (hj_pos : 0 < j) :
    vsemirnovA p omega i * vsemirnovA p omega j ≠ 1 := by
  intro hprod
  have hpow' :
      (vsemirnovA p omega i * vsemirnovA p omega j) ^ 2 =
        omega ^ (2 * (i + j)) := by
    calc
      (vsemirnovA p omega i * vsemirnovA p omega j) ^ 2 =
          vsemirnovA p omega i ^ 2 * vsemirnovA p omega j ^ 2 := by
        ring
      _ = omega ^ (2 * i) * omega ^ (2 * j) := by
        rw [vsemirnovA_sq_eq_even_power omega hp hi,
          vsemirnovA_sq_eq_even_power omega hp hj]
      _ = omega ^ (2 * (i + j)) := by
        rw [← pow_add]
        congr 1
        omega
  have hpow : omega ^ (2 * (i + j)) = 1 := by
    rw [← hpow']
    rw [hprod]
    norm_num
  have hdiv : p ∣ 2 * (i + j) := (homega.pow_eq_one_iff_dvd _).mp hpow
  have hpcoprime : p.Coprime 2 := prime_coprime_two_of_eq_two_mul_add_one hp
  have hp_dvd_sum : p ∣ i + j := by
    apply hpcoprime.dvd_of_dvd_mul_right
    simpa [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using hdiv
  have hsum_pos : 0 < i + j := by omega
  have hsum_lt : i + j < p := by
    have hi' : i < n + 1 := mem_range.mp hi
    have hj' : j < n + 1 := mem_range.mp hj
    omega
  exact (Nat.not_dvd_of_pos_of_lt hsum_pos hsum_lt) hp_dvd_sum

lemma vsemirnovA_ne_zero_of_mem_range
    {p n : Nat} [Fact p.Prime] (omega : Complex)
    (hp : p = 2 * n + 1) (homega : IsPrimitiveRoot omega p)
    {i : Nat} (hi : i ∈ range (n + 1)) :
    vsemirnovA p omega i ≠ 0 := by
  intro hzero
  have hsq := vsemirnovA_sq_eq_even_power omega hp hi
  rw [hzero, zero_pow (by norm_num : (2 : Nat) ≠ 0)] at hsq
  have hpprime : p.Prime := Fact.out
  have homega_ne : omega ≠ 0 := homega.ne_zero hpprime.ne_zero
  exact pow_ne_zero (2 * i) homega_ne hsq.symm

lemma vsemirnovA_eq_one_iff_of_mem_range
    {p n : Nat} [Fact p.Prime] (omega : Complex)
    (hp : p = 2 * n + 1) (homega : IsPrimitiveRoot omega p)
    {i : Nat} (hi : i ∈ range (n + 1)) :
    vsemirnovA p omega i = 1 ↔ i = 0 := by
  constructor
  · intro hone
    have hzero_mem : 0 ∈ range (n + 1) := by simp
    have hA0 : vsemirnovA p omega 0 = 1 := by simp [vsemirnovA]
    exact vsemirnovA_inj_on_range omega hp homega hi hzero_mem (by rw [hone, hA0])
  · intro hi0
    rw [hi0]
    simp [vsemirnovA]

lemma one_sub_vsemirnovA_ne_zero_of_ne_zero
    {p n : Nat} [Fact p.Prime] (omega : Complex)
    (hp : p = 2 * n + 1) (homega : IsPrimitiveRoot omega p)
    {i : Nat} (hi : i ∈ range (n + 1)) (hi0 : i ≠ 0) :
    1 - vsemirnovA p omega i ≠ 0 := by
  intro hzero
  have hone : vsemirnovA p omega i = 1 := by
    exact (sub_eq_zero.mp hzero).symm
  exact hi0 ((vsemirnovA_eq_one_iff_of_mem_range omega hp homega hi).mp hone)

lemma one_sub_vsemirnovA_mul_ne_zero_of_ne
    {p n : Nat} [Fact p.Prime] (omega : Complex)
    (hp : p = 2 * n + 1) (homega : IsPrimitiveRoot omega p)
    {i j : Nat} (hi : i ∈ range (n + 1)) (hj : j ∈ range (n + 1))
    (hij : i ≠ j) :
    1 - vsemirnovA p omega i * vsemirnovA p omega j ≠ 0 := by
  intro hzero
  have hprod : vsemirnovA p omega i * vsemirnovA p omega j = 1 := by
    exact (sub_eq_zero.mp hzero).symm
  exact vsemirnovA_mul_ne_one_of_ne omega hp homega hi hj hij hprod

lemma vsemirnovA_ne_neg_one_of_mem_range
    {p n : Nat} [Fact p.Prime] (omega : Complex)
    (hp : p = 2 * n + 1) (homega : IsPrimitiveRoot omega p)
    {i : Nat} (hi : i ∈ range (n + 1)) :
    vsemirnovA p omega i ≠ -1 := by
  intro hneg
  have hpow : omega ^ (2 * i) = 1 := by
    rw [← vsemirnovA_sq_eq_even_power omega hp hi]
    rw [hneg]
    norm_num
  have hdiv : p ∣ 2 * i := (homega.pow_eq_one_iff_dvd _).mp hpow
  have hpcoprime : p.Coprime 2 := prime_coprime_two_of_eq_two_mul_add_one hp
  have hp_dvd_i : p ∣ i := by
    apply hpcoprime.dvd_of_dvd_mul_right
    simpa [Nat.mul_comm] using hdiv
  have hi_lt_p : i < p := by
    have hi' : i < n + 1 := mem_range.mp hi
    omega
  have hi_zero : i = 0 := Nat.eq_zero_of_dvd_of_lt hp_dvd_i hi_lt_p
  have hA_zero : vsemirnovA p omega i = 1 := by
    rw [hi_zero]
    simp [vsemirnovA]
  rw [hA_zero] at hneg
  norm_num at hneg

lemma one_add_vsemirnovA_ne_zero_of_mem_range
    {p n : Nat} [Fact p.Prime] (omega : Complex)
    (hp : p = 2 * n + 1) (homega : IsPrimitiveRoot omega p)
    {i : Nat} (hi : i ∈ range (n + 1)) :
    1 + vsemirnovA p omega i ≠ 0 := by
  intro hzero
  have hneg : vsemirnovA p omega i = -1 := by
    linear_combination hzero
  exact vsemirnovA_ne_neg_one_of_mem_range omega hp homega hi hneg

lemma vsemirnovA_inv_sq_eq_inverse_even_power
    {p n i : Nat} [Fact p.Prime] (omega : Complex)
    (hp : p = 2 * n + 1) (hi : i ∈ range (n + 1)) :
    (vsemirnovA p omega i)⁻¹ ^ 2 = omega⁻¹ ^ (2 * i) := by
  calc
    (vsemirnovA p omega i)⁻¹ ^ 2 =
        (vsemirnovA p omega i ^ 2)⁻¹ := by
      rw [inv_pow]
    _ = (omega ^ (2 * i))⁻¹ := by
      rw [vsemirnovA_sq_eq_even_power omega hp hi]
    _ = omega⁻¹ ^ (2 * i) := by
      rw [inv_pow]

lemma vsemirnovA_inv_eq_legendre_mul_inverse_power
    {p n i : Nat} [Fact p.Prime] (omega : Complex)
    (hp : p = 2 * n + 1) (homega : IsPrimitiveRoot omega p)
    (hi : i ∈ range (n + 1)) (hi_pos : 0 < i) :
    (vsemirnovA p omega i)⁻¹ = legendreComplex p i * omega⁻¹ ^ i := by
  have hleg :
      legendreComplex p i * legendreComplex p i = 1 :=
    legendreComplex_mul_self_eq_one_of_mem_range_pos hp hi hi_pos
  have hleg_ne : legendreComplex p i ≠ 0 := by
    intro hzero
    rw [hzero, zero_mul] at hleg
    norm_num at hleg
  have hpprime : p.Prime := Fact.out
  have homega_ne : omega ≠ 0 := homega.ne_zero hpprime.ne_zero
  have hpow_ne : omega ^ i ≠ 0 := pow_ne_zero i homega_ne
  rw [vsemirnovA, if_neg (Nat.ne_of_gt hi_pos)]
  rw [inv_pow]
  field_simp [hleg_ne, hpow_ne]
  rw [show legendreComplex p i ^ 2 = 1 by simpa [pow_two] using hleg]

lemma vsemirnovA_sub_inv_eq_legendre_mul_power_sub_inverse_power
    {p n i : Nat} [Fact p.Prime] (omega : Complex)
    (hp : p = 2 * n + 1) (homega : IsPrimitiveRoot omega p)
    (hi : i ∈ range (n + 1)) :
    vsemirnovA p omega i - (vsemirnovA p omega i)⁻¹ =
      legendreComplex p i * (omega ^ i - omega⁻¹ ^ i) := by
  by_cases hi0 : i = 0
  · subst i
    simp [vsemirnovA, legendreComplex_zero]
  · have hi_pos : 0 < i := Nat.pos_of_ne_zero hi0
    rw [vsemirnovA_inv_eq_legendre_mul_inverse_power omega hp homega hi hi_pos]
    rw [vsemirnovA, if_neg hi0]
    ring

lemma sum_vsemirnovA_sub_inv_range_eq_legendre_power_difference
    {p n : Nat} [Fact p.Prime] (omega : Complex)
    (hp : p = 2 * n + 1) (homega : IsPrimitiveRoot omega p) :
    (∑ i ∈ range (n + 1),
        (vsemirnovA p omega i - (vsemirnovA p omega i)⁻¹)) =
      ∑ i ∈ range (n + 1),
        legendreComplex p i * (omega ^ i - omega⁻¹ ^ i) := by
  refine sum_congr rfl ?_
  intro i hi
  exact vsemirnovA_sub_inv_eq_legendre_mul_power_sub_inverse_power omega hp homega hi

lemma vsemirnovA_cube_sub_inv_cube_eq_legendre_mul_power_three_sub_inverse_power
    {p n i : Nat} [Fact p.Prime] (omega : Complex)
    (hp : p = 2 * n + 1) (homega : IsPrimitiveRoot omega p)
    (hi : i ∈ range (n + 1)) :
    vsemirnovA p omega i ^ 3 - (vsemirnovA p omega i)⁻¹ ^ 3 =
      legendreComplex p i * (omega ^ (3 * i) - omega⁻¹ ^ (3 * i)) := by
  by_cases hi0 : i = 0
  · subst i
    simp [vsemirnovA, legendreComplex_zero]
  · have hi_pos : 0 < i := Nat.pos_of_ne_zero hi0
    have hleg :
        legendreComplex p i * legendreComplex p i = 1 :=
      legendreComplex_mul_self_eq_one_of_mem_range_pos hp hi hi_pos
    have hlegpow : legendreComplex p i ^ 3 = legendreComplex p i := by
      rw [show legendreComplex p i ^ 3 =
          legendreComplex p i * (legendreComplex p i * legendreComplex p i) by ring]
      rw [hleg]
      ring
    rw [vsemirnovA_inv_eq_legendre_mul_inverse_power omega hp homega hi hi_pos]
    rw [vsemirnovA, if_neg hi0]
    rw [mul_pow, mul_pow, hlegpow]
    rw [show (omega ^ i) ^ 3 = omega ^ (3 * i) by
      rw [← pow_mul]
      congr 1
      omega]
    rw [show (omega⁻¹ ^ i) ^ 3 = omega⁻¹ ^ (3 * i) by
      rw [← pow_mul]
      congr 1
      omega]
    ring

lemma legendre_power_mul_pair_eq_difference
    {p n a i : Nat} [Fact p.Prime] (omega : Complex)
    (hp : p = 2 * n + 1) (hp4 : p % 4 = 3)
    (homega : IsPrimitiveRoot omega p) (hi : i ∈ Ico 1 (n + 1)) :
    legendreComplex p (i : Int) * omega ^ (a * i) +
        legendreComplex p ((p - i : Nat) : Int) * omega ^ (a * (p - i)) =
      legendreComplex p (i : Int) * (omega ^ (a * i) - omega⁻¹ ^ (a * i)) := by
  have hi_bounds := mem_Ico.mp hi
  have hi_lt_p : i < p := by omega
  have hleg :
      legendreComplex p ((p - i : Nat) : Int) = -legendreComplex p (i : Int) :=
    legendreComplex_nat_sub_eq_neg_of_mod_four_eq_three p hp4 hi_lt_p
  have hle : i ≤ p := hi_lt_p.le
  have hpowOrder : omega ^ (a * p) = 1 := by
    rw [Nat.mul_comm a p]
    rw [pow_mul, homega.pow_eq_one, one_pow]
  have hsum : a * i + a * (p - i) = a * p := by
    rw [← Nat.mul_add]
    rw [Nat.add_sub_of_le hle]
  have hpow : omega ^ (a * (p - i)) = omega⁻¹ ^ (a * i) := by
    exact (inverse_pow_eq_pow_of_add omega hpowOrder hsum).symm
  rw [hleg, hpow]
  ring

lemma legendre_power_mul_difference_half_range_eq_full_range
    {p n a : Nat} [Fact p.Prime] (omega : Complex)
    (hp : p = 2 * n + 1) (hp4 : p % 4 = 3)
    (homega : IsPrimitiveRoot omega p) :
    (∑ i ∈ range (n + 1),
        legendreComplex p (i : Int) * (omega ^ (a * i) - omega⁻¹ ^ (a * i))) =
      ∑ i ∈ range p, legendreComplex p (i : Int) * omega ^ (a * i) := by
  let f : Nat → Complex := fun i => legendreComplex p (i : Int) * omega ^ (a * i)
  let g : Nat → Complex :=
    fun i => legendreComplex p (i : Int) * (omega ^ (a * i) - omega⁻¹ ^ (a * i))
  have hp_le : n + 1 ≤ p := by omega
  have hhead :
      (∑ i ∈ range (n + 1), f i) = ∑ i ∈ Ico 1 (n + 1), f i := by
    rw [Finset.sum_range_eq_add_Ico f (Nat.succ_pos n)]
    have hf0 : f 0 = 0 := by
      simp [f, legendreComplex_zero]
    rw [hf0, zero_add]
  have hleft :
      (∑ i ∈ range (n + 1), g i) = ∑ i ∈ Ico 1 (n + 1), g i := by
    rw [Finset.sum_range_eq_add_Ico g (Nat.succ_pos n)]
    have hg0 : g 0 = 0 := by
      simp [g, legendreComplex_zero]
    rw [hg0, zero_add]
  have htail :
      (∑ i ∈ Ico (n + 1) p, f i) = ∑ i ∈ Ico 1 (n + 1), f (p - i) := by
    have h :=
      Finset.sum_Ico_reflect f 1 (m := n + 1) (n := p) (by omega)
    have hstart : p + 1 - (n + 1) = n + 1 := by omega
    have hend : p + 1 - 1 = p := by omega
    simpa [hstart, hend] using h.symm
  calc
    (∑ i ∈ range (n + 1),
        legendreComplex p (i : Int) * (omega ^ (a * i) - omega⁻¹ ^ (a * i))) =
        ∑ i ∈ range (n + 1), g i := by
      rfl
    _ = ∑ i ∈ Ico 1 (n + 1), g i := hleft
    _ = ∑ i ∈ Ico 1 (n + 1), (f i + f (p - i)) := by
      refine sum_congr rfl ?_
      intro i hi
      exact (legendre_power_mul_pair_eq_difference omega hp hp4 homega hi).symm
    _ = (∑ i ∈ Ico 1 (n + 1), f i) + ∑ i ∈ Ico 1 (n + 1), f (p - i) := by
      rw [Finset.sum_add_distrib]
    _ = (∑ i ∈ range (n + 1), f i) + ∑ i ∈ Ico (n + 1) p, f i := by
      rw [hhead, htail]
    _ = ∑ i ∈ range p, f i := by
      exact Finset.sum_range_add_sum_Ico f hp_le
    _ = ∑ i ∈ range p, legendreComplex p (i : Int) * omega ^ (a * i) := by
      rfl

lemma legendre_power_difference_half_range_eq_full_range
    {p n : Nat} [Fact p.Prime] (omega : Complex)
    (hp : p = 2 * n + 1) (hp4 : p % 4 = 3)
    (homega : IsPrimitiveRoot omega p) :
    (∑ i ∈ range (n + 1),
        legendreComplex p (i : Int) * (omega ^ i - omega⁻¹ ^ i)) =
      ∑ i ∈ range p, legendreComplex p (i : Int) * omega ^ i := by
  simpa using
    (legendre_power_mul_difference_half_range_eq_full_range
      (p := p) (n := n) (a := 1) omega hp hp4 homega)

lemma legendre_power_three_difference_half_range_eq_full_range
    {p n : Nat} [Fact p.Prime] (omega : Complex)
    (hp : p = 2 * n + 1) (hp4 : p % 4 = 3)
    (homega : IsPrimitiveRoot omega p) :
    (∑ i ∈ range (n + 1),
        legendreComplex p (i : Int) * (omega ^ (3 * i) - omega⁻¹ ^ (3 * i))) =
      ∑ i ∈ range p, legendreComplex p (i : Int) * omega ^ (3 * i) := by
  exact
    legendre_power_mul_difference_half_range_eq_full_range
      (p := p) (n := n) (a := 3) omega hp hp4 homega

lemma legendre_power_difference_half_range_sq_eq_neg
    {p n : Nat} [Fact p.Prime] [NeZero p] (omega : Complex)
    (hp : p = 2 * n + 1) (hp4 : p % 4 = 3)
    (homega : IsPrimitiveRoot omega p) :
    (∑ i ∈ range (n + 1),
        legendreComplex p (i : Int) * (omega ^ i - omega⁻¹ ^ i)) ^ 2 =
      -(p : Complex) := by
  rw [legendre_power_difference_half_range_eq_full_range omega hp hp4 homega]
  exact legendreComplex_omega_range_sum_sq_eq_neg p hp4 omega homega

lemma legendre_power_three_difference_half_range_eq_legendre_three_mul
    {p n : Nat} [Fact p.Prime] [NeZero p] (omega : Complex)
    (hp : p = 2 * n + 1) (hp7 : 7 ≤ p) (hp4 : p % 4 = 3)
    (homega : IsPrimitiveRoot omega p) :
    (∑ i ∈ range (n + 1),
        legendreComplex p (i : Int) * (omega ^ (3 * i) - omega⁻¹ ^ (3 * i))) =
      legendreComplex p 3 *
        (∑ i ∈ range (n + 1),
          legendreComplex p (i : Int) * (omega ^ i - omega⁻¹ ^ i)) := by
  have hfirst := legendre_power_difference_half_range_eq_full_range omega hp hp4 homega
  have hthird := legendre_power_three_difference_half_range_eq_full_range omega hp hp4 homega
  have hsum1 := zmod_quadratic_gaussSum_zmodChar_eq_range_sum p omega homega.pow_eq_one
  have hsum3 :=
    zmod_quadratic_gaussSum_zmodChar_mulShift_nat_eq_range_sum
      p omega homega.pow_eq_one 3
  have hshift :=
    zmod_quadratic_gaussSum_zmodChar_mulShift_three_eq_legendreComplex p hp7 omega homega
  dsimp only at hsum1 hsum3 hshift
  calc
    (∑ i ∈ range (n + 1),
        legendreComplex p (i : Int) * (omega ^ (3 * i) - omega⁻¹ ^ (3 * i))) =
        ∑ i ∈ range p, legendreComplex p (i : Int) * omega ^ (3 * i) := hthird
    _ = legendreComplex p 3 *
        (∑ i ∈ range p, legendreComplex p (i : Int) * omega ^ i) := by
      calc
        ∑ i ∈ range p, legendreComplex p (i : Int) * omega ^ (3 * i) =
            gaussSum ((quadraticChar (ZMod p)).ringHomComp (Int.castRingHom Complex))
              ((AddChar.zmodChar p homega.pow_eq_one).mulShift (3 : ZMod p)) := by
          exact hsum3.symm
        _ = legendreComplex p 3 *
            gaussSum ((quadraticChar (ZMod p)).ringHomComp (Int.castRingHom Complex))
              (AddChar.zmodChar p homega.pow_eq_one) := by
          simpa using hshift
        _ = legendreComplex p 3 *
            (∑ i ∈ range p, legendreComplex p (i : Int) * omega ^ i) := by
          rw [hsum1]
    _ = legendreComplex p 3 *
        (∑ i ∈ range (n + 1),
          legendreComplex p (i : Int) * (omega ^ i - omega⁻¹ ^ i)) := by
      rw [← hfirst]

lemma legendre_power_three_difference_half_range_sq_eq_neg
    {p n : Nat} [Fact p.Prime] [NeZero p] (omega : Complex)
    (hp : p = 2 * n + 1) (hp7 : 7 ≤ p) (hp4 : p % 4 = 3)
    (homega : IsPrimitiveRoot omega p) :
    (∑ i ∈ range (n + 1),
        legendreComplex p (i : Int) * (omega ^ (3 * i) - omega⁻¹ ^ (3 * i))) ^ 2 =
      -(p : Complex) := by
  rw [legendre_power_three_difference_half_range_eq_full_range omega hp hp4 homega]
  exact legendreComplex_omega_range_sum_three_mul_sq_eq_neg p hp7 hp4 omega homega

lemma sum_vsemirnovA_cube_sub_inv_cube_range_eq_legendre_power_three_difference
    {p n : Nat} [Fact p.Prime] (omega : Complex)
    (hp : p = 2 * n + 1) (homega : IsPrimitiveRoot omega p) :
    (∑ i ∈ range (n + 1),
        (vsemirnovA p omega i ^ 3 - (vsemirnovA p omega i)⁻¹ ^ 3)) =
      ∑ i ∈ range (n + 1),
        legendreComplex p i * (omega ^ (3 * i) - omega⁻¹ ^ (3 * i)) := by
  refine sum_congr rfl ?_
  intro i hi
  exact vsemirnovA_cube_sub_inv_cube_eq_legendre_mul_power_three_sub_inverse_power
    omega hp homega hi

lemma sum_vsemirnovA_sub_inv_range_eq_zmodChar_gaussSum
    {p n : Nat} [Fact p.Prime] [NeZero p] (omega : Complex)
    (hp : p = 2 * n + 1) (hp4 : p % 4 = 3)
    (homega : IsPrimitiveRoot omega p) :
    (∑ i ∈ range (n + 1),
        (vsemirnovA p omega i - (vsemirnovA p omega i)⁻¹)) =
      gaussSum ((quadraticChar (ZMod p)).ringHomComp (Int.castRingHom Complex))
        (AddChar.zmodChar p homega.pow_eq_one) := by
  have hpre := sum_vsemirnovA_sub_inv_range_eq_legendre_power_difference omega hp homega
  have hhalf := legendre_power_difference_half_range_eq_full_range omega hp hp4 homega
  have hsum := zmod_quadratic_gaussSum_zmodChar_eq_range_sum p omega homega.pow_eq_one
  dsimp only at hsum
  calc
    (∑ i ∈ range (n + 1),
        (vsemirnovA p omega i - (vsemirnovA p omega i)⁻¹)) =
        ∑ i ∈ range (n + 1),
          legendreComplex p (i : Int) * (omega ^ i - omega⁻¹ ^ i) := hpre
    _ = ∑ i ∈ range p, legendreComplex p (i : Int) * omega ^ i := hhalf
    _ = gaussSum ((quadraticChar (ZMod p)).ringHomComp (Int.castRingHom Complex))
        (AddChar.zmodChar p homega.pow_eq_one) := hsum.symm

lemma sum_vsemirnovA_cube_sub_inv_cube_range_eq_zmodChar_gaussSum_three
    {p n : Nat} [Fact p.Prime] [NeZero p] (omega : Complex)
    (hp : p = 2 * n + 1) (hp4 : p % 4 = 3)
    (homega : IsPrimitiveRoot omega p) :
    (∑ i ∈ range (n + 1),
        (vsemirnovA p omega i ^ 3 - (vsemirnovA p omega i)⁻¹ ^ 3)) =
      gaussSum ((quadraticChar (ZMod p)).ringHomComp (Int.castRingHom Complex))
        ((AddChar.zmodChar p homega.pow_eq_one).mulShift (3 : ZMod p)) := by
  have hpre :=
    sum_vsemirnovA_cube_sub_inv_cube_range_eq_legendre_power_three_difference
      omega hp homega
  have hhalf := legendre_power_three_difference_half_range_eq_full_range omega hp hp4 homega
  have hsum :=
    zmod_quadratic_gaussSum_zmodChar_mulShift_nat_eq_range_sum
      p omega homega.pow_eq_one 3
  dsimp only at hsum
  calc
    (∑ i ∈ range (n + 1),
        (vsemirnovA p omega i ^ 3 - (vsemirnovA p omega i)⁻¹ ^ 3)) =
        ∑ i ∈ range (n + 1),
          legendreComplex p (i : Int) * (omega ^ (3 * i) - omega⁻¹ ^ (3 * i)) := hpre
    _ = ∑ i ∈ range p, legendreComplex p (i : Int) * omega ^ (3 * i) := hhalf
    _ = gaussSum ((quadraticChar (ZMod p)).ringHomComp (Int.castRingHom Complex))
        ((AddChar.zmodChar p homega.pow_eq_one).mulShift (3 : ZMod p)) := hsum.symm

lemma sum_vsemirnovA_sub_inv_range_sq_eq_neg
    {p n : Nat} [Fact p.Prime] [NeZero p] (omega : Complex)
    (hp : p = 2 * n + 1) (hp4 : p % 4 = 3)
    (homega : IsPrimitiveRoot omega p) :
    (∑ i ∈ range (n + 1),
        (vsemirnovA p omega i - (vsemirnovA p omega i)⁻¹)) ^ 2 =
      -(p : Complex) := by
  rw [sum_vsemirnovA_sub_inv_range_eq_legendre_power_difference omega hp homega]
  exact legendre_power_difference_half_range_sq_eq_neg omega hp hp4 homega

lemma sum_vsemirnovA_cube_sub_inv_cube_range_eq_legendre_three_mul_sum_sub_inv
    {p n : Nat} [Fact p.Prime] [NeZero p] (omega : Complex)
    (hp : p = 2 * n + 1) (hp7 : 7 ≤ p) (hp4 : p % 4 = 3)
    (homega : IsPrimitiveRoot omega p) :
    (∑ i ∈ range (n + 1),
        (vsemirnovA p omega i ^ 3 - (vsemirnovA p omega i)⁻¹ ^ 3)) =
      legendreComplex p 3 *
        (∑ i ∈ range (n + 1),
          (vsemirnovA p omega i - (vsemirnovA p omega i)⁻¹)) := by
  have hfirst := sum_vsemirnovA_sub_inv_range_eq_legendre_power_difference omega hp homega
  have hthird :=
    sum_vsemirnovA_cube_sub_inv_cube_range_eq_legendre_power_three_difference
      omega hp homega
  calc
    (∑ i ∈ range (n + 1),
        (vsemirnovA p omega i ^ 3 - (vsemirnovA p omega i)⁻¹ ^ 3)) =
        ∑ i ∈ range (n + 1),
          legendreComplex p (i : Int) * (omega ^ (3 * i) - omega⁻¹ ^ (3 * i)) := hthird
    _ = legendreComplex p 3 *
        (∑ i ∈ range (n + 1),
          legendreComplex p (i : Int) * (omega ^ i - omega⁻¹ ^ i)) := by
      exact legendre_power_three_difference_half_range_eq_legendre_three_mul
        omega hp hp7 hp4 homega
    _ = legendreComplex p 3 *
        (∑ i ∈ range (n + 1),
          (vsemirnovA p omega i - (vsemirnovA p omega i)⁻¹)) := by
      rw [← hfirst]

lemma sum_vsemirnovA_cube_sub_inv_cube_range_sq_eq_neg
    {p n : Nat} [Fact p.Prime] [NeZero p] (omega : Complex)
    (hp : p = 2 * n + 1) (hp7 : 7 ≤ p) (hp4 : p % 4 = 3)
    (homega : IsPrimitiveRoot omega p) :
    (∑ i ∈ range (n + 1),
        (vsemirnovA p omega i ^ 3 - (vsemirnovA p omega i)⁻¹ ^ 3)) ^ 2 =
      -(p : Complex) := by
  rw [sum_vsemirnovA_cube_sub_inv_cube_range_eq_legendre_power_three_difference
    omega hp homega]
  exact legendre_power_three_difference_half_range_sq_eq_neg omega hp hp7 hp4 homega

lemma sum_vsemirnovA_sq_sub_inv_sq_range_eq_even_power_difference
    {p n : Nat} [Fact p.Prime] (omega : Complex)
    (hp : p = 2 * n + 1) :
    (∑ i ∈ range (n + 1),
        (vsemirnovA p omega i ^ 2 - (vsemirnovA p omega i)⁻¹ ^ 2)) =
      (∑ i ∈ range (n + 1), omega ^ (2 * i)) -
        (∑ i ∈ range (n + 1), omega⁻¹ ^ (2 * i)) := by
  rw [Finset.sum_sub_distrib]
  congr 1
  · refine sum_congr rfl ?_
    intro i hi
    exact vsemirnovA_sq_eq_even_power omega hp hi
  · refine sum_congr rfl ?_
    intro i hi
    exact vsemirnovA_inv_sq_eq_inverse_even_power omega hp hi

end

end SunConjecture34
end SunFormalization
