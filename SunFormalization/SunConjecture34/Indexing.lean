import SunFormalization.SunConjecture34.PolynomialMatrices

set_option linter.style.header false

/-!
Arithmetic facts for the paper's index conventions.
-/

namespace SunFormalization
namespace SunConjecture34

lemma truncSize_two_mul_add_one (n : Nat) (hn : 2 <= n) :
    truncSize (2 * n + 1) = n - 2 := by
  unfold truncSize
  omega

lemma truncSize_eq_of_eq_two_mul_add_one {p n : Nat}
    (hp : p = 2 * n + 1) (hn : 2 <= n) :
    truncSize p = n - 2 := by
  subst p
  exact truncSize_two_mul_add_one n hn

lemma eq_two_mul_half_add_one_of_mod_four_eq_three {p : Nat}
    (hp4 : p % 4 = 3) :
    p = 2 * (p / 2) + 1 := by
  have hpodd : p % 2 = 1 := Nat.odd_of_mod_four_eq_three hp4
  have h := Nat.div_add_mod p 2
  omega

lemma three_le_half_of_seven_le {p : Nat} (hp7 : 7 <= p) :
    3 <= p / 2 := by
  omega

lemma two_le_half_of_seven_le {p : Nat} (hp7 : 7 <= p) :
    2 <= p / 2 := by
  omega

lemma truncSize_eq_half_sub_two {p : Nat}
    (hp7 : 7 <= p) (hp4 : p % 4 = 3) :
    truncSize p = p / 2 - 2 :=
  truncSize_eq_of_eq_two_mul_add_one
    (eq_two_mul_half_add_one_of_mod_four_eq_three hp4)
    (two_le_half_of_seven_le hp7)

lemma odd_index_of_eq_two_mul_add_one_mod_four_eq_three {p n : Nat}
    (hp : p = 2 * n + 1) (hp4 : p % 4 = 3) :
    Odd n := by
  have hnmod : n % 2 = 1 := by
    rcases Nat.mod_two_eq_zero_or_one n with hn | hn
    · exfalso
      have hneven : Even n := Nat.even_iff.mpr hn
      rcases hneven with ⟨k, hk⟩
      rw [hp, hk] at hp4
      omega
    · exact hn
  exact Nat.odd_iff.mpr hnmod

lemma even_half_add_one_of_mod_four_eq_three {p : Nat}
    (hp4 : p % 4 = 3) :
    Even (p / 2 + 1) := by
  have hnodd : Odd (p / 2) :=
    odd_index_of_eq_two_mul_add_one_mod_four_eq_three
      (eq_two_mul_half_add_one_of_mod_four_eq_three hp4) hp4
  rcases hnodd with ⟨k, hk⟩
  refine ⟨k + 1, ?_⟩
  omega

lemma range_half_add_one_card_even_of_mod_four_eq_three {p : Nat}
    (hp4 : p % 4 = 3) :
    Even (Finset.range (p / 2 + 1)).card := by
  simpa using even_half_add_one_of_mod_four_eq_three hp4

lemma three_le_index_of_seven_le_eq_two_mul_add_one {p n : Nat}
    (hp : p = 2 * n + 1) (hp7 : 7 <= p) :
    3 <= n := by
  rw [hp] at hp7
  omega

lemma odd_trunc_index_of_eq_two_mul_add_one_mod_four_eq_three {p n : Nat}
    (hp : p = 2 * n + 1) (hp7 : 7 <= p) (hp4 : p % 4 = 3) :
    Odd (n - 2) := by
  have hnodd : Odd n := odd_index_of_eq_two_mul_add_one_mod_four_eq_three hp hp4
  have hn3 : 3 <= n := three_le_index_of_seven_le_eq_two_mul_add_one hp hp7
  rcases hnodd with ⟨k, hk⟩
  refine ⟨k - 1, ?_⟩
  omega

lemma chapmanBlock_reductionT_det_eq_zero {p n : Nat} [Fact p.Prime]
    (hp : p = 2 * n + 1) (hp7 : 7 <= p) (hp4 : p % 4 = 3) :
    (chapmanBlock p (n - 2)).det = 0 :=
  chapmanBlock_det_eq_zero_of_odd p (n - 2) hp4
    (odd_trunc_index_of_eq_two_mul_add_one_mod_four_eq_three hp hp7 hp4)

lemma floor_identity_index (n : Nat) :
    n - 1 - n / 3 = (2 * n - 1) / 3 := by
  have hsplit := Nat.div_add_mod n 3
  have hmodlt : n % 3 < 3 := Nat.mod_lt n (by norm_num)
  omega

lemma floor_identity_eq_of_eq_two_mul_add_one {p n : Nat}
    (hp : p = 2 * n + 1) :
    n - 1 - n / 3 = (p - 2) / 3 := by
  rw [hp]
  exact floor_identity_index n

lemma targetPolynomial_eq_index_square_X {p n : Nat}
    (hp : p = 2 * n + 1) :
    targetPolynomial p =
      Polynomial.C ((((n - 1 - n / 3) ^ 2 : Nat) : Complex)) * Polynomial.X := by
  unfold targetPolynomial
  rw [floor_identity_eq_of_eq_two_mul_add_one hp]

lemma targetPolynomial_eq_half_square_X {p : Nat}
    (hp4 : p % 4 = 3) :
    targetPolynomial p =
      Polynomial.C ((((p / 2 - 1 - (p / 2) / 3) ^ 2 : Nat) : Complex)) *
        Polynomial.X := by
  exact targetPolynomial_eq_index_square_X
    (eq_two_mul_half_add_one_of_mod_four_eq_three hp4)

end SunConjecture34
end SunFormalization
