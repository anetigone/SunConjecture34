import Mathlib.Tactic
import SunFormalization.SunConjecture34.Statement

set_option linter.style.header false

/-!
Basic Legendre-symbol lemmas used by the determinant reduction.
-/

namespace SunFormalization
namespace SunConjecture34

noncomputable section

lemma ne_two_of_mod_four_eq_three {p : Nat} (hp4 : p % 4 = 3) : p ≠ 2 := by
  omega

lemma legendreSym_neg_of_mod_four_eq_three
    (p : Nat) [Fact p.Prime] (hp4 : p % 4 = 3) (a : Int) :
    legendreSym p (-a) = -legendreSym p a := by
  rw [legendreSym.at_neg (ne_two_of_mod_four_eq_three hp4) a,
    ZMod.χ₄_nat_three_mod_four hp4]
  ring

lemma legendreComplex_neg_of_mod_four_eq_three
    (p : Nat) [Fact p.Prime] (hp4 : p % 4 = 3) (a : Int) :
    legendreComplex p (-a) = -legendreComplex p a := by
  unfold legendreComplex
  rw [legendreSym_neg_of_mod_four_eq_three p hp4 a]
  norm_num

lemma legendreComplex_nat_sub_eq_neg_of_mod_four_eq_three
    (p : Nat) [Fact p.Prime] (hp4 : p % 4 = 3)
    {i : Nat} (hi_lt : i < p) :
    legendreComplex p ((p - i : Nat) : Int) = -legendreComplex p (i : Int) := by
  have hle : i ≤ p := hi_lt.le
  have hmod :
      (((p - i : Nat) : Int) % (p : Int)) = (-(i : Int)) % (p : Int) := by
    rw [Nat.cast_sub hle]
    have hrewrite : (p : Int) - (i : Int) = -(i : Int) + (p : Int) * 1 := by
      ring
    rw [hrewrite]
    rw [Int.add_mul_emod_self_left]
  calc
    legendreComplex p ((p - i : Nat) : Int) = legendreComplex p (-(i : Int)) := by
      unfold legendreComplex
      rw [legendreSym.mod p ((p - i : Nat) : Int),
        legendreSym.mod p (-(i : Int)), hmod]
    _ = -legendreComplex p (i : Int) := by
      exact legendreComplex_neg_of_mod_four_eq_three p hp4 (i : Int)

lemma legendreComplex_zero (p : Nat) [Fact p.Prime] :
    legendreComplex p 0 = 0 := by
  unfold legendreComplex
  rw [legendreSym.at_zero]
  norm_num

lemma legendreSym_three_eq_neg_one_of_mod_six_eq_one
    (p : Nat) [Fact p.Prime] (hp4 : p % 4 = 3) (hp6 : p % 6 = 1) :
    legendreSym p 3 = -1 := by
  have hp3 : p % 3 = 1 := by omega
  rw [(by rfl : (3 : Int) = (3 : Nat)),
    legendreSym.quadratic_reciprocity_three_mod_four (by norm_num) hp4]
  rw [legendreSym.mod]
  have hpmod : (p : Int) % (3 : Int) = 1 := by omega
  rw [show (p : Int) % (3 : Nat) = 1 by simpa using hpmod]
  norm_num [legendreSym]

lemma legendreSym_three_eq_one_of_mod_six_eq_five
    (p : Nat) [Fact p.Prime] (hp4 : p % 4 = 3) (hp6 : p % 6 = 5) :
    legendreSym p 3 = 1 := by
  have hp3 : p % 3 = 2 := by omega
  rw [(by rfl : (3 : Int) = (3 : Nat)),
    legendreSym.quadratic_reciprocity_three_mod_four (by norm_num) hp4]
  rw [legendreSym.mod]
  have hpmod : (p : Int) % (3 : Int) = 2 := by omega
  rw [show (p : Int) % (3 : Nat) = 2 by simpa using hpmod]
  norm_num [legendreSym]

lemma legendreComplex_three_eq_neg_one_of_mod_six_eq_one
    (p : Nat) [Fact p.Prime] (hp4 : p % 4 = 3) (hp6 : p % 6 = 1) :
    legendreComplex p 3 = -1 := by
  unfold legendreComplex
  rw [legendreSym_three_eq_neg_one_of_mod_six_eq_one p hp4 hp6]
  norm_num

lemma legendreComplex_three_eq_one_of_mod_six_eq_five
    (p : Nat) [Fact p.Prime] (hp4 : p % 4 = 3) (hp6 : p % 6 = 5) :
    legendreComplex p 3 = 1 := by
  unfold legendreComplex
  rw [legendreSym_three_eq_one_of_mod_six_eq_five p hp4 hp6]
  norm_num

lemma legendreSym_two_eq_neg_one_of_mod_eight_eq_three
    (p : Nat) [Fact p.Prime] (hp8 : p % 8 = 3) :
    legendreSym p 2 = -1 := by
  have hp2 : p ≠ 2 := by omega
  rw [legendreSym.at_two hp2, ZMod.χ₈_nat_mod_eight, hp8]
  norm_num [ZMod.χ₈]

lemma legendreSym_two_eq_one_of_mod_eight_eq_seven
    (p : Nat) [Fact p.Prime] (hp8 : p % 8 = 7) :
    legendreSym p 2 = 1 := by
  have hp2 : p ≠ 2 := by omega
  rw [legendreSym.at_two hp2, ZMod.χ₈_nat_mod_eight, hp8]
  norm_num [ZMod.χ₈]

lemma legendreComplex_two_eq_neg_one_of_mod_eight_eq_three
    (p : Nat) [Fact p.Prime] (hp8 : p % 8 = 3) :
    legendreComplex p 2 = -1 := by
  unfold legendreComplex
  rw [legendreSym_two_eq_neg_one_of_mod_eight_eq_three p hp8]
  norm_num

lemma legendreComplex_two_eq_one_of_mod_eight_eq_seven
    (p : Nat) [Fact p.Prime] (hp8 : p % 8 = 7) :
    legendreComplex p 2 = 1 := by
  unfold legendreComplex
  rw [legendreSym_two_eq_one_of_mod_eight_eq_seven p hp8]
  norm_num

lemma legendreComplex_mul_self_eq_one_of_zmod_ne_zero
    (p a : Nat) [Fact p.Prime] (ha : (a : ZMod p) ≠ 0) :
    legendreComplex p a * legendreComplex p a = 1 := by
  unfold legendreComplex
  have h := legendreSym.sq_one (p := p) (a := (a : Int)) (by simpa using ha)
  rw [← pow_two]
  norm_num [← Int.cast_pow, h]

lemma rOverD_pre_reciprocity_eq_neg_floor_of_mod_six_eq_one
    {p n : Nat} [Fact p.Prime] (hp : p = 2 * n + 1)
    (hp4 : p % 4 = 3) (hp6 : p % 6 = 1) :
    (1 / 2 : Complex) - (p : Complex) / 6 + legendreComplex p 3 / 3 =
      -(((n / 3 : Nat) : Complex)) := by
  rw [legendreComplex_three_eq_neg_one_of_mod_six_eq_one p hp4 hp6]
  have hn : n / 3 = (p - 1) / 6 := by omega
  rw [hn]
  have hcast : (((p - 1) / 6 : Nat) : Complex) = ((p : Complex) - 1) / 6 := by
    let k := (p - 1) / 6
    have hpdecomp : p = 6 * k + 1 := by omega
    rw [hpdecomp]
    norm_num [k]
  rw [hcast]
  ring

lemma rOverD_pre_reciprocity_eq_neg_floor_of_mod_six_eq_five
    {p n : Nat} [Fact p.Prime] (hp : p = 2 * n + 1)
    (hp4 : p % 4 = 3) (hp6 : p % 6 = 5) :
    (1 / 2 : Complex) - (p : Complex) / 6 + legendreComplex p 3 / 3 =
      -(((n / 3 : Nat) : Complex)) := by
  rw [legendreComplex_three_eq_one_of_mod_six_eq_five p hp4 hp6]
  have hn : n / 3 = (p - 5) / 6 := by omega
  rw [hn]
  have hcast : (((p - 5) / 6 : Nat) : Complex) = ((p : Complex) - 5) / 6 := by
    let k := (p - 5) / 6
    have hpdecomp : p = 6 * k + 5 := by omega
    rw [hpdecomp]
    norm_num [k]
  rw [hcast]
  ring

lemma rOverD_pre_reciprocity_eq_neg_floor
    {p n : Nat} [Fact p.Prime] (hp : p = 2 * n + 1) (hp7 : 7 <= p)
    (hp4 : p % 4 = 3) :
    (1 / 2 : Complex) - (p : Complex) / 6 + legendreComplex p 3 / 3 =
      -(((n / 3 : Nat) : Complex)) := by
  have hp2 : p % 2 = 1 := by
    exact (Nat.Prime.mod_two_eq_one_iff_ne_two (Fact.out : p.Prime)).mpr (by omega)
  have hp3nz : p % 3 ≠ 0 := by
    intro h
    have h3dvd : 3 ∣ p := Nat.dvd_iff_mod_eq_zero.mpr h
    have hp_eq_three : p = 3 :=
      (Nat.Prime.dvd_iff_eq (Fact.out : p.Prime) (by norm_num : 3 ≠ 1)).mp h3dvd
    omega
  have hp6 : p % 6 = 1 ∨ p % 6 = 5 := by omega
  rcases hp6 with hp6 | hp6
  · exact rOverD_pre_reciprocity_eq_neg_floor_of_mod_six_eq_one hp hp4 hp6
  · exact rOverD_pre_reciprocity_eq_neg_floor_of_mod_six_eq_five hp hp4 hp6

end

end SunConjecture34
end SunFormalization
