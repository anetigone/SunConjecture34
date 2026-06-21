import SunFormalization.SunConjecture34.Indexing

set_option linter.style.header false

/-!
Chapman's full Legendre-symbol matrix and basic index facts.
-/

namespace SunFormalization
namespace SunConjecture34

noncomputable section

/-- The order of Chapman's full matrix for an odd prime `p`. -/
def chapmanSize (p : Nat) : Nat :=
  (p + 1) / 2

/-- Chapman's matrix `C = [chi(j-i)]_{0 <= i,j <= (p-1)/2}`. -/
def fullChapmanMatrix (p : Nat) [Fact p.Prime] :
    Matrix (Fin (chapmanSize p)) (Fin (chapmanSize p)) Complex :=
  chapmanBlock p (chapmanSize p)

lemma chapmanSize_eq_of_eq_two_mul_add_one {p n : Nat}
    (hp : p = 2 * n + 1) :
    chapmanSize p = n + 1 := by
  subst p
  unfold chapmanSize
  omega

lemma chapmanSize_even_of_mod_four_eq_three {p : Nat} (hp4 : p % 4 = 3) :
    Even (chapmanSize p) := by
  unfold chapmanSize
  refine ⟨p / 4 + 1, ?_⟩
  have hdiv := Nat.div_add_mod p 4
  omega

lemma fullChapmanMatrix_transpose_of_mod_four_eq_three
    (p : Nat) [Fact p.Prime] (hp4 : p % 4 = 3) :
    (fullChapmanMatrix p).transpose = -(fullChapmanMatrix p) := by
  unfold fullChapmanMatrix
  exact chapmanBlock_transpose_of_mod_four_eq_three p (chapmanSize p) hp4

end

end SunConjecture34
end SunFormalization
