import Mathlib.Tactic
import SunFormalization.SunConjecture34.Statement

set_option linter.style.header false

/-!
Verified base cases and sanity checks for the formal statement.
-/

namespace SunFormalization
namespace SunConjecture34

noncomputable section

/-- The theorem is completely verified in the smallest admissible case `p = 7`. -/
theorem statement_seven [Fact (Nat.Prime 7)] : Statement 7 := by
  unfold Statement truncatedMatrix targetPolynomial entryPolynomial legendreComplex truncSize
  norm_num
  rw [Matrix.det_fin_one]

/-- The next admissible case `p = 11`, checked by explicit determinant expansion. -/
theorem statement_eleven [Fact (Nat.Prime 11)] : Statement 11 := by
  unfold Statement truncatedMatrix targetPolynomial entryPolynomial legendreComplex truncSize
  norm_num
  rw [Matrix.det_fin_three]
  norm_num
  ring_nf
  rw [Polynomial.C_ofNat]

end

end SunConjecture34
end SunFormalization
