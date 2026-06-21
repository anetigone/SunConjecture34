import Mathlib.Data.Complex.Basic
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity

set_option linter.style.header false

/-!
Formal statement of Sun Conjecture 3.4 as proved in
`sun_conjecture_3_4.tex`.

This file intentionally contains definitions and the target proposition only.
It does not claim the proof is complete.
-/

namespace SunFormalization
namespace SunConjecture34

noncomputable section

/-- Number of rows and columns in the truncated determinant. -/
def truncSize (p : Nat) : Nat :=
  (p - 5) / 2

/-- The Legendre symbol, coerced to the complex coefficient field. -/
def legendreComplex (p : Nat) [Fact p.Prime] (a : Int) : Complex :=
  (legendreSym p a : Complex)

/-- Entry `x + chi(j-k)` of the truncated Legendre-symbol matrix. -/
def entryPolynomial (p : Nat) [Fact p.Prime] (j k : Fin (truncSize p)) :
    Polynomial Complex :=
  Polynomial.X + Polynomial.C (legendreComplex p ((j.val : Int) - (k.val : Int)))

/-- The truncated Legendre-symbol matrix in `Complex[X]`. -/
def truncatedMatrix (p : Nat) [Fact p.Prime] :
    Matrix (Fin (truncSize p)) (Fin (truncSize p)) (Polynomial Complex) :=
  fun j k => entryPolynomial p j k

/-- The right-hand side `floor((p-2)/3)^2 x`. -/
def targetPolynomial (p : Nat) : Polynomial Complex :=
  Polynomial.C (((((p - 2) / 3) ^ 2 : Nat) : Complex)) * Polynomial.X

/-- Machine statement of the paper's main theorem. -/
def Statement (p : Nat) [Fact p.Prime] : Prop :=
  (truncatedMatrix p).det = targetPolynomial p

end

end SunConjecture34
end SunFormalization
