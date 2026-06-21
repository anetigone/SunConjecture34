import SunFormalization.SunConjecture34.LinearAlgebra

set_option linter.style.header false

/-!
Polynomial matrix decompositions for the final determinant identity.
-/

namespace SunFormalization
namespace SunConjecture34

noncomputable section

/-- The matrix all of whose entries are the polynomial variable `X`. -/
def allXMatrix (m : Nat) : Matrix (Fin m) (Fin m) (Polynomial Complex) :=
  fun _ _ => Polynomial.X

/-- The all-ones vector over `Complex[X]`. -/
def onePolynomialVec (m : Nat) : Fin m → Polynomial Complex :=
  fun _ => 1

/-- The rank-one all-ones matrix over `Complex[X]`. -/
def oneRankPolynomialMatrix (m : Nat) : Matrix (Fin m) (Fin m) (Polynomial Complex) :=
  Matrix.vecMulVec (onePolynomialVec m) (onePolynomialVec m)

lemma allXMatrix_eq_X_smul_oneRankPolynomialMatrix (m : Nat) :
    allXMatrix m = (Polynomial.X : Polynomial Complex) • oneRankPolynomialMatrix m := by
  ext i j
  simp [allXMatrix, oneRankPolynomialMatrix, onePolynomialVec, Matrix.vecMulVec]

/-- Coerce a complex Legendre-symbol block entrywise into constant polynomials. -/
def symbolPolynomialMatrix (p m : Nat) [Fact p.Prime] :
    Matrix (Fin m) (Fin m) (Polynomial Complex) :=
  fun j k => Polynomial.C (symbolMatrix p m j k)

/-- Coerce a Chapman-oriented block entrywise into constant polynomials. -/
def chapmanPolynomialMatrix (p m : Nat) [Fact p.Prime] :
    Matrix (Fin m) (Fin m) (Polynomial Complex) :=
  fun i j => Polynomial.C (chapmanBlock p m i j)

lemma truncatedMatrix_eq_allX_add_symbolPolynomialMatrix
    (p : Nat) [Fact p.Prime] :
    truncatedMatrix p =
      allXMatrix (truncSize p) + symbolPolynomialMatrix p (truncSize p) := by
  ext j k
  rfl

lemma symbolPolynomialMatrix_eq_neg_chapmanPolynomialMatrix
    (p m : Nat) [Fact p.Prime] (hp4 : p % 4 = 3) :
    symbolPolynomialMatrix p m = -chapmanPolynomialMatrix p m := by
  ext i j
  simp only [symbolPolynomialMatrix, chapmanPolynomialMatrix, symbolMatrix_apply,
    chapmanBlock_apply, Matrix.neg_apply]
  have h : ((i.val : Int) - (j.val : Int)) = -((j.val : Int) - (i.val : Int)) := by
    ring
  rw [h, legendreComplex_neg_of_mod_four_eq_three p hp4]
  simp

lemma truncatedMatrix_eq_allX_sub_chapmanPolynomialMatrix
    (p : Nat) [Fact p.Prime] (hp4 : p % 4 = 3) :
    truncatedMatrix p =
      allXMatrix (truncSize p) - chapmanPolynomialMatrix p (truncSize p) := by
  rw [truncatedMatrix_eq_allX_add_symbolPolynomialMatrix p,
    symbolPolynomialMatrix_eq_neg_chapmanPolynomialMatrix p (truncSize p) hp4]
  ext i j
  simp [sub_eq_add_neg]

end

end SunConjecture34
end SunFormalization
