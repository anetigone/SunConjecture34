import SunFormalization.SunConjecture34.VsemirnovProducts
import SunFormalization.SunConjecture34.SchurKernel
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Splits

set_option linter.style.header false

/-!
Definitions and elementary denominator checks from Vsemirnov's factorization.
-/

namespace SunFormalization
namespace SunConjecture34

noncomputable section

open Finset

def vsemirnovX (omega : Complex) (i : Nat) : Complex :=
  omega ^ (2 * i)

def vsemirnovGPoly (n : Nat) (omega : Complex) : Polynomial Complex :=
  ∏ i ∈ range (n + 1), (Polynomial.X - Polynomial.C (vsemirnovX omega i))

def vsemirnovGQuotient (n : Nat) (omega : Complex) (i : Nat) : Polynomial Complex :=
  ∏ j ∈ (range (n + 1)).erase i, (Polynomial.X - Polynomial.C (vsemirnovX omega j))

def vsemirnovV (n : Nat) (omega : Complex) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) Complex :=
  fun i j => omega ^ (2 * i.val * j.val)

def vsemirnovD (n : Nat) (omega : Complex) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) Complex :=
  Matrix.diagonal
    (fun i => ((vsemirnovGPoly n omega).derivative.eval (vsemirnovX omega i.val))⁻¹)

lemma vsemirnovV_eq_vandermonde (n : Nat) (omega : Complex) :
    vsemirnovV n omega =
      Matrix.vandermonde (fun i : Fin (n + 1) => vsemirnovX omega i.val) := by
  ext i j
  simp [vsemirnovV, vsemirnovX, Matrix.vandermonde, pow_mul, mul_assoc]

lemma vsemirnovV_det_eq_prod_sub (n : Nat) (omega : Complex) :
    (vsemirnovV n omega).det =
      ∏ i : Fin (n + 1), ∏ j ∈ Ioi i,
        (vsemirnovX omega j.val - vsemirnovX omega i.val) := by
  rw [vsemirnovV_eq_vandermonde]
  exact Matrix.det_vandermonde
    (fun i : Fin (n + 1) => vsemirnovX omega i.val)

lemma vsemirnovD_det_eq_prod_inv_derivative (n : Nat) (omega : Complex) :
    (vsemirnovD n omega).det =
      ∏ i : Fin (n + 1),
        ((vsemirnovGPoly n omega).derivative.eval (vsemirnovX omega i.val))⁻¹ := by
  simp [vsemirnovD, Matrix.det_diagonal]

def vsemirnovGMatrix (p n : Nat) [Fact p.Prime] (omega : Complex) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) Complex :=
  Matrix.diagonal (fun i => vsemirnovA p omega i.val)

lemma vsemirnovGMatrix_det_eq_prod
    (p n : Nat) [Fact p.Prime] (omega : Complex) :
    (vsemirnovGMatrix p n omega).det =
      ∏ i : Fin (n + 1), vsemirnovA p omega i.val := by
  simp [vsemirnovGMatrix, Matrix.det_diagonal]

lemma vsemirnovGMatrix_transpose
    (p n : Nat) [Fact p.Prime] (omega : Complex) :
    (vsemirnovGMatrix p n omega).transpose = vsemirnovGMatrix p n omega := by
  ext i j
  by_cases hij : i = j
  · subst j
    simp [vsemirnovGMatrix]
  · have hji : j ≠ i := fun h => hij h.symm
    simp [vsemirnovGMatrix, Matrix.diagonal, hij, hji]

@[implicit_reducible]
noncomputable def vsemirnovGMatrixInvertible
    {p n : Nat} [Fact p.Prime] (omega : Complex)
    (hp : p = 2 * n + 1) (homega : IsPrimitiveRoot omega p) :
    Invertible (vsemirnovGMatrix p n omega) := by
  let v : Fin (n + 1) → Complex := fun i => vsemirnovA p omega i.val
  have hv : ∀ i, v i ≠ 0 := by
    intro i
    exact vsemirnovA_ne_zero_of_mem_range omega hp homega (mem_range.mpr i.isLt)
  letI : Invertible v :=
    { invOf := fun i => (v i)⁻¹
      invOf_mul_self := by
        funext i
        exact inv_mul_cancel₀ (hv i)
      mul_invOf_self := by
        funext i
        exact mul_inv_cancel₀ (hv i) }
  simpa [v, vsemirnovGMatrix] using Matrix.diagonalInvertible v

def vsemirnovCoeffVector (n : Nat) (omega : Complex) (j : Nat) :
    Fin (n + 1) → Complex :=
  fun i => (vsemirnovGQuotient n omega i.val).coeff j

def vsemirnovAPowerVector (p n : Nat) [Fact p.Prime] (omega : Complex) (k : Nat) :
    Fin (n + 1) → Complex :=
  fun i => vsemirnovA p omega i.val ^ k

def vsemirnovAInvVector (p n : Nat) [Fact p.Prime] (omega : Complex) :
    Fin (n + 1) → Complex :=
  fun i => (vsemirnovA p omega i.val)⁻¹

lemma vsemirnovAPowerVector_eq_schurPowerVector
    (p n : Nat) [Fact p.Prime] (omega : Complex) (k : Nat) :
    vsemirnovAPowerVector p n omega k =
      schurPowerVector
        (fun i : Fin (n + 1) => vsemirnovA p omega i.val) k := by
  rfl

lemma vsemirnovAInvVector_eq_schurInvPowerVector
    (p n : Nat) [Fact p.Prime] (omega : Complex) :
    vsemirnovAInvVector p n omega =
      schurInvPowerVector
        (fun i : Fin (n + 1) => vsemirnovA p omega i.val) := by
  rfl

def vsemirnovLagrangeCoeffVector (n : Nat) (omega : Complex) (i : Fin (n + 1)) :
    Fin (n + 1) → Complex :=
  ((vsemirnovGPoly n omega).derivative.eval (vsemirnovX omega i.val))⁻¹ •
    (fun j : Fin (n + 1) => (vsemirnovGQuotient n omega i.val).coeff j.val)

def vsemirnovLagrangeCoeffMatrix (n : Nat) (omega : Complex) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) Complex :=
  fun j i => vsemirnovLagrangeCoeffVector n omega i j

lemma vsemirnovX_inj_on_range
    {p n : Nat} (omega : Complex)
    (hp : p = 2 * n + 1) (homega : IsPrimitiveRoot omega p)
    {i j : Nat} (hi : i ∈ range (n + 1)) (hj : j ∈ range (n + 1))
    (hij : vsemirnovX omega i = vsemirnovX omega j) :
    i = j := by
  have hi_lt : 2 * i < p := by
    have hi' : i < n + 1 := mem_range.mp hi
    omega
  have hj_lt : 2 * j < p := by
    have hj' : j < n + 1 := mem_range.mp hj
    omega
  have htwo : 2 * i = 2 * j := homega.pow_inj hi_lt hj_lt hij
  omega

lemma vsemirnovX_ne_zero_of_isPrimitiveRoot
    {p : Nat} (omega : Complex) (hp0 : p ≠ 0)
    (homega : IsPrimitiveRoot omega p) (i : Nat) :
    vsemirnovX omega i ≠ 0 := by
  have homega_ne : omega ≠ 0 := IsPrimitiveRoot.ne_zero homega hp0
  exact pow_ne_zero (2 * i) homega_ne

set_option linter.flexible false in
lemma vsemirnovGPoly_eval_vsemirnovX_eq_zero
    (n : Nat) (omega : Complex) {i : Nat} (hi : i ∈ range (n + 1)) :
    (vsemirnovGPoly n omega).eval (vsemirnovX omega i) = 0 := by
  rw [vsemirnovGPoly]
  simp [Polynomial.eval_prod]
  rw [Finset.prod_eq_zero_iff]
  exact ⟨i, hi, by simp [vsemirnovX]⟩

lemma vsemirnovGPoly_isRoot_vsemirnovX
    (n : Nat) (omega : Complex) {i : Nat} (hi : i ∈ range (n + 1)) :
    (vsemirnovGPoly n omega).IsRoot (vsemirnovX omega i) := by
  rw [Polynomial.IsRoot.def]
  exact vsemirnovGPoly_eval_vsemirnovX_eq_zero n omega hi

lemma vsemirnovGPoly_monic (n : Nat) (omega : Complex) :
    (vsemirnovGPoly n omega).Monic := by
  rw [vsemirnovGPoly]
  exact Polynomial.monic_prod_X_sub_C (fun i => vsemirnovX omega i) (range (n + 1))

lemma vsemirnovGPoly_ne_zero (n : Nat) (omega : Complex) :
    vsemirnovGPoly n omega ≠ 0 :=
  (vsemirnovGPoly_monic n omega).ne_zero

lemma vsemirnovGPoly_splits (n : Nat) (omega : Complex) :
    (vsemirnovGPoly n omega).Splits := by
  rw [vsemirnovGPoly]
  exact Polynomial.Splits.prod fun i _ =>
    Polynomial.Splits.X_sub_C (vsemirnovX omega i)

lemma vsemirnovGPoly_natDegree (n : Nat) (omega : Complex) :
    (vsemirnovGPoly n omega).natDegree = n + 1 := by
  rw [vsemirnovGPoly]
  simp

lemma vsemirnovGQuotient_monic (n : Nat) (omega : Complex) (i : Nat) :
    (vsemirnovGQuotient n omega i).Monic := by
  rw [vsemirnovGQuotient]
  exact Polynomial.monic_prod_X_sub_C (fun j => vsemirnovX omega j)
    ((range (n + 1)).erase i)

lemma vsemirnovGQuotient_natDegree
    (n : Nat) (omega : Complex) {i : Nat} (hi : i ∈ range (n + 1)) :
    (vsemirnovGQuotient n omega i).natDegree = n := by
  rw [vsemirnovGQuotient]
  have hcard : ((range (n + 1)).erase i).card = n := by
    rw [card_erase_of_mem hi, card_range]
    omega
  simp [hcard]

lemma vsemirnovGQuotient_coeff_top
    (n : Nat) (omega : Complex) {i : Nat} (hi : i ∈ range (n + 1)) :
    (vsemirnovGQuotient n omega i).coeff n = 1 := by
  have hmonic := vsemirnovGQuotient_monic n omega i
  have hdeg := vsemirnovGQuotient_natDegree n omega hi
  simpa [Polynomial.Monic, Polynomial.leadingCoeff, hdeg] using hmonic

lemma vsemirnovGQuotient_nextCoeff (n : Nat) (omega : Complex) (i : Nat) :
    (vsemirnovGQuotient n omega i).nextCoeff =
      -∑ j ∈ (range (n + 1)).erase i, vsemirnovX omega j := by
  rw [vsemirnovGQuotient]
  exact Polynomial.prod_X_sub_C_nextCoeff (s := (range (n + 1)).erase i)
    (fun j => vsemirnovX omega j)

lemma vsemirnovGQuotient_coeff_pred
    (n : Nat) (omega : Complex) {i : Nat}
    (hn : 0 < n) (hi : i ∈ range (n + 1)) :
    (vsemirnovGQuotient n omega i).coeff (n - 1) =
      -∑ j ∈ (range (n + 1)).erase i, vsemirnovX omega j := by
  rw [← vsemirnovGQuotient_nextCoeff n omega i]
  have hdeg := vsemirnovGQuotient_natDegree n omega hi
  have hpos : 0 < (vsemirnovGQuotient n omega i).natDegree := by
    rw [hdeg]
    exact hn
  rw [Polynomial.nextCoeff_of_natDegree_pos hpos, hdeg]

lemma vsemirnovGQuotient_coeff_pred_eq_x_sub_sum
    (n : Nat) (omega : Complex) {i : Nat}
    (hn : 0 < n) (hi : i ∈ range (n + 1)) :
    (vsemirnovGQuotient n omega i).coeff (n - 1) =
      vsemirnovX omega i - ∑ j ∈ range (n + 1), vsemirnovX omega j := by
  rw [vsemirnovGQuotient_coeff_pred n omega hn hi]
  have hsum := Finset.add_sum_erase (range (n + 1))
    (fun j => vsemirnovX omega j) hi
  linear_combination -hsum

lemma vsemirnovGQuotient_coeff_zero
    (n : Nat) (omega : Complex) (i : Nat) :
    (vsemirnovGQuotient n omega i).coeff 0 =
      ∏ j ∈ (range (n + 1)).erase i, -vsemirnovX omega j := by
  rw [vsemirnovGQuotient, Polynomial.coeff_zero_prod]
  simp

lemma vsemirnovGQuotient_coeff_zero_eq_sign_prod
    (n : Nat) (omega : Complex) {i : Nat} (hi : i ∈ range (n + 1)) :
    (vsemirnovGQuotient n omega i).coeff 0 =
      (-1 : Complex) ^ n * ∏ j ∈ (range (n + 1)).erase i, vsemirnovX omega j := by
  rw [vsemirnovGQuotient_coeff_zero]
  have hcard : ((range (n + 1)).erase i).card = n := by
    rw [card_erase_of_mem hi, card_range]
    omega
  simpa [hcard] using
    (Finset.prod_neg (s := (range (n + 1)).erase i)
      (f := fun j => vsemirnovX omega j))

lemma vsemirnovGQuotient_prod_erase_eq_div
    (n : Nat) (omega : Complex) {i : Nat} (hi : i ∈ range (n + 1))
    (hxi : vsemirnovX omega i ≠ 0) :
    (∏ j ∈ (range (n + 1)).erase i, vsemirnovX omega j) =
      (∏ j ∈ range (n + 1), vsemirnovX omega j) / vsemirnovX omega i := by
  have hmul := Finset.prod_erase_mul (range (n + 1))
    (fun j => vsemirnovX omega j) hi
  calc
    (∏ j ∈ (range (n + 1)).erase i, vsemirnovX omega j) =
        (∏ j ∈ (range (n + 1)).erase i, vsemirnovX omega j) *
          vsemirnovX omega i / vsemirnovX omega i := by
      field_simp [hxi]
    _ = (∏ j ∈ range (n + 1), vsemirnovX omega j) / vsemirnovX omega i := by
      rw [hmul]

lemma vsemirnovGQuotient_coeff_zero_eq_sign_prod_div
    (n : Nat) (omega : Complex) {i : Nat} (hi : i ∈ range (n + 1))
    (hxi : vsemirnovX omega i ≠ 0) :
    (vsemirnovGQuotient n omega i).coeff 0 =
      (-1 : Complex) ^ n *
        ((∏ j ∈ range (n + 1), vsemirnovX omega j) / vsemirnovX omega i) := by
  rw [vsemirnovGQuotient_coeff_zero_eq_sign_prod n omega hi]
  rw [vsemirnovGQuotient_prod_erase_eq_div n omega hi hxi]

lemma vsemirnovGQuotient_coeff_zero_eq_sign_prod_div_of_isPrimitiveRoot
    {p n : Nat} (omega : Complex) (hp0 : p ≠ 0)
    (homega : IsPrimitiveRoot omega p)
    {i : Nat} (hi : i ∈ range (n + 1)) :
    (vsemirnovGQuotient n omega i).coeff 0 =
      (-1 : Complex) ^ n *
        ((∏ j ∈ range (n + 1), vsemirnovX omega j) / vsemirnovX omega i) :=
  vsemirnovGQuotient_coeff_zero_eq_sign_prod_div n omega hi
    (vsemirnovX_ne_zero_of_isPrimitiveRoot omega hp0 homega i)

lemma vsemirnovGQuotient_coeff_zero_eq_neg_prod_div_of_odd
    (n : Nat) (omega : Complex) {i : Nat}
    (hnodd : Odd n) (hi : i ∈ range (n + 1))
    (hxi : vsemirnovX omega i ≠ 0) :
    (vsemirnovGQuotient n omega i).coeff 0 =
      -((∏ j ∈ range (n + 1), vsemirnovX omega j) / vsemirnovX omega i) := by
  rw [vsemirnovGQuotient_coeff_zero_eq_sign_prod_div n omega hi hxi]
  rw [show (-1 : Complex) ^ n = -1 by exact Odd.neg_one_pow hnodd]
  ring

lemma vsemirnovX_eq_vsemirnovA_sq
    {p n : Nat} [Fact p.Prime] (omega : Complex)
    (hp : p = 2 * n + 1) {i : Nat} (hi : i ∈ range (n + 1)) :
    vsemirnovX omega i = vsemirnovA p omega i ^ 2 := by
  rw [vsemirnovX]
  exact (vsemirnovA_sq_eq_even_power omega hp hi).symm

lemma prod_vsemirnovX_range_eq_prod_vsemirnovA_sq
    {p n : Nat} [Fact p.Prime] (omega : Complex)
    (hp : p = 2 * n + 1) :
    (∏ i ∈ range (n + 1), vsemirnovX omega i) =
      ∏ i ∈ range (n + 1), vsemirnovA p omega i ^ 2 := by
  rw [prod_vsemirnovA_sq_range_eq_prod_even_powers omega hp]
  rfl

lemma vsemirnovGQuotient_coeff_pred_eq_a_sq_sub_sum
    {p n : Nat} [Fact p.Prime] (omega : Complex)
    (hp : p = 2 * n + 1) {i : Nat}
    (hn : 0 < n) (hi : i ∈ range (n + 1)) :
    (vsemirnovGQuotient n omega i).coeff (n - 1) =
      vsemirnovA p omega i ^ 2 -
        ∑ j ∈ range (n + 1), vsemirnovA p omega j ^ 2 := by
  rw [vsemirnovGQuotient_coeff_pred_eq_x_sub_sum n omega hn hi]
  rw [vsemirnovX_eq_vsemirnovA_sq omega hp hi]
  congr 1
  exact Finset.sum_congr rfl fun j hj =>
    vsemirnovX_eq_vsemirnovA_sq omega hp hj

lemma vsemirnovGQuotient_coeff_zero_eq_neg_a_sq_prod_div
    {p n : Nat} [Fact p.Prime] (omega : Complex)
    (hp : p = 2 * n + 1) (homega : IsPrimitiveRoot omega p)
    {i : Nat} (hnodd : Odd n) (hi : i ∈ range (n + 1)) :
    (vsemirnovGQuotient n omega i).coeff 0 =
      -((∏ j ∈ range (n + 1), vsemirnovA p omega j ^ 2) /
        (vsemirnovA p omega i ^ 2)) := by
  have hp0 : p ≠ 0 := by
    have hpprime : p.Prime := Fact.out
    exact hpprime.ne_zero
  have hxi : vsemirnovX omega i ≠ 0 :=
    vsemirnovX_ne_zero_of_isPrimitiveRoot omega hp0 homega i
  rw [vsemirnovGQuotient_coeff_zero_eq_neg_prod_div_of_odd n omega hnodd hi hxi]
  rw [prod_vsemirnovX_range_eq_prod_vsemirnovA_sq omega hp]
  rw [vsemirnovX_eq_vsemirnovA_sq omega hp hi]

lemma vsemirnovGPoly_eq_X_sub_C_mul_quotient
    (n : Nat) (omega : Complex) {i : Nat} (hi : i ∈ range (n + 1)) :
    vsemirnovGPoly n omega =
      (Polynomial.X - Polynomial.C (vsemirnovX omega i)) *
        vsemirnovGQuotient n omega i := by
  rw [vsemirnovGPoly, vsemirnovGQuotient]
  exact (Finset.mul_prod_erase (range (n + 1))
    (fun j => Polynomial.X - Polynomial.C (vsemirnovX omega j)) hi).symm

set_option linter.flexible false in
lemma vsemirnovGPoly_derivative_eval_vsemirnovX
    (n : Nat) (omega : Complex) {i : Nat} (hi : i ∈ range (n + 1)) :
    ((vsemirnovGPoly n omega).derivative.eval (vsemirnovX omega i)) =
      ∏ j ∈ (range (n + 1)).erase i,
        (vsemirnovX omega i - vsemirnovX omega j) := by
  rw [vsemirnovGPoly, Polynomial.derivative_prod_finset]
  simp only [Polynomial.eval_finsetSum, Polynomial.derivative_sub,
    Polynomial.derivative_X, Polynomial.derivative_C, sub_zero, mul_one,
    Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
  refine Finset.sum_eq_single i ?_ ?_
  · intro j hj hji
    rw [Finset.prod_eq_zero_iff]
    exact ⟨i, mem_erase.mpr ⟨hji.symm, hi⟩, sub_self _⟩
  · intro hnot
    exact False.elim (hnot hi)

lemma vsemirnovGQuotient_eval_vsemirnovX_eq_derivative
    (n : Nat) (omega : Complex) {i : Nat} (hi : i ∈ range (n + 1)) :
    (vsemirnovGQuotient n omega i).eval (vsemirnovX omega i) =
      (vsemirnovGPoly n omega).derivative.eval (vsemirnovX omega i) := by
  rw [vsemirnovGPoly_derivative_eval_vsemirnovX n omega hi]
  rw [vsemirnovGQuotient]
  simp [Polynomial.eval_prod]

lemma vsemirnovGPoly_derivative_eval_one_eq_hProduct
    (n : Nat) (omega : Complex) :
    (vsemirnovGPoly n omega).derivative.eval 1 =
      ∏ i ∈ range n, (1 - omega ^ (2 * (i + 1))) := by
  have h :=
    vsemirnovGPoly_derivative_eval_vsemirnovX n omega
      (i := 0) (by simp : 0 ∈ range (n + 1))
  rw [vsemirnovX] at h
  simp only [mul_zero, pow_zero] at h
  rw [h]
  rw [← Finset.sdiff_singleton_eq_erase, Finset.range_sdiff_zero]
  rw [Finset.prod_image]
  · rfl
  · intro a _ b _ hsucc
    exact Nat.succ.inj hsucc

set_option linter.flexible false in
lemma vsemirnovGQuotient_eval_vsemirnovX_eq_zero
    (n : Nat) (omega : Complex) {i k : Nat}
    (hk : k ∈ range (n + 1)) (hki : k ≠ i) :
    (vsemirnovGQuotient n omega i).eval (vsemirnovX omega k) = 0 := by
  rw [vsemirnovGQuotient]
  simp only [Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X,
    Polynomial.eval_C]
  rw [Finset.prod_eq_zero_iff]
  exact ⟨k, mem_erase.mpr ⟨hki, hk⟩, sub_self _⟩

lemma vsemirnovGPoly_derivative_eval_vsemirnovX_ne_zero
    {p n : Nat} (omega : Complex)
    (hp : p = 2 * n + 1) (homega : IsPrimitiveRoot omega p)
    {i : Nat} (hi : i ∈ range (n + 1)) :
    ((vsemirnovGPoly n omega).derivative.eval (vsemirnovX omega i)) ≠ 0 := by
  rw [vsemirnovGPoly_derivative_eval_vsemirnovX n omega hi]
  exact Finset.prod_ne_zero_iff.mpr fun j hj => by
    rw [sub_ne_zero]
    intro hEq
    have hj_ne_i : j ≠ i := (mem_erase.mp hj).1
    have hj_mem : j ∈ range (n + 1) := (mem_erase.mp hj).2
    have hji : j = i :=
      vsemirnovX_inj_on_range omega hp homega hj_mem hi hEq.symm
    exact hj_ne_i hji

lemma vsemirnovD_apply
    (n : Nat) (omega : Complex) (i j : Fin (n + 1)) :
    vsemirnovD n omega i j =
      if i = j then
        ((vsemirnovGPoly n omega).derivative.eval (vsemirnovX omega i.val))⁻¹
      else 0 := by
  simp [vsemirnovD, Matrix.diagonal]

lemma vsemirnovD_diag_ne_zero
    {p n : Nat} (omega : Complex)
    (hp : p = 2 * n + 1) (homega : IsPrimitiveRoot omega p)
    (i : Fin (n + 1)) :
    vsemirnovD n omega i i ≠ 0 := by
  have hderiv :
      ((vsemirnovGPoly n omega).derivative.eval (vsemirnovX omega i.val)) ≠ 0 :=
    vsemirnovGPoly_derivative_eval_vsemirnovX_ne_zero omega hp homega
      (mem_range.mpr i.isLt)
  simp [vsemirnovD, hderiv]

lemma vsemirnovD_diag_mul_derivative_eval
    {p n : Nat} (omega : Complex)
    (hp : p = 2 * n + 1) (homega : IsPrimitiveRoot omega p)
    (i : Fin (n + 1)) :
    vsemirnovD n omega i i *
      ((vsemirnovGPoly n omega).derivative.eval (vsemirnovX omega i.val)) = 1 := by
  have hderiv :
      ((vsemirnovGPoly n omega).derivative.eval (vsemirnovX omega i.val)) ≠ 0 :=
    vsemirnovGPoly_derivative_eval_vsemirnovX_ne_zero omega hp homega
      (mem_range.mpr i.isLt)
  simp [vsemirnovD, hderiv]

lemma vsemirnovV_apply_eq_vsemirnovX_pow
    (n : Nat) (omega : Complex) (i j : Fin (n + 1)) :
    vsemirnovV n omega i j = vsemirnovX omega i.val ^ j.val := by
  rw [vsemirnovV, vsemirnovX, pow_mul]

lemma vsemirnovV_isSymm (n : Nat) (omega : Complex) :
    (vsemirnovV n omega).IsSymm := by
  rw [Matrix.IsSymm.ext_iff]
  intro i j
  simp [vsemirnovV, Nat.mul_comm, Nat.mul_left_comm]

lemma vsemirnovV_mulVec_coeff_apply
    (n : Nat) (omega : Complex) (q : Polynomial Complex)
    (hq : q.natDegree ≤ n) (k : Fin (n + 1)) :
    (vsemirnovV n omega).mulVec (fun j : Fin (n + 1) => q.coeff j.val) k =
      q.eval (vsemirnovX omega k.val) := by
  have hq' : q.natDegree < n + 1 := Nat.lt_succ_iff.mpr hq
  calc
    (vsemirnovV n omega).mulVec (fun j : Fin (n + 1) => q.coeff j.val) k =
        ∑ j : Fin (n + 1), vsemirnovX omega k.val ^ j.val * q.coeff j.val := by
      simp [Matrix.mulVec, dotProduct, vsemirnovV_apply_eq_vsemirnovX_pow]
    _ = ∑ j : Fin (n + 1), q.coeff j.val * vsemirnovX omega k.val ^ j.val := by
      exact Finset.sum_congr rfl fun j _ => mul_comm _ _
    _ = ∑ j ∈ range (n + 1), q.coeff j * vsemirnovX omega k.val ^ j := by
      exact Fin.sum_univ_eq_sum_range
        (fun j => q.coeff j * vsemirnovX omega k.val ^ j) (n + 1)
    _ = q.eval (vsemirnovX omega k.val) := by
      exact (Polynomial.eval_eq_sum_range' (p := q) hq'
        (vsemirnovX omega k.val)).symm

lemma vsemirnovV_mulVec_quotient_coeff_apply
    (n : Nat) (omega : Complex) {i : Nat} (hi : i ∈ range (n + 1))
    (k : Fin (n + 1)) :
    (vsemirnovV n omega).mulVec
        (fun j : Fin (n + 1) => (vsemirnovGQuotient n omega i).coeff j.val) k =
      (vsemirnovGQuotient n omega i).eval (vsemirnovX omega k.val) := by
  exact vsemirnovV_mulVec_coeff_apply n omega (vsemirnovGQuotient n omega i)
    (by rw [vsemirnovGQuotient_natDegree n omega hi]) k

lemma vsemirnovV_mulVec_quotient_coeff_diag
    (n : Nat) (omega : Complex) (i : Fin (n + 1)) :
    (vsemirnovV n omega).mulVec
        (fun j : Fin (n + 1) =>
          (vsemirnovGQuotient n omega i.val).coeff j.val) i =
      (vsemirnovGPoly n omega).derivative.eval (vsemirnovX omega i.val) := by
  have hi : i.val ∈ range (n + 1) := mem_range.mpr i.isLt
  rw [vsemirnovV_mulVec_quotient_coeff_apply n omega hi i]
  exact vsemirnovGQuotient_eval_vsemirnovX_eq_derivative n omega hi

lemma vsemirnovV_mulVec_quotient_coeff_offdiag
    (n : Nat) (omega : Complex) (i k : Fin (n + 1)) (hki : k ≠ i) :
    (vsemirnovV n omega).mulVec
        (fun j : Fin (n + 1) =>
          (vsemirnovGQuotient n omega i.val).coeff j.val) k = 0 := by
  have hi : i.val ∈ range (n + 1) := mem_range.mpr i.isLt
  have hk : k.val ∈ range (n + 1) := mem_range.mpr k.isLt
  have hval : k.val ≠ i.val := by
    intro h
    exact hki (Fin.ext h)
  rw [vsemirnovV_mulVec_quotient_coeff_apply n omega hi k]
  exact vsemirnovGQuotient_eval_vsemirnovX_eq_zero n omega hk hval

lemma vsemirnovV_mulVec_lagrangeCoeffVector
    {p n : Nat} (omega : Complex)
    (hp : p = 2 * n + 1) (homega : IsPrimitiveRoot omega p)
    (i : Fin (n + 1)) :
    (vsemirnovV n omega).mulVec (vsemirnovLagrangeCoeffVector n omega i) =
      Pi.single i (1 : Complex) := by
  ext k
  rw [vsemirnovLagrangeCoeffVector]
  rw [Matrix.mulVec_smul]
  simp only [Pi.smul_apply, smul_eq_mul]
  by_cases hki : k = i
  · subst k
    rw [vsemirnovV_mulVec_quotient_coeff_diag n omega i]
    have hderiv :
        ((vsemirnovGPoly n omega).derivative.eval (vsemirnovX omega i.val)) ≠ 0 :=
      vsemirnovGPoly_derivative_eval_vsemirnovX_ne_zero omega hp homega
        (mem_range.mpr i.isLt)
    simp [hderiv]
  · rw [vsemirnovV_mulVec_quotient_coeff_offdiag n omega i k hki]
    simp [hki]

lemma vsemirnovV_mul_lagrangeCoeffMatrix
    {p n : Nat} (omega : Complex)
    (hp : p = 2 * n + 1) (homega : IsPrimitiveRoot omega p) :
    vsemirnovV n omega * vsemirnovLagrangeCoeffMatrix n omega = 1 := by
  ext k i
  have hcol := congrFun
    (vsemirnovV_mulVec_lagrangeCoeffVector omega hp homega i) k
  simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, vsemirnovLagrangeCoeffMatrix,
    Matrix.one_apply, Pi.single_apply, eq_comm]
    using hcol

@[implicit_reducible]
noncomputable def vsemirnovVInvertible
    {p n : Nat} (omega : Complex)
    (hp : p = 2 * n + 1) (homega : IsPrimitiveRoot omega p) :
    Invertible (vsemirnovV n omega) :=
  invertibleOfRightInverse _ _ (vsemirnovV_mul_lagrangeCoeffMatrix omega hp homega)

lemma vsemirnovV_inv_eq_lagrangeCoeffMatrix
    {p n : Nat} (omega : Complex)
    (hp : p = 2 * n + 1) (homega : IsPrimitiveRoot omega p) :
    (vsemirnovV n omega)⁻¹ = vsemirnovLagrangeCoeffMatrix n omega :=
  Matrix.inv_eq_right_inv (vsemirnovV_mul_lagrangeCoeffMatrix omega hp homega)

lemma vsemirnovD_inv_eq_diagonal_derivative
    {p n : Nat} (omega : Complex)
    (hp : p = 2 * n + 1) (homega : IsPrimitiveRoot omega p) :
    (vsemirnovD n omega)⁻¹ =
      Matrix.diagonal
        (fun i : Fin (n + 1) =>
          (vsemirnovGPoly n omega).derivative.eval (vsemirnovX omega i.val)) := by
  exact Matrix.inv_eq_right_inv (by
    rw [vsemirnovD, Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases hij : i = j
    · subst j
      have hderiv :
          ((vsemirnovGPoly n omega).derivative.eval (vsemirnovX omega i.val)) ≠ 0 :=
        vsemirnovGPoly_derivative_eval_vsemirnovX_ne_zero omega hp homega
          (mem_range.mpr i.isLt)
      simp [Matrix.diagonal, hderiv]
    · simp [Matrix.diagonal, hij])

@[implicit_reducible]
noncomputable def vsemirnovDInvertible
    {p n : Nat} (omega : Complex)
    (hp : p = 2 * n + 1) (homega : IsPrimitiveRoot omega p) :
    Invertible (vsemirnovD n omega) := by
  let v : Fin (n + 1) → Complex :=
    fun i => ((vsemirnovGPoly n omega).derivative.eval (vsemirnovX omega i.val))⁻¹
  have hv : ∀ i, v i ≠ 0 := by
    intro i
    exact inv_ne_zero
      (vsemirnovGPoly_derivative_eval_vsemirnovX_ne_zero omega hp homega
        (mem_range.mpr i.isLt))
  letI : Invertible v :=
    { invOf := fun i => (v i)⁻¹
      invOf_mul_self := by
        funext i
        exact inv_mul_cancel₀ (hv i)
      mul_invOf_self := by
        funext i
        exact mul_inv_cancel₀ (hv i) }
  simpa [v, vsemirnovD] using Matrix.diagonalInvertible v

lemma vsemirnovD_inv_mul_vsemirnovV_inv_apply
    {p n : Nat} (omega : Complex)
    (hp : p = 2 * n + 1) (homega : IsPrimitiveRoot omega p)
    (i j : Fin (n + 1)) :
    ((vsemirnovD n omega)⁻¹ * (vsemirnovV n omega)⁻¹) i j =
      (vsemirnovGQuotient n omega i.val).coeff j.val := by
  have hD := vsemirnovD_inv_eq_diagonal_derivative omega hp homega
  have hVinv := vsemirnovV_inv_eq_lagrangeCoeffMatrix omega hp homega
  have hVsymm :
      ((vsemirnovV n omega)⁻¹) i j = ((vsemirnovV n omega)⁻¹) j i := by
    exact ((vsemirnovV_isSymm n omega).inv.apply i j).symm
  rw [hD, Matrix.diagonal_mul, hVsymm, hVinv]
  have hderiv :
      ((vsemirnovGPoly n omega).derivative.eval (vsemirnovX omega i.val)) ≠ 0 :=
    vsemirnovGPoly_derivative_eval_vsemirnovX_ne_zero omega hp homega
      (mem_range.mpr i.isLt)
  simp [vsemirnovLagrangeCoeffMatrix, vsemirnovLagrangeCoeffVector, hderiv]

lemma vsemirnovD_inv_mul_vsemirnovV_inv_mulVec_single
    {p n : Nat} (omega : Complex)
    (hp : p = 2 * n + 1) (homega : IsPrimitiveRoot omega p)
    (j : Fin (n + 1)) :
    ((vsemirnovD n omega)⁻¹ * (vsemirnovV n omega)⁻¹).mulVec
        (Pi.single j (1 : Complex)) =
      vsemirnovCoeffVector n omega j.val := by
  ext i
  rw [Matrix.mulVec_single_one]
  simp [Matrix.col, vsemirnovCoeffVector,
    vsemirnovD_inv_mul_vsemirnovV_inv_apply omega hp homega i j]

lemma vsemirnovV_inv_transpose
    (n : Nat) (omega : Complex) :
    (vsemirnovV n omega)⁻¹.transpose = (vsemirnovV n omega)⁻¹ := by
  rw [Matrix.transpose_nonsing_inv, (vsemirnovV_isSymm n omega).eq]

lemma vsemirnovD_inv_transpose
    (n : Nat) (omega : Complex) :
    (vsemirnovD n omega)⁻¹.transpose = (vsemirnovD n omega)⁻¹ := by
  rw [Matrix.transpose_nonsing_inv]
  simp [vsemirnovD,
    (Matrix.isSymm_diagonal
      (fun i : Fin (n + 1) =>
        ((vsemirnovGPoly n omega).derivative.eval (vsemirnovX omega i.val))⁻¹)).eq]

lemma vsemirnovD_inv_mul_vsemirnovV_inv_transpose
    (n : Nat) (omega : Complex) :
    ((vsemirnovD n omega)⁻¹ * (vsemirnovV n omega)⁻¹).transpose =
      (vsemirnovV n omega)⁻¹ * (vsemirnovD n omega)⁻¹ := by
  rw [Matrix.transpose_mul, vsemirnovD_inv_transpose n omega,
    vsemirnovV_inv_transpose n omega]

lemma vsemirnovGMatrix_mulVec_apply
    (p n : Nat) [Fact p.Prime] (omega : Complex)
    (v : Fin (n + 1) → Complex) (i : Fin (n + 1)) :
    (vsemirnovGMatrix p n omega).mulVec v i =
      vsemirnovA p omega i.val * v i := by
  simpa [vsemirnovGMatrix] using
    Matrix.mulVec_diagonal (fun i : Fin (n + 1) => vsemirnovA p omega i.val) v i

set_option linter.flexible false in
lemma vsemirnovGMatrix_mulVec_coeff_top
    {p n : Nat} [Fact p.Prime] (omega : Complex) :
    (vsemirnovGMatrix p n omega).mulVec (vsemirnovCoeffVector n omega n) =
      vsemirnovAPowerVector p n omega 1 := by
  ext i
  rw [vsemirnovGMatrix_mulVec_apply]
  have hi : i.val ∈ range (n + 1) := mem_range.mpr i.isLt
  simp [vsemirnovCoeffVector, vsemirnovAPowerVector]
  rw [vsemirnovGQuotient_coeff_top n omega hi]
  ring

set_option linter.flexible false in
lemma vsemirnovGMatrix_mulVec_coeff_pred
    {p n : Nat} [Fact p.Prime] (omega : Complex)
    (hp : p = 2 * n + 1) (hn : 0 < n) :
    (vsemirnovGMatrix p n omega).mulVec (vsemirnovCoeffVector n omega (n - 1)) =
      fun i : Fin (n + 1) =>
        vsemirnovA p omega i.val ^ 3 -
          (∑ j ∈ range (n + 1), vsemirnovA p omega j ^ 2) *
            vsemirnovA p omega i.val := by
  ext i
  rw [vsemirnovGMatrix_mulVec_apply]
  have hi : i.val ∈ range (n + 1) := mem_range.mpr i.isLt
  simp [vsemirnovCoeffVector]
  rw [vsemirnovGQuotient_coeff_pred_eq_a_sq_sub_sum omega hp hn hi]
  ring

set_option linter.flexible false in
lemma vsemirnovGMatrix_mulVec_coeff_zero
    {p n : Nat} [Fact p.Prime] (omega : Complex)
    (hp : p = 2 * n + 1) (homega : IsPrimitiveRoot omega p)
    (hnodd : Odd n) :
    (vsemirnovGMatrix p n omega).mulVec (vsemirnovCoeffVector n omega 0) =
      fun i : Fin (n + 1) =>
        -((∏ j ∈ range (n + 1), vsemirnovA p omega j ^ 2) *
          (vsemirnovA p omega i.val)⁻¹) := by
  ext i
  rw [vsemirnovGMatrix_mulVec_apply]
  have hi : i.val ∈ range (n + 1) := mem_range.mpr i.isLt
  have hA : vsemirnovA p omega i.val ≠ 0 :=
    vsemirnovA_ne_zero_of_mem_range omega hp homega hi
  simp [vsemirnovCoeffVector]
  rw [vsemirnovGQuotient_coeff_zero_eq_neg_a_sq_prod_div omega hp homega hnodd hi]
  field_simp [hA]

lemma vsemirnovGMatrix_mulVec_D_inv_V_inv_single_top
    {p n : Nat} [Fact p.Prime] (omega : Complex)
    (hp : p = 2 * n + 1) (homega : IsPrimitiveRoot omega p) :
    (vsemirnovGMatrix p n omega).mulVec
        (((vsemirnovD n omega)⁻¹ * (vsemirnovV n omega)⁻¹).mulVec
          (Pi.single (Fin.last n) (1 : Complex))) =
      vsemirnovAPowerVector p n omega 1 := by
  rw [vsemirnovD_inv_mul_vsemirnovV_inv_mulVec_single omega hp homega (Fin.last n)]
  simpa using vsemirnovGMatrix_mulVec_coeff_top (p := p) (n := n) omega

lemma vsemirnovGMatrix_mulVec_D_inv_V_inv_single_pred
    {p n : Nat} [Fact p.Prime] (omega : Complex)
    (hp : p = 2 * n + 1) (homega : IsPrimitiveRoot omega p) (hn : 0 < n) :
    (vsemirnovGMatrix p n omega).mulVec
        (((vsemirnovD n omega)⁻¹ * (vsemirnovV n omega)⁻¹).mulVec
          (Pi.single (⟨n - 1, by omega⟩ : Fin (n + 1)) (1 : Complex))) =
      fun i : Fin (n + 1) =>
        vsemirnovA p omega i.val ^ 3 -
          (∑ j ∈ range (n + 1), vsemirnovA p omega j ^ 2) *
            vsemirnovA p omega i.val := by
  rw [vsemirnovD_inv_mul_vsemirnovV_inv_mulVec_single omega hp homega
    (⟨n - 1, by omega⟩ : Fin (n + 1))]
  simpa using vsemirnovGMatrix_mulVec_coeff_pred (p := p) (n := n) omega hp hn

lemma vsemirnovGMatrix_mulVec_D_inv_V_inv_single_pred_vector
    {p n : Nat} [Fact p.Prime] (omega : Complex)
    (hp : p = 2 * n + 1) (homega : IsPrimitiveRoot omega p) (hn : 0 < n) :
    (vsemirnovGMatrix p n omega).mulVec
        (((vsemirnovD n omega)⁻¹ * (vsemirnovV n omega)⁻¹).mulVec
          (Pi.single (⟨n - 1, by omega⟩ : Fin (n + 1)) (1 : Complex))) =
      vsemirnovAPowerVector p n omega 3 -
        (∑ j ∈ range (n + 1), vsemirnovA p omega j ^ 2) •
          vsemirnovAPowerVector p n omega 1 := by
  rw [vsemirnovGMatrix_mulVec_D_inv_V_inv_single_pred omega hp homega hn]
  ext i
  simp [vsemirnovAPowerVector, smul_eq_mul]

lemma vsemirnovGMatrix_mulVec_D_inv_V_inv_single_zero
    {p n : Nat} [Fact p.Prime] (omega : Complex)
    (hp : p = 2 * n + 1) (homega : IsPrimitiveRoot omega p)
    (hnodd : Odd n) :
    (vsemirnovGMatrix p n omega).mulVec
        (((vsemirnovD n omega)⁻¹ * (vsemirnovV n omega)⁻¹).mulVec
          (Pi.single 0 (1 : Complex))) =
      fun i : Fin (n + 1) =>
        -((∏ j ∈ range (n + 1), vsemirnovA p omega j ^ 2) *
          (vsemirnovA p omega i.val)⁻¹) := by
  rw [vsemirnovD_inv_mul_vsemirnovV_inv_mulVec_single omega hp homega 0]
  simpa using vsemirnovGMatrix_mulVec_coeff_zero (p := p) (n := n) omega hp homega hnodd

lemma vsemirnovGMatrix_mulVec_D_inv_V_inv_single_zero_prod_sq
    {p n : Nat} [Fact p.Prime] (omega : Complex)
    (hp : p = 2 * n + 1) (homega : IsPrimitiveRoot omega p)
    (hnodd : Odd n) :
    (vsemirnovGMatrix p n omega).mulVec
        (((vsemirnovD n omega)⁻¹ * (vsemirnovV n omega)⁻¹).mulVec
          (Pi.single 0 (1 : Complex))) =
      fun i : Fin (n + 1) =>
        -(((∏ j ∈ range (n + 1), vsemirnovA p omega j) ^ 2) *
          (vsemirnovA p omega i.val)⁻¹) := by
  rw [vsemirnovGMatrix_mulVec_D_inv_V_inv_single_zero omega hp homega hnodd]
  ext i
  rw [Finset.prod_pow]

lemma vsemirnovGMatrix_mulVec_D_inv_V_inv_single_zero_delta
    {p n : Nat} [Fact p.Prime] (omega : Complex)
    (hp : p = 2 * n + 1) (homega : IsPrimitiveRoot omega p)
    (hnodd : Odd n) (Delta : Complex)
    (hDelta : Delta = ∏ j ∈ range (n + 1), vsemirnovA p omega j) :
    (vsemirnovGMatrix p n omega).mulVec
        (((vsemirnovD n omega)⁻¹ * (vsemirnovV n omega)⁻¹).mulVec
          (Pi.single 0 (1 : Complex))) =
      fun i : Fin (n + 1) =>
        -((Delta ^ 2) * (vsemirnovA p omega i.val)⁻¹) := by
  rw [hDelta]
  exact vsemirnovGMatrix_mulVec_D_inv_V_inv_single_zero_prod_sq
    omega hp homega hnodd

lemma vsemirnovGMatrix_mulVec_D_inv_V_inv_single_zero_delta_inv_vector
    {p n : Nat} [Fact p.Prime] (omega : Complex)
    (hp : p = 2 * n + 1) (homega : IsPrimitiveRoot omega p)
    (hnodd : Odd n) (Delta : Complex)
    (hDelta : Delta = ∏ j ∈ range (n + 1), vsemirnovA p omega j) :
    (vsemirnovGMatrix p n omega).mulVec
        (((vsemirnovD n omega)⁻¹ * (vsemirnovV n omega)⁻¹).mulVec
          (Pi.single 0 (1 : Complex))) =
      (-(Delta ^ 2)) • vsemirnovAInvVector p n omega := by
  rw [vsemirnovGMatrix_mulVec_D_inv_V_inv_single_zero_delta
    omega hp homega hnodd Delta hDelta]
  ext i
  simp [vsemirnovAInvVector, smul_eq_mul]

lemma vsemirnovGMatrix_mulVec_D_inv_V_inv_single_zero_delta_vector
    {p n : Nat} [Fact p.Prime] (omega : Complex)
    (hp : p = 2 * n + 1) (homega : IsPrimitiveRoot omega p)
    (hnodd : Odd n) (Delta : Complex)
    (hDelta : Delta = ∏ j ∈ range (n + 1), vsemirnovA p omega j) :
    (vsemirnovGMatrix p n omega).mulVec
        (((vsemirnovD n omega)⁻¹ * (vsemirnovV n omega)⁻¹).mulVec
          (Pi.single 0 (1 : Complex))) =
      (-(Delta ^ 2)) •
        schurInvPowerVector (fun k : Fin (n + 1) => vsemirnovA p omega k.val) := by
  rw [vsemirnovGMatrix_mulVec_D_inv_V_inv_single_zero_delta_inv_vector
    omega hp homega hnodd Delta hDelta]
  rw [vsemirnovAInvVector_eq_schurInvPowerVector]

lemma vsemirnovGMatrix_mulVec_D_inv_V_inv_one
    {p n : Nat} [Fact p.Prime] (omega : Complex)
    (hp : p = 2 * n + 1) (homega : IsPrimitiveRoot omega p) :
    (vsemirnovGMatrix p n omega).mulVec
        (((vsemirnovD n omega)⁻¹ * (vsemirnovV n omega)⁻¹).mulVec
          (fun _ : Fin (n + 1) => (1 : Complex))) =
      ((vsemirnovGPoly n omega).derivative.eval 1) •
        Pi.single (0 : Fin (n + 1)) (1 : Complex) := by
  ext i
  rw [vsemirnovGMatrix_mulVec_apply]
  have hR : (((vsemirnovD n omega)⁻¹ * (vsemirnovV n omega)⁻¹).mulVec
          (fun _ : Fin (n + 1) => (1 : Complex))) i =
      (vsemirnovGQuotient n omega i.val).eval 1 := by
    rw [show (((vsemirnovD n omega)⁻¹ * (vsemirnovV n omega)⁻¹).mulVec
          (fun _ : Fin (n + 1) => (1 : Complex))) i =
        ∑ j : Fin (n + 1), (vsemirnovGQuotient n omega i.val).coeff j.val by
      simp [Matrix.mulVec, dotProduct,
        vsemirnovD_inv_mul_vsemirnovV_inv_apply omega hp homega i]]
    have hdeg := vsemirnovGQuotient_natDegree n omega (mem_range.mpr i.isLt)
    have hdeg' : (vsemirnovGQuotient n omega i.val).natDegree < n + 1 := by
      rw [hdeg]
      exact Nat.lt_succ_self n
    rw [show (∑ j : Fin (n + 1), (vsemirnovGQuotient n omega i.val).coeff j.val) =
        ∑ j ∈ range (n + 1), (vsemirnovGQuotient n omega i.val).coeff j *
          (1 : Complex) ^ j by
      rw [Fin.sum_univ_eq_sum_range]
      simp]
    exact (Polynomial.eval_eq_sum_range'
      (p := vsemirnovGQuotient n omega i.val) hdeg' (1 : Complex)).symm
  rw [hR]
  by_cases hi0 : i = 0
  · subst i
    have hEval : (vsemirnovGQuotient n omega 0).eval 1 =
        ((vsemirnovGPoly n omega).derivative.eval 1) := by
      simpa [vsemirnovX] using
        vsemirnovGQuotient_eval_vsemirnovX_eq_derivative n omega
          (show 0 ∈ range (n + 1) by simp)
    simp [hEval, vsemirnovA]
  · have hEval : (vsemirnovGQuotient n omega i.val).eval 1 = 0 := by
      have h0val : vsemirnovX omega 0 = 1 := by simp [vsemirnovX]
      have hne : 0 ≠ i.val := by
        intro h
        exact hi0 (Fin.ext h.symm)
      simpa [h0val] using
        vsemirnovGQuotient_eval_vsemirnovX_eq_zero n omega
          (show 0 ∈ range (n + 1) by simp) hne
    simp [Pi.single_eq_of_ne hi0, hEval]

def vsemirnovUDenom (p : Nat) [Fact p.Prime] (omega : Complex)
    (i j : Nat) : Complex :=
  omega⁻¹ ^ (i + j) - legendreComplex p i * legendreComplex p j

def vsemirnovUNumer (p : Nat) [Fact p.Prime] (omega : Complex)
    (i j : Nat) : Complex :=
  legendreComplex p i * omega⁻¹ ^ (j + 2 * i) -
    legendreComplex p j * omega⁻¹ ^ (2 * j + i)

def vsemirnovU (p n : Nat) [Fact p.Prime] (omega : Complex) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) Complex :=
  fun i j => vsemirnovUNumer p omega i.val j.val /
    vsemirnovUDenom p omega i.val j.val

def vsemirnovKFromU (p n : Nat) [Fact p.Prime] (omega : Complex) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) Complex :=
  vsemirnovGMatrix p n omega * vsemirnovU p n omega * vsemirnovGMatrix p n omega

lemma vsemirnovKFromU_apply
    (p n : Nat) [Fact p.Prime] (omega : Complex) (i j : Fin (n + 1)) :
    vsemirnovKFromU p n omega i j =
      vsemirnovA p omega i.val * vsemirnovU p n omega i j *
        vsemirnovA p omega j.val := by
  rw [vsemirnovKFromU, Matrix.mul_assoc]
  simp [vsemirnovGMatrix, vsemirnovU]
  ring

set_option linter.flexible false in
lemma vsemirnovKFromU_zero_left
    {p n : Nat} [Fact p.Prime] (omega : Complex)
    (hp : p = 2 * n + 1) (homega : IsPrimitiveRoot omega p)
    (j : Fin (n + 1)) (hj0 : j.val ≠ 0) :
    vsemirnovKFromU p n omega ⟨0, by omega⟩ j = -1 := by
  have hpprime : p.Prime := Fact.out
  have homega_ne : omega ≠ 0 := homega.ne_zero hpprime.ne_zero
  have hj_mem : j.val ∈ range (n + 1) := mem_range.mpr j.isLt
  have hj_pos : 0 < j.val := Nat.pos_of_ne_zero hj0
  have hleg :
      legendreComplex p j.val * legendreComplex p j.val = 1 :=
    legendreComplex_mul_self_eq_one_of_mem_range_pos hp hj_mem hj_pos
  have hden : omega⁻¹ ^ j.val ≠ 0 := pow_ne_zero j.val (inv_ne_zero homega_ne)
  have hj_fin_ne : j ≠ 0 := by
    intro h
    exact hj0 (by simp [h])
  rw [vsemirnovKFromU_apply]
  simp [vsemirnovU, vsemirnovUNumer, vsemirnovUDenom, vsemirnovA,
    legendreComplex_zero, hj_fin_ne]
  field_simp [hden]
  simp [pow_two]
  rw [hleg]
  have hpow : omega ^ j.val * omega ^ j.val = omega ^ (2 * j.val) := by
    rw [← pow_two, ← pow_mul]
    congr 1
    omega
  rw [hpow]
  field_simp [pow_ne_zero (2 * j.val) homega_ne]

set_option linter.flexible false in
lemma vsemirnovKFromU_zero_right
    {p n : Nat} [Fact p.Prime] (omega : Complex)
    (hp : p = 2 * n + 1) (homega : IsPrimitiveRoot omega p)
    (i : Fin (n + 1)) (hi0 : i.val ≠ 0) :
    vsemirnovKFromU p n omega i ⟨0, by omega⟩ = 1 := by
  have hpprime : p.Prime := Fact.out
  have homega_ne : omega ≠ 0 := homega.ne_zero hpprime.ne_zero
  have hi_mem : i.val ∈ range (n + 1) := mem_range.mpr i.isLt
  have hi_pos : 0 < i.val := Nat.pos_of_ne_zero hi0
  have hleg :
      legendreComplex p i.val * legendreComplex p i.val = 1 :=
    legendreComplex_mul_self_eq_one_of_mem_range_pos hp hi_mem hi_pos
  have hden : omega⁻¹ ^ i.val ≠ 0 := pow_ne_zero i.val (inv_ne_zero homega_ne)
  have hi_fin_ne : i ≠ 0 := by
    intro h
    exact hi0 (by simp [h])
  rw [vsemirnovKFromU_apply]
  simp [vsemirnovU, vsemirnovUNumer, vsemirnovUDenom, vsemirnovA,
    legendreComplex_zero, hi_fin_ne]
  field_simp [hden]
  simp [pow_two]
  rw [hleg]
  have hpow : omega ^ i.val * omega ^ i.val = omega ^ (2 * i.val) := by
    rw [← pow_two, ← pow_mul]
    congr 1
    omega
  rw [hpow]
  field_simp [pow_ne_zero (2 * i.val) homega_ne]

lemma vsemirnovUDenom_ne_zero
    {p n : Nat} [Fact p.Prime] (omega : Complex)
    (hp : p = 2 * n + 1) (homega : IsPrimitiveRoot omega p)
    {i j : Nat} (hi : i ∈ range (n + 1)) (hj : j ∈ range (n + 1)) :
    vsemirnovUDenom p omega i j ≠ 0 := by
  have hpprime : p.Prime := Fact.out
  have homega_ne : omega ≠ 0 := homega.ne_zero hpprime.ne_zero
  by_cases hi0 : i = 0
  · simpa [vsemirnovUDenom, hi0, legendreComplex_zero] using
      pow_ne_zero j (inv_ne_zero homega_ne)
  by_cases hj0 : j = 0
  · simpa [vsemirnovUDenom, hj0, legendreComplex_zero, Nat.add_comm] using
      pow_ne_zero i (inv_ne_zero homega_ne)
  have hi_pos : 0 < i := Nat.pos_of_ne_zero hi0
  have hj_pos : 0 < j := Nat.pos_of_ne_zero hj0
  intro hzero
  have hden :
      omega⁻¹ ^ (i + j) = legendreComplex p i * legendreComplex p j := by
    exact sub_eq_zero.mp hzero
  have hprod_aux :
      (legendreComplex p i * legendreComplex p j) * omega ^ (i + j) = 1 := by
    rw [← hden]
    rw [← mul_pow, inv_mul_cancel₀ homega_ne, one_pow]
  have hprod : vsemirnovA p omega i * vsemirnovA p omega j = 1 := by
    calc
      vsemirnovA p omega i * vsemirnovA p omega j =
          (legendreComplex p i * omega ^ i) * (legendreComplex p j * omega ^ j) := by
        simp [vsemirnovA, hi0, hj0]
      _ =
          (legendreComplex p i * legendreComplex p j) * (omega ^ i * omega ^ j) := by
        ring
      _ =
          (legendreComplex p i * legendreComplex p j) * omega ^ (i + j) := by
        rw [← pow_add]
      _ = 1 := hprod_aux
  exact vsemirnovA_mul_ne_one_of_pos omega hp homega hi hj hi_pos hj_pos hprod

set_option linter.flexible false in
lemma vsemirnovKFromU_pos_pos
    {p n : Nat} [Fact p.Prime] (omega : Complex)
    (hp : p = 2 * n + 1) (homega : IsPrimitiveRoot omega p)
    (i j : Fin (n + 1)) (hi0 : i.val ≠ 0) (hj0 : j.val ≠ 0) :
    vsemirnovKFromU p n omega i j =
      (vsemirnovA p omega j.val - vsemirnovA p omega i.val) /
        (1 - vsemirnovA p omega i.val * vsemirnovA p omega j.val) := by
  have hpprime : p.Prime := Fact.out
  have homega_ne : omega ≠ 0 := homega.ne_zero hpprime.ne_zero
  have hi_mem : i.val ∈ range (n + 1) := mem_range.mpr i.isLt
  have hj_mem : j.val ∈ range (n + 1) := mem_range.mpr j.isLt
  have hi_pos : 0 < i.val := Nat.pos_of_ne_zero hi0
  have hj_pos : 0 < j.val := Nat.pos_of_ne_zero hj0
  have hleg_i :
      legendreComplex p i.val * legendreComplex p i.val = 1 :=
    legendreComplex_mul_self_eq_one_of_mem_range_pos hp hi_mem hi_pos
  have hleg_j :
      legendreComplex p j.val * legendreComplex p j.val = 1 :=
    legendreComplex_mul_self_eq_one_of_mem_range_pos hp hj_mem hj_pos
  have hleg_i_pow : legendreComplex p i.val ^ 2 = 1 := by
    simpa [pow_two] using hleg_i
  have hleg_j_pow : legendreComplex p j.val ^ 2 = 1 := by
    simpa [pow_two] using hleg_j
  have hdenU :
      vsemirnovUDenom p omega i.val j.val ≠ 0 :=
    vsemirnovUDenom_ne_zero omega hp homega hi_mem hj_mem
  have hdenSchur :
      1 - vsemirnovA p omega i.val * vsemirnovA p omega j.val ≠ 0 := by
    intro hzero
    have hprod : vsemirnovA p omega i.val * vsemirnovA p omega j.val = 1 := by
      exact (sub_eq_zero.mp hzero).symm
    exact vsemirnovA_mul_ne_one_of_pos omega hp homega hi_mem hj_mem
      hi_pos hj_pos hprod
  rw [vsemirnovKFromU_apply]
  simp [vsemirnovU, vsemirnovUNumer, vsemirnovUDenom, vsemirnovA, hi0, hj0]
  field_simp [hdenU, hdenSchur, homega_ne]
  ring_nf
  rw [hleg_i_pow, hleg_j_pow]
  ring_nf

lemma vsemirnovKFromU_eq_vsemirnovSchurMatrix
    {p n : Nat} [Fact p.Prime] (omega : Complex)
    (hp : p = 2 * n + 1) (homega : IsPrimitiveRoot omega p) :
    vsemirnovKFromU p n omega = vsemirnovSchurMatrix p n omega := by
  ext i j
  by_cases hi0 : i.val = 0
  · have hi : i = (⟨0, by omega⟩ : Fin (n + 1)) := Fin.ext hi0
    rw [hi]
    by_cases hj0 : j.val = 0
    · have hj : j = (⟨0, by omega⟩ : Fin (n + 1)) := Fin.ext hj0
      rw [hj]
      rw [vsemirnovSchurMatrix_diag]
      rw [vsemirnovKFromU_apply]
      simp [vsemirnovU, vsemirnovUNumer, vsemirnovUDenom, vsemirnovA,
        legendreComplex_zero]
    · rw [vsemirnovKFromU_zero_left omega hp homega j hj0,
        vsemirnovSchurMatrix_zero_left omega hp homega j hj0]
  · by_cases hj0 : j.val = 0
    · have hj : j = (⟨0, by omega⟩ : Fin (n + 1)) := Fin.ext hj0
      rw [hj]
      rw [vsemirnovKFromU_zero_right omega hp homega i hi0,
        vsemirnovSchurMatrix_zero_right omega hp homega i hi0]
    · rw [vsemirnovKFromU_pos_pos omega hp homega i j hi0 hj0,
        vsemirnovSchurMatrix_apply]

lemma vsemirnovSchurMatrix_det_eq_G_mul_U_mul_G
    {p n : Nat} [Fact p.Prime] (omega : Complex)
    (hp : p = 2 * n + 1) (homega : IsPrimitiveRoot omega p) :
    (vsemirnovSchurMatrix p n omega).det =
      (vsemirnovGMatrix p n omega).det *
        (vsemirnovU p n omega).det *
        (vsemirnovGMatrix p n omega).det := by
  have hK :
      vsemirnovSchurMatrix p n omega =
        vsemirnovGMatrix p n omega *
          vsemirnovU p n omega *
          vsemirnovGMatrix p n omega := by
    simpa [vsemirnovKFromU] using
      (vsemirnovKFromU_eq_vsemirnovSchurMatrix omega hp homega).symm
  exact matrix_det_eq_of_eq_mul_mul
    (vsemirnovGMatrix p n omega) (vsemirnovU p n omega)
    (vsemirnovSchurMatrix p n omega) hK

lemma vsemirnovU_det_eq_schurMatrix_det_div_G_det_sq
    {p n : Nat} [Fact p.Prime] (omega : Complex)
    (hp : p = 2 * n + 1) (homega : IsPrimitiveRoot omega p) :
    (vsemirnovU p n omega).det =
      (vsemirnovSchurMatrix p n omega).det /
        (vsemirnovGMatrix p n omega).det ^ 2 := by
  letI : Invertible (vsemirnovGMatrix p n omega) :=
    vsemirnovGMatrixInvertible omega hp homega
  have hK :
      vsemirnovSchurMatrix p n omega =
        vsemirnovGMatrix p n omega *
          vsemirnovU p n omega *
          vsemirnovGMatrix p n omega := by
    simpa [vsemirnovKFromU] using
      (vsemirnovKFromU_eq_vsemirnovSchurMatrix omega hp homega).symm
  exact matrix_middle_det_eq_det_div_sq_of_eq_mul_mul
    (vsemirnovGMatrix p n omega) (vsemirnovU p n omega)
    (vsemirnovSchurMatrix p n omega) hK

lemma vsemirnovSchurMatrix_det_isUnit_of_vdu_factorization
    {p n : Nat} [Fact p.Prime] (omega lambda : Complex)
    (C : Matrix (Fin (n + 1)) (Fin (n + 1)) Complex)
    (hp : p = 2 * n + 1) (homega : IsPrimitiveRoot omega p)
    (hCdet : C.det = 1)
    (hC :
      C = lambda •
        (vsemirnovV n omega * vsemirnovD n omega *
          vsemirnovU p n omega * vsemirnovD n omega * vsemirnovV n omega)) :
    IsUnit (vsemirnovSchurMatrix p n omega).det := by
  have hUdet : IsUnit (vsemirnovU p n omega).det :=
    matrix_middle_det_isUnit_of_det_scalar_mul_vdu_factorization lambda C
      (vsemirnovV n omega) (vsemirnovD n omega)
      (vsemirnovU p n omega) hCdet hC
  letI : Invertible (vsemirnovGMatrix p n omega) :=
    vsemirnovGMatrixInvertible omega hp homega
  have hK : vsemirnovSchurMatrix p n omega =
      vsemirnovGMatrix p n omega *
        vsemirnovU p n omega *
        vsemirnovGMatrix p n omega := by
    simpa [vsemirnovKFromU] using
      (vsemirnovKFromU_eq_vsemirnovSchurMatrix omega hp homega).symm
  exact matrix_conjugate_det_isUnit_of_eq_mul_mul
    (vsemirnovGMatrix p n omega) (vsemirnovU p n omega)
    (vsemirnovSchurMatrix p n omega) hUdet hK

lemma vsemirnov_det_eq_of_vdu_factorization
    {p n : Nat} [Fact p.Prime] (omega lambda : Complex)
    (C : Matrix (Fin (n + 1)) (Fin (n + 1)) Complex)
    (hC :
      C = lambda •
        (vsemirnovV n omega * vsemirnovD n omega *
          vsemirnovU p n omega * vsemirnovD n omega * vsemirnovV n omega)) :
    C.det =
      lambda ^ (n + 1) *
        (vsemirnovV n omega).det *
        (vsemirnovD n omega).det *
        (vsemirnovU p n omega).det *
        (vsemirnovD n omega).det *
        (vsemirnovV n omega).det := by
  simpa using
    matrix_det_eq_of_scalar_mul_vdu_factorization lambda C
      (vsemirnovV n omega) (vsemirnovD n omega)
      (vsemirnovU p n omega) hC

lemma vsemirnov_det_eq_one_of_vdu_factorization
    {p n : Nat} [Fact p.Prime] (omega lambda : Complex)
    (C : Matrix (Fin (n + 1)) (Fin (n + 1)) Complex)
    (hC :
      C = lambda •
        (vsemirnovV n omega * vsemirnovD n omega *
          vsemirnovU p n omega * vsemirnovD n omega * vsemirnovV n omega))
    (hdet :
      lambda ^ (n + 1) *
        (vsemirnovV n omega).det *
        (vsemirnovD n omega).det *
        (vsemirnovU p n omega).det *
        (vsemirnovD n omega).det *
        (vsemirnovV n omega).det = 1) :
    C.det = 1 := by
  rw [vsemirnov_det_eq_of_vdu_factorization omega lambda C hC]
  exact hdet

lemma vsemirnov_det_eq_expanded_of_vdu_factorization
    {p n : Nat} [Fact p.Prime] (omega lambda : Complex)
    (C : Matrix (Fin (n + 1)) (Fin (n + 1)) Complex)
    (hC :
      C = lambda •
        (vsemirnovV n omega * vsemirnovD n omega *
          vsemirnovU p n omega * vsemirnovD n omega * vsemirnovV n omega)) :
    C.det =
      lambda ^ (n + 1) *
        (∏ i : Fin (n + 1), ∏ j ∈ Ioi i,
          (vsemirnovX omega j.val - vsemirnovX omega i.val)) *
        (∏ i : Fin (n + 1),
          ((vsemirnovGPoly n omega).derivative.eval (vsemirnovX omega i.val))⁻¹) *
        (vsemirnovU p n omega).det *
        (∏ i : Fin (n + 1),
          ((vsemirnovGPoly n omega).derivative.eval (vsemirnovX omega i.val))⁻¹) *
        (∏ i : Fin (n + 1), ∏ j ∈ Ioi i,
          (vsemirnovX omega j.val - vsemirnovX omega i.val)) := by
  rw [vsemirnov_det_eq_of_vdu_factorization omega lambda C hC]
  rw [vsemirnovV_det_eq_prod_sub, vsemirnovD_det_eq_prod_inv_derivative]

lemma vsemirnov_det_eq_one_of_vdu_factorization_expanded
    {p n : Nat} [Fact p.Prime] (omega lambda : Complex)
    (C : Matrix (Fin (n + 1)) (Fin (n + 1)) Complex)
    (hC :
      C = lambda •
        (vsemirnovV n omega * vsemirnovD n omega *
          vsemirnovU p n omega * vsemirnovD n omega * vsemirnovV n omega))
    (hdet :
      lambda ^ (n + 1) *
        (∏ i : Fin (n + 1), ∏ j ∈ Ioi i,
          (vsemirnovX omega j.val - vsemirnovX omega i.val)) *
        (∏ i : Fin (n + 1),
          ((vsemirnovGPoly n omega).derivative.eval (vsemirnovX omega i.val))⁻¹) *
        (vsemirnovU p n omega).det *
        (∏ i : Fin (n + 1),
          ((vsemirnovGPoly n omega).derivative.eval (vsemirnovX omega i.val))⁻¹) *
        (∏ i : Fin (n + 1), ∏ j ∈ Ioi i,
          (vsemirnovX omega j.val - vsemirnovX omega i.val)) = 1) :
    C.det = 1 := by
  rw [vsemirnov_det_eq_expanded_of_vdu_factorization omega lambda C hC]
  exact hdet

lemma vsemirnov_det_eq_expanded_schur_det_of_vdu_factorization
    {p n : Nat} [Fact p.Prime] (omega lambda : Complex)
    (C : Matrix (Fin (n + 1)) (Fin (n + 1)) Complex)
    (hp : p = 2 * n + 1) (homega : IsPrimitiveRoot omega p)
    (hC :
      C = lambda •
        (vsemirnovV n omega * vsemirnovD n omega *
          vsemirnovU p n omega * vsemirnovD n omega * vsemirnovV n omega)) :
    C.det =
      lambda ^ (n + 1) *
        (∏ i : Fin (n + 1), ∏ j ∈ Ioi i,
          (vsemirnovX omega j.val - vsemirnovX omega i.val)) *
        (∏ i : Fin (n + 1),
          ((vsemirnovGPoly n omega).derivative.eval (vsemirnovX omega i.val))⁻¹) *
        ((vsemirnovSchurMatrix p n omega).det /
          (∏ i : Fin (n + 1), vsemirnovA p omega i.val) ^ 2) *
        (∏ i : Fin (n + 1),
          ((vsemirnovGPoly n omega).derivative.eval (vsemirnovX omega i.val))⁻¹) *
        (∏ i : Fin (n + 1), ∏ j ∈ Ioi i,
          (vsemirnovX omega j.val - vsemirnovX omega i.val)) := by
  rw [vsemirnov_det_eq_expanded_of_vdu_factorization omega lambda C hC]
  rw [vsemirnovU_det_eq_schurMatrix_det_div_G_det_sq omega hp homega]
  rw [vsemirnovGMatrix_det_eq_prod]

lemma vsemirnov_det_eq_one_of_vdu_factorization_schur_det
    {p n : Nat} [Fact p.Prime] (omega lambda : Complex)
    (C : Matrix (Fin (n + 1)) (Fin (n + 1)) Complex)
    (hp : p = 2 * n + 1) (homega : IsPrimitiveRoot omega p)
    (hC :
      C = lambda •
        (vsemirnovV n omega * vsemirnovD n omega *
          vsemirnovU p n omega * vsemirnovD n omega * vsemirnovV n omega))
    (hdet :
      lambda ^ (n + 1) *
        (∏ i : Fin (n + 1), ∏ j ∈ Ioi i,
          (vsemirnovX omega j.val - vsemirnovX omega i.val)) *
        (∏ i : Fin (n + 1),
          ((vsemirnovGPoly n omega).derivative.eval (vsemirnovX omega i.val))⁻¹) *
        ((vsemirnovSchurMatrix p n omega).det /
          (∏ i : Fin (n + 1), vsemirnovA p omega i.val) ^ 2) *
        (∏ i : Fin (n + 1),
          ((vsemirnovGPoly n omega).derivative.eval (vsemirnovX omega i.val))⁻¹) *
        (∏ i : Fin (n + 1), ∏ j ∈ Ioi i,
          (vsemirnovX omega j.val - vsemirnovX omega i.val)) = 1) :
    C.det = 1 := by
  rw [vsemirnov_det_eq_expanded_schur_det_of_vdu_factorization
    omega lambda C hp homega hC]
  exact hdet

lemma vsemirnov_det_eq_expanded_pair_product_of_vdu_factorization
    {p n : Nat} [Fact p.Prime] (omega lambda : Complex)
    (C : Matrix (Fin (n + 1)) (Fin (n + 1)) Complex)
    (hp : p = 2 * n + 1) (homega : IsPrimitiveRoot omega p)
    (hC :
      C = lambda •
        (vsemirnovV n omega * vsemirnovD n omega *
          vsemirnovU p n omega * vsemirnovD n omega * vsemirnovV n omega))
    (hbase : vsemirnovSchurProductDetFormula p n omega) :
    C.det =
      lambda ^ (n + 1) *
        (∏ i : Fin (n + 1), ∏ j ∈ Ioi i,
          (vsemirnovX omega j.val - vsemirnovX omega i.val)) *
        (∏ i : Fin (n + 1),
          ((vsemirnovGPoly n omega).derivative.eval (vsemirnovX omega i.val))⁻¹) *
        (vsemirnovSchurPairProduct p n omega ^ 2 /
          (∏ i : Fin (n + 1), vsemirnovA p omega i.val) ^ 2) *
        (∏ i : Fin (n + 1),
          ((vsemirnovGPoly n omega).derivative.eval (vsemirnovX omega i.val))⁻¹) *
        (∏ i : Fin (n + 1), ∏ j ∈ Ioi i,
          (vsemirnovX omega j.val - vsemirnovX omega i.val)) := by
  rw [vsemirnov_det_eq_expanded_schur_det_of_vdu_factorization
    omega lambda C hp homega hC]
  rw [hbase]

lemma vsemirnov_det_eq_one_of_vdu_factorization_pair_product
    {p n : Nat} [Fact p.Prime] (omega lambda : Complex)
    (C : Matrix (Fin (n + 1)) (Fin (n + 1)) Complex)
    (hp : p = 2 * n + 1) (homega : IsPrimitiveRoot omega p)
    (hC :
      C = lambda •
        (vsemirnovV n omega * vsemirnovD n omega *
          vsemirnovU p n omega * vsemirnovD n omega * vsemirnovV n omega))
    (hbase : vsemirnovSchurProductDetFormula p n omega)
    (hdet :
      lambda ^ (n + 1) *
        (∏ i : Fin (n + 1), ∏ j ∈ Ioi i,
          (vsemirnovX omega j.val - vsemirnovX omega i.val)) *
        (∏ i : Fin (n + 1),
          ((vsemirnovGPoly n omega).derivative.eval (vsemirnovX omega i.val))⁻¹) *
        (vsemirnovSchurPairProduct p n omega ^ 2 /
          (∏ i : Fin (n + 1), vsemirnovA p omega i.val) ^ 2) *
        (∏ i : Fin (n + 1),
          ((vsemirnovGPoly n omega).derivative.eval (vsemirnovX omega i.val))⁻¹) *
        (∏ i : Fin (n + 1), ∏ j ∈ Ioi i,
          (vsemirnovX omega j.val - vsemirnovX omega i.val)) = 1) :
    C.det = 1 := by
  rw [vsemirnov_det_eq_expanded_pair_product_of_vdu_factorization
    omega lambda C hp homega hC hbase]
  exact hdet

lemma vsemirnov_factorized_inverse_of_factorization
    {p n : Nat} [Fact p.Prime] (omega lambda : Complex)
    (C : Matrix (Fin (n + 1)) (Fin (n + 1)) Complex)
    [Invertible (vsemirnovSchurMatrix p n omega)]
    (hp : p = 2 * n + 1) (homega : IsPrimitiveRoot omega p)
    (hlambda : lambda ≠ 0)
    (hC :
      C = lambda •
        (vsemirnovV n omega * vsemirnovD n omega *
          vsemirnovU p n omega * vsemirnovD n omega * vsemirnovV n omega)) :
    C⁻¹ =
      lambda⁻¹ •
        ((vsemirnovV n omega)⁻¹ * (vsemirnovD n omega)⁻¹ *
          vsemirnovGMatrix p n omega * (vsemirnovSchurMatrix p n omega)⁻¹ *
          vsemirnovGMatrix p n omega * (vsemirnovD n omega)⁻¹ *
          (vsemirnovV n omega)⁻¹) := by
  letI : Invertible (vsemirnovV n omega) :=
    vsemirnovVInvertible omega hp homega
  letI : Invertible (vsemirnovD n omega) :=
    vsemirnovDInvertible omega hp homega
  letI : Invertible (vsemirnovGMatrix p n omega) :=
    vsemirnovGMatrixInvertible omega hp homega
  have hK : vsemirnovSchurMatrix p n omega =
      vsemirnovGMatrix p n omega * vsemirnovU p n omega * vsemirnovGMatrix p n omega := by
    simpa [vsemirnovKFromU] using
      (vsemirnovKFromU_eq_vsemirnovSchurMatrix omega hp homega).symm
  exact
    matrix_inv_of_scalar_mul_vdu_factorization lambda C
      (vsemirnovV n omega) (vsemirnovD n omega) (vsemirnovU p n omega)
      (vsemirnovGMatrix p n omega) (vsemirnovSchurMatrix p n omega)
      hlambda hK hC

lemma vsemirnov_factorized_inverse_entry_of_factorization
    {p n : Nat} [Fact p.Prime] (omega lambda : Complex)
    (C : Matrix (Fin (n + 1)) (Fin (n + 1)) Complex)
    [Invertible (vsemirnovSchurMatrix p n omega)]
    (hp : p = 2 * n + 1) (homega : IsPrimitiveRoot omega p)
    (hlambda : lambda ≠ 0)
    (hC :
      C = lambda •
        (vsemirnovV n omega * vsemirnovD n omega *
          vsemirnovU p n omega * vsemirnovD n omega * vsemirnovV n omega))
    (i j : Fin (n + 1)) :
    C⁻¹ i j =
      lambda⁻¹ *
        dotProduct
          (((vsemirnovD n omega)⁻¹ * (vsemirnovV n omega)⁻¹).mulVec
            (Pi.single i (1 : Complex)))
          ((vsemirnovGMatrix p n omega * (vsemirnovSchurMatrix p n omega)⁻¹ *
              vsemirnovGMatrix p n omega).mulVec
            (((vsemirnovD n omega)⁻¹ * (vsemirnovV n omega)⁻¹).mulVec
              (Pi.single j (1 : Complex)))) := by
  have hinv := vsemirnov_factorized_inverse_of_factorization
    omega lambda C hp homega hlambda hC
  rw [hinv]
  let R : Matrix (Fin (n + 1)) (Fin (n + 1)) Complex :=
    (vsemirnovD n omega)⁻¹ * (vsemirnovV n omega)⁻¹
  let U' : Matrix (Fin (n + 1)) (Fin (n + 1)) Complex :=
    vsemirnovGMatrix p n omega * (vsemirnovSchurMatrix p n omega)⁻¹ *
      vsemirnovGMatrix p n omega
  have hmat :
      (vsemirnovV n omega)⁻¹ * (vsemirnovD n omega)⁻¹ *
          vsemirnovGMatrix p n omega * (vsemirnovSchurMatrix p n omega)⁻¹ *
          vsemirnovGMatrix p n omega * (vsemirnovD n omega)⁻¹ *
          (vsemirnovV n omega)⁻¹ = R.transpose * U' * R := by
    dsimp [R, U']
    rw [vsemirnovD_inv_mul_vsemirnovV_inv_transpose n omega]
    simp [Matrix.mul_assoc]
  rw [hmat]
  change lambda⁻¹ * ((R.transpose * U' * R) i j) =
    lambda⁻¹ *
      dotProduct
        (((vsemirnovD n omega)⁻¹ * (vsemirnovV n omega)⁻¹).mulVec
          (Pi.single i (1 : Complex)))
        ((vsemirnovGMatrix p n omega * (vsemirnovSchurMatrix p n omega)⁻¹ *
            vsemirnovGMatrix p n omega).mulVec
          (((vsemirnovD n omega)⁻¹ * (vsemirnovV n omega)⁻¹).mulVec
            (Pi.single j (1 : Complex))))
  rw [entry_transpose_mul_mul_eq_dotProduct R U' i j]

lemma vsemirnov_factorized_inverse_zero_top_entry_of_factorization
    {p n : Nat} [Fact p.Prime] (omega lambda Delta : Complex)
    (C : Matrix (Fin (n + 1)) (Fin (n + 1)) Complex)
    [Invertible (vsemirnovSchurMatrix p n omega)]
    (hp : p = 2 * n + 1) (homega : IsPrimitiveRoot omega p)
    (hlambda : lambda ≠ 0) (hnodd : Odd n)
    (hDelta : Delta = ∏ j ∈ range (n + 1), vsemirnovA p omega j)
    (hC :
      C = lambda •
        (vsemirnovV n omega * vsemirnovD n omega *
          vsemirnovU p n omega * vsemirnovD n omega * vsemirnovV n omega)) :
    C⁻¹ 0 (Fin.last n) =
      lambda⁻¹ *
        dotProduct
          ((-(Delta ^ 2)) •
            schurInvPowerVector (fun k : Fin (n + 1) => vsemirnovA p omega k.val))
          ((vsemirnovSchurMatrix p n omega)⁻¹.mulVec
            (schurPowerVector (fun k : Fin (n + 1) => vsemirnovA p omega k.val) 1)) := by
  rw [vsemirnov_factorized_inverse_entry_of_factorization
    omega lambda C hp homega hlambda hC 0 (Fin.last n)]
  rw [dotProduct_mulVec_mul_mul_of_transpose_eq
    (vsemirnovGMatrix p n omega) ((vsemirnovSchurMatrix p n omega)⁻¹)
    (vsemirnovGMatrix_transpose p n omega)]
  rw [vsemirnovGMatrix_mulVec_D_inv_V_inv_single_zero_delta_vector
    omega hp homega hnodd Delta hDelta]
  rw [vsemirnovGMatrix_mulVec_D_inv_V_inv_single_top omega hp homega]
  rw [vsemirnovAPowerVector_eq_schurPowerVector]

lemma vsemirnov_factorized_inverse_zero_pred_entry_of_factorization
    {p n : Nat} [Fact p.Prime] (omega lambda Delta : Complex)
    (C : Matrix (Fin (n + 1)) (Fin (n + 1)) Complex)
    [Invertible (vsemirnovSchurMatrix p n omega)]
    (hp : p = 2 * n + 1) (homega : IsPrimitiveRoot omega p)
    (hlambda : lambda ≠ 0) (hn : 0 < n) (hnodd : Odd n)
    (hDelta : Delta = ∏ j ∈ range (n + 1), vsemirnovA p omega j)
    (hC :
      C = lambda •
        (vsemirnovV n omega * vsemirnovD n omega *
          vsemirnovU p n omega * vsemirnovD n omega * vsemirnovV n omega)) :
    C⁻¹ 0 (⟨n - 1, by omega⟩ : Fin (n + 1)) =
      lambda⁻¹ *
        dotProduct
          ((-(Delta ^ 2)) •
            schurInvPowerVector (fun k : Fin (n + 1) => vsemirnovA p omega k.val))
          ((vsemirnovSchurMatrix p n omega)⁻¹.mulVec
            (schurPowerVector (fun k : Fin (n + 1) => vsemirnovA p omega k.val) 3 -
              (∑ j ∈ range (n + 1), omega ^ (2 * j)) •
                schurPowerVector (fun k : Fin (n + 1) => vsemirnovA p omega k.val) 1)) := by
  rw [vsemirnov_factorized_inverse_entry_of_factorization
    omega lambda C hp homega hlambda hC 0 (⟨n - 1, by omega⟩ : Fin (n + 1))]
  rw [dotProduct_mulVec_mul_mul_of_transpose_eq
    (vsemirnovGMatrix p n omega) ((vsemirnovSchurMatrix p n omega)⁻¹)
    (vsemirnovGMatrix_transpose p n omega)]
  rw [vsemirnovGMatrix_mulVec_D_inv_V_inv_single_zero_delta_vector
    omega hp homega hnodd Delta hDelta]
  rw [vsemirnovGMatrix_mulVec_D_inv_V_inv_single_pred_vector omega hp homega hn]
  rw [sum_vsemirnovA_sq_range_eq_sum_even_powers omega hp]
  rw [vsemirnovAPowerVector_eq_schurPowerVector,
    vsemirnovAPowerVector_eq_schurPowerVector]

lemma vsemirnov_factorized_inverse_pred_top_entry_of_factorization
    {p n : Nat} [Fact p.Prime] (omega lambda : Complex)
    (C : Matrix (Fin (n + 1)) (Fin (n + 1)) Complex)
    [Invertible (vsemirnovSchurMatrix p n omega)]
    (hp : p = 2 * n + 1) (homega : IsPrimitiveRoot omega p)
    (hlambda : lambda ≠ 0) (hn : 0 < n)
    (hC :
      C = lambda •
        (vsemirnovV n omega * vsemirnovD n omega *
          vsemirnovU p n omega * vsemirnovD n omega * vsemirnovV n omega)) :
    C⁻¹ (⟨n - 1, by omega⟩ : Fin (n + 1)) (Fin.last n) =
      lambda⁻¹ *
        dotProduct
          (schurPowerVector (fun k : Fin (n + 1) => vsemirnovA p omega k.val) 3 -
            (∑ j ∈ range (n + 1), omega ^ (2 * j)) •
              schurPowerVector (fun k : Fin (n + 1) => vsemirnovA p omega k.val) 1)
          ((vsemirnovSchurMatrix p n omega)⁻¹.mulVec
            (schurPowerVector (fun k : Fin (n + 1) => vsemirnovA p omega k.val) 1)) := by
  rw [vsemirnov_factorized_inverse_entry_of_factorization
    omega lambda C hp homega hlambda hC
    (⟨n - 1, by omega⟩ : Fin (n + 1)) (Fin.last n)]
  rw [dotProduct_mulVec_mul_mul_of_transpose_eq
    (vsemirnovGMatrix p n omega) ((vsemirnovSchurMatrix p n omega)⁻¹)
    (vsemirnovGMatrix_transpose p n omega)]
  rw [vsemirnovGMatrix_mulVec_D_inv_V_inv_single_pred_vector omega hp homega hn]
  rw [vsemirnovGMatrix_mulVec_D_inv_V_inv_single_top omega hp homega]
  rw [sum_vsemirnovA_sq_range_eq_sum_even_powers omega hp]
  rw [vsemirnovAPowerVector_eq_schurPowerVector,
    vsemirnovAPowerVector_eq_schurPowerVector]

lemma vsemirnov_factorized_inverse_mulVec_one_top_of_factorization
    {p n : Nat} [Fact p.Prime] (omega lambda : Complex)
    (C : Matrix (Fin (n + 1)) (Fin (n + 1)) Complex)
    [Invertible (vsemirnovSchurMatrix p n omega)]
    (hp : p = 2 * n + 1) (homega : IsPrimitiveRoot omega p)
    (hlambda : lambda ≠ 0)
    (hC :
      C = lambda •
        (vsemirnovV n omega * vsemirnovD n omega *
          vsemirnovU p n omega * vsemirnovD n omega * vsemirnovV n omega)) :
    (C⁻¹.mulVec (fun _ : Fin (n + 1) => (1 : Complex))) (Fin.last n) =
      ((vsemirnovGPoly n omega).derivative.eval 1) / lambda *
        schurLScalar (vsemirnovSchurMatrix p n omega)
          (fun k : Fin (n + 1) => vsemirnovA p omega k.val)
          (0 : Fin (n + 1)) 1 := by
  rw [vsemirnov_factorized_inverse_of_factorization omega lambda C hp homega hlambda hC]
  let R : Matrix (Fin (n + 1)) (Fin (n + 1)) Complex :=
    (vsemirnovD n omega)⁻¹ * (vsemirnovV n omega)⁻¹
  let U' : Matrix (Fin (n + 1)) (Fin (n + 1)) Complex :=
    vsemirnovGMatrix p n omega * (vsemirnovSchurMatrix p n omega)⁻¹ *
      vsemirnovGMatrix p n omega
  have hmat :
      (vsemirnovV n omega)⁻¹ * (vsemirnovD n omega)⁻¹ *
          vsemirnovGMatrix p n omega * (vsemirnovSchurMatrix p n omega)⁻¹ *
          vsemirnovGMatrix p n omega * (vsemirnovD n omega)⁻¹ *
          (vsemirnovV n omega)⁻¹ = R.transpose * U' * R := by
    dsimp [R, U']
    rw [vsemirnovD_inv_mul_vsemirnovV_inv_transpose n omega]
    simp [Matrix.mul_assoc]
  rw [hmat]
  change (lambda⁻¹ • (R.transpose * U' * R)).mulVec
      (fun _ : Fin (n + 1) => (1 : Complex)) (Fin.last n) =
    ((vsemirnovGPoly n omega).derivative.eval 1) / lambda *
      schurLScalar (vsemirnovSchurMatrix p n omega)
        (fun k : Fin (n + 1) => vsemirnovA p omega k.val)
        (0 : Fin (n + 1)) 1
  rw [Matrix.smul_mulVec]
  simp only [Pi.smul_apply]
  rw [mulVec_transpose_mul_mul_eq_dotProduct R U'
    (fun _ : Fin (n + 1) => (1 : Complex)) (Fin.last n)]
  rw [dotProduct_mulVec_mul_mul_of_transpose_eq
    (vsemirnovGMatrix p n omega) ((vsemirnovSchurMatrix p n omega)⁻¹)
    (vsemirnovGMatrix_transpose p n omega)]
  rw [vsemirnovGMatrix_mulVec_D_inv_V_inv_single_top omega hp homega]
  rw [vsemirnovGMatrix_mulVec_D_inv_V_inv_one omega hp homega]
  rw [vsemirnovAPowerVector_eq_schurPowerVector]
  rw [Matrix.mulVec_smul, dotProduct_smul]
  simp [schurLScalar, schurPowerScalar]
  ring_nf

lemma vsemirnov_factorized_inverse_mulVec_one_pred_of_factorization
    {p n : Nat} [Fact p.Prime] (omega lambda : Complex)
    (C : Matrix (Fin (n + 1)) (Fin (n + 1)) Complex)
    [Invertible (vsemirnovSchurMatrix p n omega)]
    (hp : p = 2 * n + 1) (homega : IsPrimitiveRoot omega p)
    (hlambda : lambda ≠ 0) (hn : 0 < n)
    (hC :
      C = lambda •
        (vsemirnovV n omega * vsemirnovD n omega *
          vsemirnovU p n omega * vsemirnovD n omega * vsemirnovV n omega)) :
    (C⁻¹.mulVec (fun _ : Fin (n + 1) => (1 : Complex)))
        (⟨n - 1, by omega⟩ : Fin (n + 1)) =
      ((vsemirnovGPoly n omega).derivative.eval 1) / lambda *
        (schurLScalar (vsemirnovSchurMatrix p n omega)
            (fun k : Fin (n + 1) => vsemirnovA p omega k.val)
            (0 : Fin (n + 1)) 3 -
          (∑ j ∈ range (n + 1), omega ^ (2 * j)) *
            schurLScalar (vsemirnovSchurMatrix p n omega)
              (fun k : Fin (n + 1) => vsemirnovA p omega k.val)
              (0 : Fin (n + 1)) 1) := by
  rw [vsemirnov_factorized_inverse_of_factorization omega lambda C hp homega hlambda hC]
  let R : Matrix (Fin (n + 1)) (Fin (n + 1)) Complex :=
    (vsemirnovD n omega)⁻¹ * (vsemirnovV n omega)⁻¹
  let U' : Matrix (Fin (n + 1)) (Fin (n + 1)) Complex :=
    vsemirnovGMatrix p n omega * (vsemirnovSchurMatrix p n omega)⁻¹ *
      vsemirnovGMatrix p n omega
  have hmat :
      (vsemirnovV n omega)⁻¹ * (vsemirnovD n omega)⁻¹ *
          vsemirnovGMatrix p n omega * (vsemirnovSchurMatrix p n omega)⁻¹ *
          vsemirnovGMatrix p n omega * (vsemirnovD n omega)⁻¹ *
          (vsemirnovV n omega)⁻¹ = R.transpose * U' * R := by
    dsimp [R, U']
    rw [vsemirnovD_inv_mul_vsemirnovV_inv_transpose n omega]
    simp [Matrix.mul_assoc]
  rw [hmat]
  change (lambda⁻¹ • (R.transpose * U' * R)).mulVec
      (fun _ : Fin (n + 1) => (1 : Complex))
      (⟨n - 1, by omega⟩ : Fin (n + 1)) = _
  rw [Matrix.smul_mulVec]
  simp only [Pi.smul_apply]
  rw [mulVec_transpose_mul_mul_eq_dotProduct R U'
    (fun _ : Fin (n + 1) => (1 : Complex))
    (⟨n - 1, by omega⟩ : Fin (n + 1))]
  rw [dotProduct_mulVec_mul_mul_of_transpose_eq
    (vsemirnovGMatrix p n omega) ((vsemirnovSchurMatrix p n omega)⁻¹)
    (vsemirnovGMatrix_transpose p n omega)]
  rw [vsemirnovGMatrix_mulVec_D_inv_V_inv_single_pred_vector omega hp homega hn]
  rw [vsemirnovGMatrix_mulVec_D_inv_V_inv_one omega hp homega]
  rw [Matrix.mulVec_smul, dotProduct_smul]
  rw [sum_vsemirnovA_sq_range_eq_sum_even_powers omega hp]
  rw [vsemirnovAPowerVector_eq_schurPowerVector,
    vsemirnovAPowerVector_eq_schurPowerVector]
  simp [schurLScalar, schurPowerScalar]
  ring_nf

lemma vsemirnov_factorized_inverse_mulVec_one_zero_of_factorization
    {p n : Nat} [Fact p.Prime] (omega lambda Delta : Complex)
    (C : Matrix (Fin (n + 1)) (Fin (n + 1)) Complex)
    [Invertible (vsemirnovSchurMatrix p n omega)]
    (hp : p = 2 * n + 1) (homega : IsPrimitiveRoot omega p)
    (hlambda : lambda ≠ 0) (hnodd : Odd n)
    (hDelta : Delta = ∏ j ∈ range (n + 1), vsemirnovA p omega j)
    (hC :
      C = lambda •
        (vsemirnovV n omega * vsemirnovD n omega *
          vsemirnovU p n omega * vsemirnovD n omega * vsemirnovV n omega)) :
    (C⁻¹.mulVec (fun _ : Fin (n + 1) => (1 : Complex))) (0 : Fin (n + 1)) =
      -((((vsemirnovGPoly n omega).derivative.eval 1) * Delta ^ 2) / lambda) *
        schurInvPowerLScalar (vsemirnovSchurMatrix p n omega)
          (fun k : Fin (n + 1) => vsemirnovA p omega k.val)
          (0 : Fin (n + 1)) := by
  rw [vsemirnov_factorized_inverse_of_factorization omega lambda C hp homega hlambda hC]
  let R : Matrix (Fin (n + 1)) (Fin (n + 1)) Complex :=
    (vsemirnovD n omega)⁻¹ * (vsemirnovV n omega)⁻¹
  let U' : Matrix (Fin (n + 1)) (Fin (n + 1)) Complex :=
    vsemirnovGMatrix p n omega * (vsemirnovSchurMatrix p n omega)⁻¹ *
      vsemirnovGMatrix p n omega
  have hmat :
      (vsemirnovV n omega)⁻¹ * (vsemirnovD n omega)⁻¹ *
          vsemirnovGMatrix p n omega * (vsemirnovSchurMatrix p n omega)⁻¹ *
          vsemirnovGMatrix p n omega * (vsemirnovD n omega)⁻¹ *
          (vsemirnovV n omega)⁻¹ = R.transpose * U' * R := by
    dsimp [R, U']
    rw [vsemirnovD_inv_mul_vsemirnovV_inv_transpose n omega]
    simp [Matrix.mul_assoc]
  rw [hmat]
  change (lambda⁻¹ • (R.transpose * U' * R)).mulVec
      (fun _ : Fin (n + 1) => (1 : Complex)) (0 : Fin (n + 1)) = _
  rw [Matrix.smul_mulVec]
  simp only [Pi.smul_apply]
  rw [mulVec_transpose_mul_mul_eq_dotProduct R U'
    (fun _ : Fin (n + 1) => (1 : Complex)) (0 : Fin (n + 1))]
  rw [dotProduct_mulVec_mul_mul_of_transpose_eq
    (vsemirnovGMatrix p n omega) ((vsemirnovSchurMatrix p n omega)⁻¹)
    (vsemirnovGMatrix_transpose p n omega)]
  rw [vsemirnovGMatrix_mulVec_D_inv_V_inv_single_zero_delta_vector
    omega hp homega hnodd Delta hDelta]
  rw [vsemirnovGMatrix_mulVec_D_inv_V_inv_one omega hp homega]
  rw [Matrix.mulVec_smul, dotProduct_smul]
  simp [schurInvPowerLScalar]
  ring_nf

lemma vsemirnovU_inv_dotProduct_eq_schur
    {p n : Nat} [Fact p.Prime] (omega : Complex)
    [Invertible (vsemirnovSchurMatrix p n omega)]
    (hp : p = 2 * n + 1) (homega : IsPrimitiveRoot omega p)
    (x y : Fin (n + 1) → Complex) :
    dotProduct x ((vsemirnovU p n omega)⁻¹.mulVec y) =
      dotProduct ((vsemirnovGMatrix p n omega).mulVec x)
        ((vsemirnovSchurMatrix p n omega)⁻¹.mulVec
          ((vsemirnovGMatrix p n omega).mulVec y)) := by
  have hG : (vsemirnovGMatrix p n omega).transpose = vsemirnovGMatrix p n omega := by
    ext i j
    by_cases hij : i = j
    · subst j
      simp [vsemirnovGMatrix]
    · have hji : j ≠ i := fun h => hij h.symm
      simp [vsemirnovGMatrix, Matrix.diagonal, hij, hji]
  have hK : vsemirnovSchurMatrix p n omega =
      vsemirnovGMatrix p n omega * vsemirnovU p n omega * vsemirnovGMatrix p n omega := by
    simpa [vsemirnovKFromU] using
      (vsemirnovKFromU_eq_vsemirnovSchurMatrix omega hp homega).symm
  letI : Invertible (vsemirnovGMatrix p n omega) :=
    vsemirnovGMatrixInvertible omega hp homega
  exact dotProduct_matrix_inv_of_eq_mul_mul
    (vsemirnovGMatrix p n omega) (vsemirnovU p n omega)
    (vsemirnovSchurMatrix p n omega) hG hK x y

lemma vsemirnovU_inv_D_inv_V_inv_zero_top_dotProduct_eq_schur
    {p n : Nat} [Fact p.Prime] (omega : Complex)
    [Invertible (vsemirnovSchurMatrix p n omega)]
    (hp : p = 2 * n + 1) (homega : IsPrimitiveRoot omega p)
    (hnodd : Odd n) (Delta : Complex)
    (hDelta : Delta = ∏ j ∈ range (n + 1), vsemirnovA p omega j) :
    dotProduct
        (((vsemirnovD n omega)⁻¹ * (vsemirnovV n omega)⁻¹).mulVec
          (Pi.single 0 (1 : Complex)))
        ((vsemirnovU p n omega)⁻¹.mulVec
          (((vsemirnovD n omega)⁻¹ * (vsemirnovV n omega)⁻¹).mulVec
            (Pi.single (Fin.last n) (1 : Complex)))) =
      dotProduct
        ((-(Delta ^ 2)) •
          schurInvPowerVector (fun k : Fin (n + 1) => vsemirnovA p omega k.val))
        ((vsemirnovSchurMatrix p n omega)⁻¹.mulVec
          (schurPowerVector (fun k : Fin (n + 1) => vsemirnovA p omega k.val) 1)) := by
  rw [vsemirnovU_inv_dotProduct_eq_schur omega hp homega]
  rw [vsemirnovGMatrix_mulVec_D_inv_V_inv_single_zero_delta_vector
    omega hp homega hnodd Delta hDelta]
  rw [vsemirnovGMatrix_mulVec_D_inv_V_inv_single_top omega hp homega]
  rfl

lemma vsemirnovU_inv_D_inv_V_inv_zero_pred_dotProduct_eq_schur
    {p n : Nat} [Fact p.Prime] (omega : Complex)
    [Invertible (vsemirnovSchurMatrix p n omega)]
    (hp : p = 2 * n + 1) (homega : IsPrimitiveRoot omega p)
    (hn : 0 < n) (hnodd : Odd n) (Delta : Complex)
    (hDelta : Delta = ∏ j ∈ range (n + 1), vsemirnovA p omega j) :
    dotProduct
        (((vsemirnovD n omega)⁻¹ * (vsemirnovV n omega)⁻¹).mulVec
          (Pi.single 0 (1 : Complex)))
        ((vsemirnovU p n omega)⁻¹.mulVec
          (((vsemirnovD n omega)⁻¹ * (vsemirnovV n omega)⁻¹).mulVec
            (Pi.single (⟨n - 1, by omega⟩ : Fin (n + 1)) (1 : Complex)))) =
      dotProduct
        ((-(Delta ^ 2)) •
          schurInvPowerVector (fun k : Fin (n + 1) => vsemirnovA p omega k.val))
        ((vsemirnovSchurMatrix p n omega)⁻¹.mulVec
          (schurPowerVector (fun k : Fin (n + 1) => vsemirnovA p omega k.val) 3 -
            (∑ j ∈ range (n + 1), vsemirnovA p omega j ^ 2) •
              schurPowerVector (fun k : Fin (n + 1) => vsemirnovA p omega k.val) 1)) := by
  rw [vsemirnovU_inv_dotProduct_eq_schur omega hp homega]
  rw [vsemirnovGMatrix_mulVec_D_inv_V_inv_single_zero_delta_vector
    omega hp homega hnodd Delta hDelta]
  rw [vsemirnovGMatrix_mulVec_D_inv_V_inv_single_pred_vector omega hp homega hn]
  rfl

lemma vsemirnovU_inv_D_inv_V_inv_zero_pred_dotProduct_eq_schur_even_sum
    {p n : Nat} [Fact p.Prime] (omega : Complex)
    [Invertible (vsemirnovSchurMatrix p n omega)]
    (hp : p = 2 * n + 1) (homega : IsPrimitiveRoot omega p)
    (hn : 0 < n) (hnodd : Odd n) (Delta : Complex)
    (hDelta : Delta = ∏ j ∈ range (n + 1), vsemirnovA p omega j) :
    dotProduct
        (((vsemirnovD n omega)⁻¹ * (vsemirnovV n omega)⁻¹).mulVec
          (Pi.single 0 (1 : Complex)))
        ((vsemirnovU p n omega)⁻¹.mulVec
          (((vsemirnovD n omega)⁻¹ * (vsemirnovV n omega)⁻¹).mulVec
            (Pi.single (⟨n - 1, by omega⟩ : Fin (n + 1)) (1 : Complex)))) =
      dotProduct
        ((-(Delta ^ 2)) •
          schurInvPowerVector (fun k : Fin (n + 1) => vsemirnovA p omega k.val))
        ((vsemirnovSchurMatrix p n omega)⁻¹.mulVec
          (schurPowerVector (fun k : Fin (n + 1) => vsemirnovA p omega k.val) 3 -
            (∑ j ∈ range (n + 1), omega ^ (2 * j)) •
              schurPowerVector (fun k : Fin (n + 1) => vsemirnovA p omega k.val) 1)) := by
  rw [vsemirnovU_inv_D_inv_V_inv_zero_pred_dotProduct_eq_schur
    omega hp homega hn hnodd Delta hDelta]
  rw [sum_vsemirnovA_sq_range_eq_sum_even_powers omega hp]

lemma vsemirnovKFromU_transpose
    {p n : Nat} [Fact p.Prime] (omega : Complex)
    (hp : p = 2 * n + 1) (homega : IsPrimitiveRoot omega p) :
    (vsemirnovKFromU p n omega).transpose = -(vsemirnovKFromU p n omega) := by
  rw [vsemirnovKFromU_eq_vsemirnovSchurMatrix omega hp homega,
    vsemirnovSchurMatrix_transpose]

lemma vsemirnovKFromU_diag
    {p n : Nat} [Fact p.Prime] (omega : Complex)
    (hp : p = 2 * n + 1) (homega : IsPrimitiveRoot omega p)
    (i : Fin (n + 1)) :
    vsemirnovKFromU p n omega i i = 0 := by
  rw [vsemirnovKFromU_eq_vsemirnovSchurMatrix omega hp homega]
  exact vsemirnovSchurMatrix_diag p n omega i

end

end SunConjecture34
end SunFormalization
