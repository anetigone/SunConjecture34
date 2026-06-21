import Mathlib.Tactic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import SunFormalization.SunConjecture34.Matrices

set_option linter.style.header false

/-!
Linear-algebra lemmas used by the determinant reduction.
-/

namespace SunFormalization
namespace SunConjecture34

noncomputable section

lemma dotProduct_mulVec_self_eq_zero_of_transpose_eq_neg_complex
    {m : Nat} (A : Matrix (Fin m) (Fin m) Complex)
    (hA : A.transpose = -A) (v : Fin m → Complex) :
    dotProduct v (A.mulVec v) = 0 := by
  let q : Complex := dotProduct v (A.mulVec v)
  have hneg : -q = q := by
    simpa [q, hA, Matrix.neg_mulVec, dotProduct_neg] using
      Matrix.dotProduct_transpose_mulVec A v v
  have hsum : q + q = 0 := by
    calc
      q + q = q + (-q) := by rw [hneg]
      _ = 0 := by ring
  have htwo : (2 : Complex) * q = 0 := by
    simpa [two_mul] using hsum
  have htwo_ne : (2 : Complex) ≠ 0 := by norm_num
  exact (mul_eq_zero.mp htwo).resolve_left htwo_ne

lemma dotProduct_mulVec_eq_neg_reverse_of_transpose_eq_neg_complex
    {ι : Type*} [Fintype ι] (A : Matrix ι ι Complex)
    (hA : A.transpose = -A) (x y : ι → Complex) :
    dotProduct x (A.mulVec y) = -dotProduct y (A.mulVec x) := by
  have hneg : -dotProduct x (A.mulVec y) = dotProduct y (A.mulVec x) := by
    simpa [hA, Matrix.neg_mulVec, dotProduct_neg] using
      Matrix.dotProduct_transpose_mulVec A x y
  rw [← hneg]
  ring

lemma dotProduct_sub_smul_self_inv_mulVec_eq_of_inv_skew
    {ι : Type*} [Fintype ι] [DecidableEq ι] (K : Matrix ι ι Complex)
    (x y : ι → Complex) (S : Complex)
    (hKinv : K⁻¹.transpose = -K⁻¹) :
    dotProduct (y - S • x) (K⁻¹.mulVec x) =
      dotProduct y (K⁻¹.mulVec x) := by
  let q : Complex := dotProduct x (K⁻¹.mulVec x)
  have hneg : q = -q := by
    simpa [q] using
      dotProduct_mulVec_eq_neg_reverse_of_transpose_eq_neg_complex K⁻¹ hKinv x x
  have hself : dotProduct x (K⁻¹.mulVec x) = 0 := by
    have hsum : q + q = 0 := by
      nth_rewrite 1 [hneg]
      ring_nf
    have htwo : (2 : Complex) * q = 0 := by
      simpa [two_mul] using hsum
    have htwo_ne : (2 : Complex) ≠ 0 := by norm_num
    exact (mul_eq_zero.mp htwo).resolve_left htwo_ne
  simp [sub_dotProduct, hself, smul_eq_mul]

lemma diagonal_eq_zero_of_transpose_eq_neg_complex
    {m : Nat} (A : Matrix (Fin m) (Fin m) Complex)
    (hA : A.transpose = -A) (i : Fin m) :
    A i i = 0 := by
  have hentry : A i i = -A i i := by
    have h := congrFun (congrFun hA i) i
    simpa [Matrix.transpose_apply] using h
  have htwo : (2 : Complex) * A i i = 0 := by
    linear_combination hentry
  have htwo_ne : (2 : Complex) ≠ 0 := by norm_num
  exact (mul_eq_zero.mp htwo).resolve_left htwo_ne

lemma diagonal_eq_zero_of_transpose_eq_neg_complex'
    {ι : Type*} (A : Matrix ι ι Complex)
    (hA : A.transpose = -A) (i : ι) :
    A i i = 0 := by
  have hentry : A i i = -A i i := by
    have h := congrFun (congrFun hA i) i
    simpa [Matrix.transpose_apply] using h
  have htwo : (2 : Complex) * A i i = 0 := by
    linear_combination hentry
  have htwo_ne : (2 : Complex) ≠ 0 := by norm_num
  exact (mul_eq_zero.mp htwo).resolve_left htwo_ne

lemma nonsing_inv_transpose_eq_neg_of_transpose_eq_neg_complex
    {m : Nat} (A : Matrix (Fin m) (Fin m) Complex) [Invertible A]
    (hA : A.transpose = -A) :
    (A⁻¹).transpose = -A⁻¹ := by
  letI := invertibleNeg A
  rw [Matrix.transpose_nonsing_inv, hA]
  rw [← Matrix.invOf_eq_nonsing_inv (-A), invOf_neg, Matrix.invOf_eq_nonsing_inv A]

lemma nonsing_inv_transpose_eq_neg_of_transpose_eq_neg_complex'
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι Complex) [Invertible A]
    (hA : A.transpose = -A) :
    (A⁻¹).transpose = -A⁻¹ := by
  letI := invertibleNeg A
  rw [Matrix.transpose_nonsing_inv, hA]
  rw [← Matrix.invOf_eq_nonsing_inv (-A), invOf_neg, Matrix.invOf_eq_nonsing_inv A]

lemma dotProduct_nonsing_inv_mulVec_eq_neg_reverse_of_transpose_eq_neg_complex
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι Complex) [Invertible A]
    (hA : A.transpose = -A) (x y : ι → Complex) :
    dotProduct x (A⁻¹.mulVec y) = -dotProduct y (A⁻¹.mulVec x) :=
  dotProduct_mulVec_eq_neg_reverse_of_transpose_eq_neg_complex A⁻¹
    (nonsing_inv_transpose_eq_neg_of_transpose_eq_neg_complex' A hA) x y

lemma dotProduct_nonsing_inv_mulVec_self_eq_zero_of_transpose_eq_neg_complex
    {m : Nat} (A : Matrix (Fin m) (Fin m) Complex) [Invertible A]
    (hA : A.transpose = -A) (v : Fin m → Complex) :
    dotProduct v (A⁻¹.mulVec v) = 0 :=
  dotProduct_mulVec_self_eq_zero_of_transpose_eq_neg_complex A⁻¹
    (nonsing_inv_transpose_eq_neg_of_transpose_eq_neg_complex A hA) v

lemma matrix_inv_of_eq_mul_mul
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G U K : Matrix ι ι Complex) [Invertible G] [Invertible K]
    (hK : K = G * U * G) :
    U⁻¹ = G * K⁻¹ * G := by
  apply Matrix.inv_eq_right_inv
  have hUG : U * G = G⁻¹ * K := by
    rw [hK]
    simp [Matrix.mul_assoc]
  calc
    U * (G * K⁻¹ * G) = (U * G) * K⁻¹ * G := by
      simp [Matrix.mul_assoc]
    _ = (G⁻¹ * K) * K⁻¹ * G := by
      rw [hUG]
    _ = G⁻¹ * (K * K⁻¹) * G := by
      simp [Matrix.mul_assoc]
    _ = 1 := by
      rw [Matrix.mul_inv_of_invertible]
      simp [Matrix.inv_mul_of_invertible]

lemma dotProduct_matrix_inv_of_eq_mul_mul
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G U K : Matrix ι ι Complex) [Invertible G] [Invertible K]
    (hG : G.transpose = G) (hK : K = G * U * G)
    (x y : ι → Complex) :
    dotProduct x (U⁻¹.mulVec y) =
      dotProduct (G.mulVec x) (K⁻¹.mulVec (G.mulVec y)) := by
  rw [matrix_inv_of_eq_mul_mul G U K hK]
  rw [Matrix.mul_assoc]
  rw [show (G * (K⁻¹ * G)).mulVec y =
      G.mulVec ((K⁻¹ * G).mulVec y) by
    rw [Matrix.mulVec_mulVec]]
  rw [← Matrix.dotProduct_transpose_mulVec G ((K⁻¹ * G).mulVec y) x]
  rw [hG]
  rw [dotProduct_comm]
  rw [show (K⁻¹ * G).mulVec y = K⁻¹.mulVec (G.mulVec y) by
    rw [Matrix.mulVec_mulVec]]

lemma matrix_product_vdu_inverse_core
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (V D U G K : Matrix ι ι Complex)
    [Invertible V] [Invertible D] [Invertible G] [Invertible K]
    (hUGKG : U * (G * (K⁻¹ * G)) = 1) :
    (V * D * U * D * V) *
        (V⁻¹ * D⁻¹ * G * K⁻¹ * G * D⁻¹ * V⁻¹) = 1 := by
  rw [show (V * D * U * D * V) *
        (V⁻¹ * D⁻¹ * G * K⁻¹ * G * D⁻¹ * V⁻¹) =
      V * (D * (U * (G * (K⁻¹ * (G * (D⁻¹ * V⁻¹)))))) by
    simp [Matrix.mul_assoc]]
  rw [← Matrix.mul_assoc K⁻¹ G (D⁻¹ * V⁻¹)]
  rw [← Matrix.mul_assoc G (K⁻¹ * G) (D⁻¹ * V⁻¹)]
  rw [← Matrix.mul_assoc U (G * (K⁻¹ * G)) (D⁻¹ * V⁻¹)]
  rw [hUGKG]
  simp

lemma matrix_inv_of_scalar_mul_vdu_factorization
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (lam : Complex) (C V D U G K : Matrix ι ι Complex)
    [Invertible V] [Invertible D] [Invertible G] [Invertible K]
    (hlam : lam ≠ 0)
    (hK : K = G * U * G)
    (hC : C = lam • (V * D * U * D * V)) :
    C⁻¹ = lam⁻¹ • (V⁻¹ * D⁻¹ * G * K⁻¹ * G * D⁻¹ * V⁻¹) := by
  apply Matrix.inv_eq_right_inv
  have hUGKG : U * (G * (K⁻¹ * G)) = 1 := by
    have hUG : U * G = G⁻¹ * K := by
      rw [hK]
      simp [Matrix.mul_assoc]
    calc
      U * (G * (K⁻¹ * G)) = U * G * K⁻¹ * G := by
        simp [Matrix.mul_assoc]
      _ = (G⁻¹ * K) * K⁻¹ * G := by
        rw [hUG]
      _ = G⁻¹ * (K * K⁻¹) * G := by
        simp [Matrix.mul_assoc]
      _ = 1 := by
        rw [Matrix.mul_inv_of_invertible]
        simp [Matrix.inv_mul_of_invertible]
  have hcore := matrix_product_vdu_inverse_core V D U G K hUGKG
  rw [hC]
  calc
    (lam • (V * D * U * D * V)) *
        (lam⁻¹ • (V⁻¹ * D⁻¹ * G * K⁻¹ * G * D⁻¹ * V⁻¹)) =
        (lam * lam⁻¹) •
          ((V * D * U * D * V) *
            (V⁻¹ * D⁻¹ * G * K⁻¹ * G * D⁻¹ * V⁻¹)) := by
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    _ = 1 := by
      rw [hcore, mul_inv_cancel₀ hlam]
      simp

lemma matrix_middle_det_isUnit_of_det_scalar_mul_vdu_factorization
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (lam : Complex) (C V D U : Matrix ι ι Complex)
    (hCdet : C.det = 1)
    (hC : C = lam • (V * D * U * D * V)) :
    IsUnit U.det := by
  rw [isUnit_iff_ne_zero]
  intro hUdet
  have hCzero : C.det = 0 := by
    rw [hC, Matrix.det_smul]
    simp [Matrix.det_mul, hUdet]
  rw [hCdet] at hCzero
  norm_num at hCzero

lemma matrix_det_eq_of_scalar_mul_vdu_factorization
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (lam : Complex) (C V D U : Matrix ι ι Complex)
    (hC : C = lam • (V * D * U * D * V)) :
    C.det =
      lam ^ Fintype.card ι *
        V.det * D.det * U.det * D.det * V.det := by
  rw [hC, Matrix.det_smul]
  simp only [Matrix.det_mul]
  ring

lemma matrix_det_eq_one_of_scalar_mul_vdu_factorization
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (lam : Complex) (C V D U : Matrix ι ι Complex)
    (hC :
      C = lam • (V * D * U * D * V))
    (hdet :
      lam ^ Fintype.card ι *
        V.det * D.det * U.det * D.det * V.det = 1) :
    C.det = 1 := by
  rw [matrix_det_eq_of_scalar_mul_vdu_factorization lam C V D U hC]
  exact hdet

lemma matrix_conjugate_det_isUnit_of_eq_mul_mul
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G U K : Matrix ι ι Complex) [Invertible G]
    (hUdet : IsUnit U.det) (hK : K = G * U * G) :
    IsUnit K.det := by
  rw [isUnit_iff_ne_zero]
  have hGdet : IsUnit G.det := Matrix.isUnit_det_of_invertible G
  have hGne : G.det ≠ 0 := isUnit_iff_ne_zero.mp hGdet
  have hUne : U.det ≠ 0 := isUnit_iff_ne_zero.mp hUdet
  intro hKdet
  rw [hK, Matrix.det_mul, Matrix.det_mul] at hKdet
  exact (mul_ne_zero (mul_ne_zero hGne hUne) hGne) hKdet

lemma matrix_det_eq_of_eq_mul_mul
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G U K : Matrix ι ι Complex) (hK : K = G * U * G) :
    K.det = G.det * U.det * G.det := by
  rw [hK, Matrix.det_mul, Matrix.det_mul]

lemma matrix_middle_det_eq_det_div_sq_of_eq_mul_mul
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G U K : Matrix ι ι Complex) [Invertible G]
    (hK : K = G * U * G) :
    U.det = K.det / G.det ^ 2 := by
  have hKdet := matrix_det_eq_of_eq_mul_mul G U K hK
  have hGdet : IsUnit G.det := Matrix.isUnit_det_of_invertible G
  have hGne : G.det ≠ 0 := isUnit_iff_ne_zero.mp hGdet
  rw [hKdet]
  field_simp [hGne]

lemma entry_transpose_mul_mul_eq_dotProduct
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (R U : Matrix ι ι Complex) (i j : ι) :
    (R.transpose * U * R) i j =
      dotProduct (R.mulVec (Pi.single i (1 : Complex)))
        (U.mulVec (R.mulVec (Pi.single j (1 : Complex)))) := by
  simp only [Matrix.mulVec_single, MulOpposite.op_one, one_smul]
  rw [Matrix.dotProduct_mulVec]
  rfl

lemma mulVec_transpose_mul_mul_eq_dotProduct
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (R U : Matrix ι ι Complex) (b : ι → Complex) (i : ι) :
    ((R.transpose * U * R).mulVec b) i =
      dotProduct (R.mulVec (Pi.single i (1 : Complex)))
        (U.mulVec (R.mulVec b)) := by
  rw [show (R.transpose * U * R).mulVec b =
      R.transpose.mulVec (U.mulVec (R.mulVec b)) by
    simp [Matrix.mulVec_mulVec, Matrix.mul_assoc]]
  simp only [Matrix.mulVec_single, MulOpposite.op_one, one_smul]
  simp [Matrix.mulVec, dotProduct, Matrix.col, Matrix.transpose_apply]

lemma dotProduct_mulVec_mul_mul_of_transpose_eq
    {ι : Type*} [Fintype ι]
    (G K : Matrix ι ι Complex) (hG : G.transpose = G)
    (x y : ι → Complex) :
    dotProduct x ((G * K * G).mulVec y) =
      dotProduct (G.mulVec x) (K.mulVec (G.mulVec y)) := by
  rw [show (G * K * G).mulVec y = G.mulVec ((K * G).mulVec y) by
    simp [Matrix.mulVec_mulVec, Matrix.mul_assoc]]
  rw [← Matrix.dotProduct_transpose_mulVec G ((K * G).mulVec y) x]
  rw [hG]
  rw [dotProduct_comm]
  rw [show (K * G).mulVec y = K.mulVec (G.mulVec y) by
    rw [Matrix.mulVec_mulVec]]

lemma replicateRow_mul_replicateCol_entry_eq_dotProduct_mulVec
    {m : Nat} (A : Matrix (Fin m) (Fin m) Complex) (u : Fin m → Complex) :
    (Matrix.replicateRow Unit u * A * Matrix.replicateCol Unit u) PUnit.unit PUnit.unit =
      dotProduct u (A.mulVec u) := by
  calc
    (Matrix.replicateRow Unit u * A * Matrix.replicateCol Unit u) PUnit.unit PUnit.unit =
        dotProduct (Matrix.vecMul u A) u := by
          simp [Matrix.mul_apply, Matrix.vecMul, dotProduct]
    _ = dotProduct u (A.mulVec u) := by
          exact (Matrix.dotProduct_mulVec u A u).symm

lemma det_add_smul_allOnes_rankOne_eq_affine
    {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    (A : Matrix ι ι R) (k : ι) (r : R) :
    (A + r • (Matrix.replicateCol Unit (fun _ : ι => (1 : R)) *
        Matrix.replicateRow Unit (fun _ : ι => (1 : R)))).det =
      A.det + r * ((A + (Matrix.replicateCol Unit (fun _ : ι => (1 : R)) *
        Matrix.replicateRow Unit (fun _ : ι => (1 : R)))).det - A.det) := by
  let J : Matrix ι ι R := Matrix.replicateCol Unit (fun _ : ι => (1 : R)) *
    Matrix.replicateRow Unit (fun _ : ι => (1 : R))
  let D : R → Matrix ι ι R := fun s i j => if i = k then A k j + s else A i j - A k j
  have hM : ∀ s : R, (A + s • J).det = (D s).det := by
    intro s
    let c : ι → R := fun i => if i = k then 0 else 1
    refine Matrix.det_eq_of_forall_row_eq_smul_add_const (A := A + s • J) (B := D s)
      c k ?_ ?_
    · simp [c]
    · intro i j
      by_cases hik : i = k
      · subst i
        simp [D, c, J, Matrix.mul_apply]
      · simp [D, c, J, Matrix.mul_apply, hik]
        ring
  let E : Matrix ι ι R := Matrix.updateRow (D 0) k (fun _ : ι => (1 : R))
  have hD : ∀ s : R, (D s).det = (D 0).det + s * E.det := by
    intro s
    have hupdate :
        D s = Matrix.updateRow (D 0) k ((D 0) k + s • (fun _ : ι => (1 : R))) := by
      ext i j
      by_cases hik : i = k
      · subst i
        simp [D]
      · simp [D, hik]
    calc
      (D s).det =
          (Matrix.updateRow (D 0) k ((D 0) k + s • (fun _ : ι => (1 : R)))).det := by
            rw [hupdate]
      _ = (Matrix.updateRow (D 0) k ((D 0) k)).det +
          (Matrix.updateRow (D 0) k (s • (fun _ : ι => (1 : R)))).det := by
            rw [Matrix.det_updateRow_add]
      _ = (D 0).det + s * E.det := by
            rw [Matrix.updateRow_eq_self]
            rw [Matrix.det_updateRow_smul]
  have hD0 : (D 0).det = A.det := by
    simpa [J] using (hM 0).symm
  have hD1 : (D 1).det = (A + J).det := by
    simpa using (hM 1).symm
  calc
    (A + r • J).det = (D r).det := hM r
    _ = (D 0).det + r * E.det := hD r
    _ = A.det + r * ((A + J).det - A.det) := by
          have hD1' : (A + J).det = (D 0).det + E.det := by
            rw [← hD1, hD]
            ring
          rw [hD1', hD0]
          ring
    _ = A.det + r * ((A + (Matrix.replicateCol Unit (fun _ : ι => (1 : R)) *
        Matrix.replicateRow Unit (fun _ : ι => (1 : R)))).det - A.det) := by
          rfl

lemma mul_replicateCol_eq_replicateCol_mulVec
    {m : Nat} (A : Matrix (Fin m) (Fin m) Complex) (u : Fin m → Complex) :
    A * Matrix.replicateCol Unit u = Matrix.replicateCol Unit (A.mulVec u) := by
  ext i j
  simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]

lemma replicateRow_mul_eq_replicateRow_vecMul
    {m : Nat} (u : Fin m → Complex) (A : Matrix (Fin m) (Fin m) Complex) :
    Matrix.replicateRow Unit u * A = Matrix.replicateRow Unit (Matrix.vecMul u A) := by
  ext i j
  simp [Matrix.mul_apply, Matrix.vecMul, dotProduct]

lemma vecMul_eq_neg_mulVec_of_transpose_eq_neg_complex
    {m : Nat} (A : Matrix (Fin m) (Fin m) Complex)
    (hA : A.transpose = -A) (v : Fin m → Complex) :
    Matrix.vecMul v A = -(A.mulVec v) := by
  calc
    Matrix.vecMul v A = A.transpose.mulVec v := by
      rw [Matrix.mulVec_transpose]
    _ = (-A).mulVec v := by rw [hA]
    _ = -(A.mulVec v) := by rw [Matrix.neg_mulVec]

lemma vecMul_nonsing_inv_eq_neg_mulVec_of_transpose_eq_neg_complex
    {m : Nat} (A : Matrix (Fin m) (Fin m) Complex) [Invertible A]
    (hA : A.transpose = -A) (v : Fin m → Complex) :
    Matrix.vecMul v A⁻¹ = -(A⁻¹.mulVec v) := by
  exact vecMul_eq_neg_mulVec_of_transpose_eq_neg_complex A⁻¹
    (nonsing_inv_transpose_eq_neg_of_transpose_eq_neg_complex A hA) v

lemma skew_rankOne_update_mul_inv_add_rankOne_eq_one_complex
    {m : Nat} (A : Matrix (Fin m) (Fin m) Complex) [Invertible A]
    (hA : A.transpose = -A) (v : Fin m → Complex) :
    (A + Matrix.vecMulVec v v) *
      (A⁻¹ + Matrix.vecMulVec (A⁻¹.mulVec v) (A⁻¹.mulVec v)) = 1 := by
  let w : Fin m → Complex := A⁻¹.mulVec v
  have hAw : A.mulVec w = v := by
    simp [w, Matrix.mulVec_mulVec, Matrix.mul_inv_of_invertible]
  have hvAinv : Matrix.vecMul v A⁻¹ = -w := by
    simpa [w] using vecMul_nonsing_inv_eq_neg_mulVec_of_transpose_eq_neg_complex A hA v
  have hquad : dotProduct v w = 0 := by
    simpa [w] using dotProduct_nonsing_inv_mulVec_self_eq_zero_of_transpose_eq_neg_complex A hA v
  calc
    (A + Matrix.vecMulVec v v) * (A⁻¹ + Matrix.vecMulVec w w)
        = A * A⁻¹ + A * Matrix.vecMulVec w w +
            Matrix.vecMulVec v v * A⁻¹ + Matrix.vecMulVec v v * Matrix.vecMulVec w w := by
          rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add]
          abel_nf
    _ = 1 + Matrix.vecMulVec v w + Matrix.vecMulVec v (-w) +
          Matrix.vecMulVec v ((0 : Complex) • w) := by
          rw [Matrix.mul_inv_of_invertible]
          rw [Matrix.mul_vecMulVec, hAw]
          rw [Matrix.vecMulVec_mul, hvAinv]
          rw [Matrix.vecMulVec_mul_vecMulVec, hquad]
    _ = 1 := by
          ext i j
          simp

lemma inv_add_rankOne_mul_skew_rankOne_update_eq_one_complex
    {m : Nat} (A : Matrix (Fin m) (Fin m) Complex) [Invertible A]
    (hA : A.transpose = -A) (v : Fin m → Complex) :
    (A⁻¹ + Matrix.vecMulVec (A⁻¹.mulVec v) (A⁻¹.mulVec v)) *
      (A + Matrix.vecMulVec v v) = 1 := by
  let w : Fin m → Complex := A⁻¹.mulVec v
  have hAw : A.mulVec w = v := by
    simp [w, Matrix.mulVec_mulVec, Matrix.mul_inv_of_invertible]
  have hwA : Matrix.vecMul w A = -v := by
    calc
      Matrix.vecMul w A = A.transpose.mulVec w := by rw [Matrix.mulVec_transpose]
      _ = (-A).mulVec w := by rw [hA]
      _ = -(A.mulVec w) := by rw [Matrix.neg_mulVec]
      _ = -v := by rw [hAw]
  have hquad : dotProduct w v = 0 := by
    rw [dotProduct_comm]
    simpa [w] using dotProduct_nonsing_inv_mulVec_self_eq_zero_of_transpose_eq_neg_complex A hA v
  calc
    (A⁻¹ + Matrix.vecMulVec w w) * (A + Matrix.vecMulVec v v)
        = A⁻¹ * A + A⁻¹ * Matrix.vecMulVec v v +
            Matrix.vecMulVec w w * A + Matrix.vecMulVec w w * Matrix.vecMulVec v v := by
          rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add]
          abel_nf
    _ = 1 + Matrix.vecMulVec w v + Matrix.vecMulVec w (-v) +
          Matrix.vecMulVec w ((0 : Complex) • v) := by
          rw [Matrix.inv_mul_of_invertible]
          rw [Matrix.mul_vecMulVec]
          change 1 + Matrix.vecMulVec w v + Matrix.vecMulVec w w * A +
              Matrix.vecMulVec w w * Matrix.vecMulVec v v =
            1 + Matrix.vecMulVec w v + Matrix.vecMulVec w (-v) +
              Matrix.vecMulVec w ((0 : Complex) • v)
          rw [Matrix.vecMulVec_mul, hwA]
          rw [Matrix.vecMulVec_mul_vecMulVec, hquad]
    _ = 1 := by
          ext i j
          simp

/-- The `2 × 2` skew block with upper-right entry `d`. -/
def skewTwoByTwo (d : Complex) : Matrix (Fin 2) (Fin 2) Complex :=
  fun i j => if i = j then 0 else if i = 0 then d else -d

lemma det_skewTwoByTwo (d : Complex) :
    (skewTwoByTwo d).det = d ^ 2 := by
  rw [Matrix.det_fin_two]
  norm_num [skewTwoByTwo]
  ring

lemma toBlocks₂₂_nonsing_inv_eq_skewTwoByTwo_of_transpose_eq_neg_complex
    {m : Nat} (A : Matrix (Fin m ⊕ Fin 2) (Fin m ⊕ Fin 2) Complex)
    [Invertible A] (hA : A.transpose = -A) (d : Complex)
    (hd : A⁻¹.toBlocks₂₂ 0 1 = d) :
    A⁻¹.toBlocks₂₂ = skewTwoByTwo d := by
  have hW : (A⁻¹).transpose = -A⁻¹ :=
    nonsing_inv_transpose_eq_neg_of_transpose_eq_neg_complex' A hA
  ext i j
  fin_cases i <;> fin_cases j
  · exact diagonal_eq_zero_of_transpose_eq_neg_complex' A⁻¹ hW (Sum.inr 0)
  · simpa using hd
  · have h := congrFun (congrFun hW (Sum.inr (0 : Fin 2))) (Sum.inr (1 : Fin 2))
    have hentry : A⁻¹.toBlocks₂₂ 1 0 = -A⁻¹.toBlocks₂₂ 0 1 := by
      simpa [Matrix.transpose_apply, Matrix.toBlocks₂₂] using h
    simp [skewTwoByTwo, hentry, hd]
  · exact diagonal_eq_zero_of_transpose_eq_neg_complex' A⁻¹ hW (Sum.inr 1)

lemma det_topLeft_block_of_inv_bottomRight_skew_det_one_complex
    {m : Nat} (A : Matrix (Fin m ⊕ Fin 2) (Fin m ⊕ Fin 2) Complex)
    (hdetA : A.det = 1) (d : Complex)
    (hD : A⁻¹.toBlocks₂₂ = skewTwoByTwo d) (hd : d * d = 1) :
    A.toBlocks₁₁.det = 1 := by
  let W : Matrix (Fin m ⊕ Fin 2) (Fin m ⊕ Fin 2) Complex := A⁻¹
  let WB : Matrix (Fin m ⊕ Fin 2) (Fin m ⊕ Fin 2) Complex :=
    Matrix.fromBlocks W.toBlocks₁₁ W.toBlocks₁₂ W.toBlocks₂₁ W.toBlocks₂₂
  have hWB : WB = W := by
    simpa [WB] using Matrix.fromBlocks_toBlocks W
  have hAunit : IsUnit A.det := by
    rw [hdetA]
    exact isUnit_one
  have hdetW : W.det = 1 := by
    have h := Matrix.det_nonsing_inv_mul_det A hAunit
    rw [hdetA] at h
    simpa [W] using h
  have hDdet : W.toBlocks₂₂.det = 1 := by
    rw [show W.toBlocks₂₂ = skewTwoByTwo d by simpa [W] using hD]
    rw [det_skewTwoByTwo, pow_two]
    exact hd
  have hDunit : IsUnit W.toBlocks₂₂.det := by
    rw [hDdet]
    exact isUnit_one
  letI : Invertible W.toBlocks₂₂.det := hDunit.invertible
  letI : Invertible W.toBlocks₂₂ := Matrix.invertibleOfDetInvertible W.toBlocks₂₂
  have hWunit : IsUnit W.det := by
    rw [hdetW]
    exact isUnit_one
  letI : Invertible W := Matrix.invertibleOfIsUnitDet W hWunit
  letI : Invertible WB := Invertible.copy (inferInstanceAs (Invertible W)) WB hWB
  let S : Matrix (Fin m) (Fin m) Complex :=
    W.toBlocks₁₁ - W.toBlocks₁₂ * ⅟W.toBlocks₂₂ * W.toBlocks₂₁
  letI : Invertible S := by
    dsimp [S]
    exact Matrix.invertibleOfFromBlocks₂₂Invertible
      W.toBlocks₁₁ W.toBlocks₁₂ W.toBlocks₂₁ W.toBlocks₂₂
  have hdetS : S.det = 1 := by
    have hdetBlocks :=
      Matrix.det_fromBlocks₂₂ W.toBlocks₁₁ W.toBlocks₁₂ W.toBlocks₂₁ W.toBlocks₂₂
    rw [Matrix.fromBlocks_toBlocks W] at hdetBlocks
    rw [hdetW, hDdet] at hdetBlocks
    simpa [S] using hdetBlocks.symm
  have htop : A.toBlocks₁₁ = S⁻¹ := by
    have hwinv : W⁻¹ = A := by
      simpa [W] using Matrix.nonsing_inv_nonsing_inv A hAunit
    have hformula0 :=
      Matrix.invOf_fromBlocks₂₂_eq W.toBlocks₁₁ W.toBlocks₁₂ W.toBlocks₂₁ W.toBlocks₂₂
    have hformulaWB : ⅟WB =
        Matrix.fromBlocks (⅟S) (-(⅟S * W.toBlocks₁₂ * ⅟W.toBlocks₂₂))
          (-(⅟W.toBlocks₂₂ * W.toBlocks₂₁ * ⅟S))
          (⅟W.toBlocks₂₂ + ⅟W.toBlocks₂₂ * W.toBlocks₂₁ *
            ⅟S * W.toBlocks₁₂ * ⅟W.toBlocks₂₂) := by
      simpa [WB, S] using hformula0
    rw [Matrix.invOf_eq_nonsing_inv WB] at hformulaWB
    have hformula : W⁻¹ =
        Matrix.fromBlocks S⁻¹ (-(S⁻¹ * W.toBlocks₁₂ * W.toBlocks₂₂⁻¹))
          (-(W.toBlocks₂₂⁻¹ * W.toBlocks₂₁ * S⁻¹))
          (W.toBlocks₂₂⁻¹ + W.toBlocks₂₂⁻¹ * W.toBlocks₂₁ *
            S⁻¹ * W.toBlocks₁₂ * W.toBlocks₂₂⁻¹) := by
      simpa [hWB, S, Matrix.invOf_eq_nonsing_inv] using hformulaWB
    have h11 := congrArg Matrix.toBlocks₁₁ hformula
    simpa [S, hwinv] using h11
  rw [htop]
  have hSunit : IsUnit S.det := by
    rw [hdetS]
    exact isUnit_one
  have hdetSinv := Matrix.det_nonsing_inv_mul_det S hSunit
  rw [hdetS] at hdetSinv
  simpa using hdetSinv

lemma topLeft_inv_mulVec_one_eq_gamma_of_inverse_block_data_complex
    {m : Nat} (A : Matrix (Fin m ⊕ Fin 2) (Fin m ⊕ Fin 2) Complex)
    [Invertible A] [Invertible A.toBlocks₁₁]
    (i : Fin m) (d r : Complex)
    (hD : A⁻¹.toBlocks₂₂ = skewTwoByTwo d)
    (hd : d * d = 1)
    (hU0 : A⁻¹.toBlocks₁₂ i 0 = r)
    (hU1 : A⁻¹.toBlocks₁₂ i 1 = d) :
    let gamma : Fin m ⊕ Fin 2 → Complex := A⁻¹.mulVec (fun _ => (1 : Complex))
    A.toBlocks₁₁⁻¹.mulVec (fun _ : Fin m => (1 : Complex)) i =
      gamma (Sum.inl i) - gamma (Sum.inr 0) + (r * d) * gamma (Sum.inr 1) := by
  dsimp only
  let W : Matrix (Fin m ⊕ Fin 2) (Fin m ⊕ Fin 2) Complex := A⁻¹
  let H : Matrix (Fin m) (Fin m) Complex := A.toBlocks₁₁
  let E : Matrix (Fin m) (Fin 2) Complex := A.toBlocks₁₂
  let U : Matrix (Fin m) (Fin 2) Complex := W.toBlocks₁₂
  let D : Matrix (Fin 2) (Fin 2) Complex := W.toBlocks₂₂
  let Q : Matrix (Fin m) (Fin 2) Complex := H⁻¹ * E
  let gamma : Fin m ⊕ Fin 2 → Complex := W.mulVec (fun _ => (1 : Complex))
  let gammaTop : Fin m → Complex := gamma ∘ Sum.inl
  let gammaBot : Fin 2 → Complex := gamma ∘ Sum.inr
  have htopRight : H * U + E * D = 0 := by
    have hmul : A * W = 1 := by simp [W]
    have h := congrArg Matrix.toBlocks₁₂ hmul
    rw [← Matrix.fromBlocks_toBlocks A, ← Matrix.fromBlocks_toBlocks W] at h
    simpa [H, E, U, D, W, Matrix.fromBlocks_multiply] using h
  have hUplus : U + Q * D = 0 := by
    calc
      U + Q * D = H⁻¹ * (H * U + E * D) := by
        simp [Q, H, E, Matrix.mul_add, Matrix.mul_assoc]
      _ = 0 := by rw [htopRight, Matrix.mul_zero]
  have hUeq : U = -(Q * D) :=
    eq_neg_of_add_eq_zero_left hUplus
  have hD0 : D 0 0 = 0 := by simp [D, W, hD, skewTwoByTwo]
  have hD1 : D 1 1 = 0 := by simp [D, W, hD, skewTwoByTwo]
  have hD01 : D 0 1 = d := by norm_num [D, W, hD, skewTwoByTwo]
  have hD10 : D 1 0 = -d := by norm_num [D, W, hD, skewTwoByTwo]
  have hcol1 := congrFun (congrFun hUeq i) (1 : Fin 2)
  have hcol0 := congrFun (congrFun hUeq i) (0 : Fin 2)
  have hq0 : Q i 0 = -1 := by
    have htmp : d = -(Q i 0 * d) := by
      simpa [U, W, hU1, Matrix.mul_apply, hD01, hD1, Fin.sum_univ_two] using hcol1
    have hmul := congrArg (fun x : Complex => x * d) htmp
    have hmul2 : d * d = -(Q i 0 * d) * d := by
      simpa using hmul
    have htmp2 : 1 = -(Q i 0) := by
      rw [← hd, hmul2]
      calc
        -(Q i 0 * d) * d = -(Q i 0 * (d * d)) := by ring
        _ = -(Q i 0) := by rw [hd]; ring
    have hneg := congrArg Neg.neg htmp2
    simpa using hneg.symm
  have hq1 : Q i 1 = r * d := by
    have htmp : r = Q i 1 * d := by
      simpa [U, W, hU0, Matrix.mul_apply, hD0, hD10, Fin.sum_univ_two] using hcol0
    calc
      Q i 1 = Q i 1 * 1 := by ring
      _ = Q i 1 * (d * d) := by rw [hd]
      _ = r * d := by rw [← mul_assoc, ← htmp]
  have hAgamma : A.mulVec gamma = fun _ => (1 : Complex) := by
    ext j
    simp [gamma, W, Matrix.mulVec_mulVec, Matrix.mul_inv_of_invertible]
  have htop : H.mulVec gammaTop + E.mulVec gammaBot = fun _ : Fin m => (1 : Complex) := by
    ext j
    have h := congrFun hAgamma (Sum.inl j)
    rw [← Matrix.fromBlocks_toBlocks A] at h
    simpa [H, E, gammaTop, gammaBot, gamma, Matrix.fromBlocks, Matrix.mulVec, dotProduct,
      Matrix.dotProduct_block] using h
  have hrel : H⁻¹.mulVec (fun _ : Fin m => (1 : Complex)) = gammaTop + Q.mulVec gammaBot := by
    calc
      H⁻¹.mulVec (fun _ : Fin m => (1 : Complex)) =
          H⁻¹.mulVec (H.mulVec gammaTop + E.mulVec gammaBot) := by
            rw [htop]
      _ = H⁻¹.mulVec (H.mulVec gammaTop) + H⁻¹.mulVec (E.mulVec gammaBot) := by
            rw [Matrix.mulVec_add]
      _ = (H⁻¹ * H).mulVec gammaTop + H⁻¹.mulVec (E.mulVec gammaBot) := by
            rw [Matrix.mulVec_mulVec]
      _ = gammaTop + H⁻¹.mulVec (E.mulVec gammaBot) := by
            rw [Matrix.inv_mul_of_invertible, Matrix.one_mulVec]
      _ = gammaTop + Q.mulVec gammaBot := by
            rw [Matrix.mulVec_mulVec]
  have hQgamma :
      (Q.mulVec gammaBot) i =
        Q i 0 * gamma (Sum.inr 0) + Q i 1 * gamma (Sum.inr 1) := by
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, gammaBot]
  have hi := congrFun hrel i
  rw [hi, Pi.add_apply, hQgamma, hq0, hq1]
  simp [gammaTop, gamma, W]
  ring_nf

lemma det_topLeft_submatrix_eq_nonsing_inv_last_last_of_det_eq_one_complex
    {m : Nat} (A : Matrix (Fin (m + 1)) (Fin (m + 1)) Complex)
    (hdetA : A.det = 1) :
    (A.submatrix (Fin.castSucc) (Fin.castSucc)).det =
      A⁻¹ (Fin.last m) (Fin.last m) := by
  have hAunit : IsUnit A.det := by
    rw [hdetA]
    exact isUnit_one
  rw [Matrix.nonsing_inv_apply A hAunit]
  rw [Matrix.smul_apply]
  rw [Matrix.adjugate_fin_succ_eq_det_submatrix]
  simp [hdetA]

lemma det_topLeft_submatrix_eq_nonsing_inv_last_last_of_det_eq_one_complex_reindex
    {m k : Nat} (A : Matrix (Fin k) (Fin k) Complex)
    (e : Fin (m + 1) ≃ Fin k) (hdetA : A.det = 1) :
    (A.submatrix (e ∘ Fin.castSucc) (e ∘ Fin.castSucc)).det =
      A⁻¹ (e (Fin.last m)) (e (Fin.last m)) := by
  have hdetAe : (A.submatrix e e).det = 1 := by
    rw [Matrix.det_submatrix_equiv_self]
    exact hdetA
  have h := det_topLeft_submatrix_eq_nonsing_inv_last_last_of_det_eq_one_complex
    (A.submatrix e e) hdetAe
  simpa [Matrix.submatrix_submatrix, Matrix.inv_submatrix_equiv] using h

lemma nonsing_inv_reindex_rev_eq_neg_of_reindex_rev_eq_neg_complex
    {m : Nat} (A : Matrix (Fin m) (Fin m) Complex) [Invertible A]
    (hA : Matrix.reindex (Fin.revPerm : Equiv.Perm (Fin m))
      (Fin.revPerm : Equiv.Perm (Fin m)) A = -A) :
    Matrix.reindex (Fin.revPerm : Equiv.Perm (Fin m))
      (Fin.revPerm : Equiv.Perm (Fin m)) A⁻¹ = -A⁻¹ := by
  let e : Equiv.Perm (Fin m) := Fin.revPerm
  have h := congrArg (fun M : Matrix (Fin m) (Fin m) Complex => M⁻¹) hA
  have hneg : (-A)⁻¹ = -A⁻¹ := by
    letI := invertibleNeg A
    rw [← Matrix.invOf_eq_nonsing_inv (-A), invOf_neg, Matrix.invOf_eq_nonsing_inv A]
  simpa [e, Matrix.inv_reindex, hneg] using h

lemma nonsing_inv_apply_rev_rev_eq_neg_of_reindex_rev_eq_neg_complex
    {m : Nat} (A : Matrix (Fin m) (Fin m) Complex) [Invertible A]
    (hA : Matrix.reindex (Fin.revPerm : Equiv.Perm (Fin m))
      (Fin.revPerm : Equiv.Perm (Fin m)) A = -A) (i j : Fin m) :
    A⁻¹ i.rev j.rev = -A⁻¹ i j := by
  let e : Equiv.Perm (Fin m) := Fin.revPerm
  have hinv : Matrix.reindex e e A⁻¹ = -A⁻¹ := by
    simpa [e] using
      nonsing_inv_reindex_rev_eq_neg_of_reindex_rev_eq_neg_complex A hA
  have hcongr := congrFun (congrFun hinv i) j
  simpa [e, Matrix.reindex_apply, Fin.revPerm_apply, Fin.revPerm_symm] using hcongr

lemma chapmanBlock_inv_pred_last_eq_zero_one_of_mod_four_eq_three
    {p n : Nat} [Fact p.Prime] [Invertible (chapmanBlock p (n + 1))]
    (hp4 : p % 4 = 3) (hn : 0 < n) :
    (chapmanBlock p (n + 1))⁻¹
        (⟨n - 1, by omega⟩ : Fin (n + 1)) (Fin.last n) =
      (chapmanBlock p (n + 1))⁻¹
        (⟨0, by omega⟩ : Fin (n + 1)) (⟨1, by omega⟩ : Fin (n + 1)) := by
  let C : Matrix (Fin (n + 1)) (Fin (n + 1)) Complex := chapmanBlock p (n + 1)
  have hrev :
      C⁻¹
          ((⟨1, by omega⟩ : Fin (n + 1)).rev)
          ((⟨0, by omega⟩ : Fin (n + 1)).rev) =
        -C⁻¹ (⟨1, by omega⟩ : Fin (n + 1))
          (⟨0, by omega⟩ : Fin (n + 1)) := by
    exact nonsing_inv_apply_rev_rev_eq_neg_of_reindex_rev_eq_neg_complex C
      (by simpa [C] using chapmanBlock_reindex_rev_eq_neg p (n + 1) hp4)
      (⟨1, by omega⟩ : Fin (n + 1)) (⟨0, by omega⟩ : Fin (n + 1))
  have hrevOne :
      ((⟨1, by omega⟩ : Fin (n + 1)).rev) =
        (⟨n - 1, by omega⟩ : Fin (n + 1)) := by
    ext
    simp [Fin.val_rev]
  have hrevZero :
      ((⟨0, by omega⟩ : Fin (n + 1)).rev) = Fin.last n := by
    ext
    simp [Fin.last]
  rw [hrevOne, hrevZero] at hrev
  have hskewInv : C⁻¹.transpose = -C⁻¹ := by
    exact nonsing_inv_transpose_eq_neg_of_transpose_eq_neg_complex C
      (by simpa [C] using chapmanBlock_transpose_of_mod_four_eq_three p (n + 1) hp4)
  have h10 :
      C⁻¹ (⟨1, by omega⟩ : Fin (n + 1))
          (⟨0, by omega⟩ : Fin (n + 1)) =
        -C⁻¹ (⟨0, by omega⟩ : Fin (n + 1))
          (⟨1, by omega⟩ : Fin (n + 1)) := by
    have hcongr := congrFun
      (congrFun hskewInv (⟨0, by omega⟩ : Fin (n + 1)))
      (⟨1, by omega⟩ : Fin (n + 1))
    simpa using hcongr
  rw [h10] at hrev
  simpa [C] using hrev

lemma nonsing_inv_mulVec_one_rev_eq_neg_of_reindex_rev_eq_neg_complex
    {m : Nat} (A : Matrix (Fin m) (Fin m) Complex) [Invertible A]
    (hA : Matrix.reindex (Fin.revPerm : Equiv.Perm (Fin m))
      (Fin.revPerm : Equiv.Perm (Fin m)) A = -A) (i : Fin m) :
    (A⁻¹.mulVec (fun _ : Fin m => (1 : Complex))) i.rev =
      -(A⁻¹.mulVec (fun _ : Fin m => (1 : Complex))) i := by
  let e : Equiv.Perm (Fin m) := Fin.revPerm
  have hinv : Matrix.reindex e e A⁻¹ = -A⁻¹ := by
    simpa [e] using
      nonsing_inv_reindex_rev_eq_neg_of_reindex_rev_eq_neg_complex A hA
  have hentry : ∀ j : Fin m, A⁻¹ i.rev j.rev = -A⁻¹ i j := by
    intro j
    have hcongr := congrFun (congrFun hinv i) j
    simpa [e, Matrix.reindex_apply, Fin.revPerm_apply, Fin.revPerm_symm] using hcongr
  calc
    (A⁻¹.mulVec (fun _ : Fin m => (1 : Complex))) i.rev =
        ∑ j, A⁻¹ i.rev j * (1 : Complex) := by
          simp [Matrix.mulVec, dotProduct]
    _ = ∑ j : Fin m, A⁻¹ i.rev j.rev * (1 : Complex) := by
          exact (Equiv.sum_comp (Fin.revPerm : Equiv.Perm (Fin m))
            (fun j : Fin m => A⁻¹ i.rev j * (1 : Complex))).symm
    _ = ∑ j, -(A⁻¹ i j * (1 : Complex)) := by
          apply Finset.sum_congr rfl
          intro j _
          simp [hentry j]
    _ = -(A⁻¹.mulVec (fun _ : Fin m => (1 : Complex))) i := by
          simp [Matrix.mulVec, dotProduct, Finset.sum_neg_distrib]

lemma det_eq_zero_of_transpose_eq_neg_of_odd_card_complex
    {m : Nat} (A : Matrix (Fin m) (Fin m) Complex)
    (hA : A.transpose = -A) (hm : Odd m) :
    A.det = 0 := by
  have hdet : A.det = -A.det := by
    calc
      A.det = A.transpose.det := by rw [Matrix.det_transpose]
      _ = (-A).det := by rw [hA]
      _ = (-1 : Complex) ^ Fintype.card (Fin m) * A.det := by rw [Matrix.det_neg]
      _ = (-1 : Complex) ^ m * A.det := by rw [Fintype.card_fin]
      _ = -A.det := by
        rw [show (-1 : Complex) ^ m = -1 by
          exact Odd.neg_one_pow hm]
        simp
  have htwo : (2 : Complex) * A.det = 0 := by
    linear_combination hdet
  have htwo_ne : (2 : Complex) ≠ 0 := by norm_num
  exact (mul_eq_zero.mp htwo).resolve_left htwo_ne

lemma symbolMatrix_det_eq_zero_of_odd
    (p m : Nat) [Fact p.Prime] (hp4 : p % 4 = 3) (hm : Odd m) :
    (symbolMatrix p m).det = 0 :=
  det_eq_zero_of_transpose_eq_neg_of_odd_card_complex
    (symbolMatrix p m)
    (symbolMatrix_transpose_of_mod_four_eq_three p m hp4)
    hm

lemma chapmanBlock_det_eq_zero_of_odd
    (p m : Nat) [Fact p.Prime] (hp4 : p % 4 = 3) (hm : Odd m) :
    (chapmanBlock p m).det = 0 :=
  det_eq_zero_of_transpose_eq_neg_of_odd_card_complex
    (chapmanBlock p m)
    (chapmanBlock_transpose_of_mod_four_eq_three p m hp4)
    hm

end

end SunConjecture34
end SunFormalization
