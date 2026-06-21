import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Data.Complex.Basic
import Mathlib.Data.List.Enum
import SunFormalization.SunConjecture34.LinearAlgebra

set_option linter.style.header false

/-!
Block-matrix algebra used by the Pfaffian Schur-complement step.

Mathlib currently does not provide a Pfaffian API in this project, so this file
starts by formalizing the matrix-congruence calculation that underlies the
Pfaffian identity used in the paper.
-/

namespace SunFormalization
namespace SunConjecture34

noncomputable section

open Matrix

def listPfaffian {α : Type*} (f : α → α → Complex) : List α → Complex
  | [] => 1
  | x :: xs =>
      (xs.zipIdx.map fun yi =>
        (-1 : Complex) ^ yi.2 * f x yi.1 *
          listPfaffian f (xs.eraseIdx yi.2)).sum
termination_by xs => xs.length
decreasing_by
  simp_wf
  by_cases h : yi.2 < xs.length
  · have hlen := List.length_eraseIdx_add_one (l := xs) (i := yi.2) h
    omega
  · have hle : xs.length ≤ yi.2 := Nat.le_of_not_gt h
    rw [List.eraseIdx_of_length_le hle]

@[simp] lemma listPfaffian_nil {α : Type*} (f : α → α → Complex) :
    listPfaffian f [] = 1 := by
  rw [listPfaffian]

@[simp] lemma listPfaffian_singleton {α : Type*} (f : α → α → Complex)
    (x : α) :
    listPfaffian f [x] = 0 := by
  rw [listPfaffian]
  simp

@[simp] lemma listPfaffian_pair {α : Type*} (f : α → α → Complex)
    (x y : α) :
    listPfaffian f [x, y] = f x y := by
  rw [listPfaffian]
  simp

lemma listPfaffian_congr {α : Type*} (f g : α → α → Complex) :
    ∀ xs : List α,
      (∀ x ∈ xs, ∀ y ∈ xs, f x y = g x y) →
        listPfaffian f xs = listPfaffian g xs
  | [], _ => by
      simp
  | x :: tail, hfg => by
      rw [listPfaffian, listPfaffian]
      apply congrArg List.sum
      apply List.map_congr_left
      intro yi hyi
      have hy_mem : yi.1 ∈ tail := by
        rcases List.mem_zipIdx hyi with ⟨_h0, _hlt, hval⟩
        simp [hval]
      have hkernel : f x yi.1 = g x yi.1 :=
        hfg x (by simp) yi.1 (by simp [hy_mem])
      have htail :
          listPfaffian f (tail.eraseIdx yi.2) =
            listPfaffian g (tail.eraseIdx yi.2) := by
        apply listPfaffian_congr
        intro a ha b hb
        exact hfg a (List.mem_cons_of_mem x (List.eraseIdx_subset ha))
          b (List.mem_cons_of_mem x (List.eraseIdx_subset hb))
      rw [hkernel, htail]
termination_by xs _ => xs.length
decreasing_by
  simp_wf
  have hlt : yi.2 < tail.length := by
    simpa using List.snd_lt_of_mem_zipIdx hyi
  rw [List.length_eraseIdx_of_lt hlt]
  omega

lemma listPfaffian_map {α β : Type*} (f : β → β → Complex) (h : α → β) :
    ∀ xs : List α,
      listPfaffian f (xs.map h) =
        listPfaffian (fun x y => f (h x) (h y)) xs
  | [] => by
      simp
  | x :: tail => by
      rw [show List.map h (x :: tail) = h x :: List.map h tail by rfl]
      rw [listPfaffian, listPfaffian]
      rw [List.zipIdx_map]
      rw [List.map_map]
      apply congrArg List.sum
      apply List.map_congr_left
      intro yi hyi
      have hrec :
          listPfaffian f ((tail.eraseIdx yi.2).map h) =
            listPfaffian (fun x y => f (h x) (h y)) (tail.eraseIdx yi.2) :=
        listPfaffian_map f h (tail.eraseIdx yi.2)
      calc
        (-1 : Complex) ^ (Prod.map h id yi).2 * f (h x) (Prod.map h id yi).1 *
            listPfaffian f ((List.map h tail).eraseIdx (Prod.map h id yi).2) =
          (-1 : Complex) ^ yi.2 * f (h x) (h yi.1) *
            listPfaffian f ((tail.eraseIdx yi.2).map h) := by
              simp [List.eraseIdx_map]
        _ = (-1 : Complex) ^ yi.2 * f (h x) (h yi.1) *
            listPfaffian (fun x y => f (h x) (h y)) (tail.eraseIdx yi.2) := by
              rw [hrec]
termination_by xs => xs.length
decreasing_by
  simp_wf
  have hlt : yi.2 < tail.length := by
    simpa using List.snd_lt_of_mem_zipIdx hyi
  rw [List.length_eraseIdx_of_lt hlt]
  omega

lemma listPfaffian_smul_kernel {α : Type*} (c : Complex) (f : α → α → Complex) :
    ∀ xs : List α,
      listPfaffian (fun x y => c * f x y) xs =
        c ^ (xs.length / 2) * listPfaffian f xs
  | [] => by
      simp
  | x :: tail => by
      rw [listPfaffian, listPfaffian]
      let C : Complex := c ^ ((tail.length + 1) / 2)
      trans (tail.zipIdx.map fun yi =>
        C * ((-1 : Complex) ^ yi.2 * f x yi.1 *
          listPfaffian f (tail.eraseIdx yi.2))).sum
      · apply congrArg List.sum
        apply List.map_congr_left
        intro yi hyi
        have hlt : yi.2 < tail.length := by
          simpa using List.snd_lt_of_mem_zipIdx hyi
        have hlen : (tail.eraseIdx yi.2).length = tail.length - 1 :=
          List.length_eraseIdx_of_lt hlt
        have hdiv : (tail.length + 1) / 2 =
            (tail.eraseIdx yi.2).length / 2 + 1 := by
          rw [hlen]
          omega
        have hrec := listPfaffian_smul_kernel c f (tail.eraseIdx yi.2)
        rw [hrec]
        dsimp [C]
        rw [hdiv, pow_succ]
        ring
      · rw [List.sum_map_mul_left]
        simp [C]
termination_by xs => xs.length
decreasing_by
  simp_wf
  have hlt : yi.2 < tail.length := by
    simpa using List.snd_lt_of_mem_zipIdx hyi
  rw [List.length_eraseIdx_of_lt hlt]
  omega

lemma listPfaffian_neg_kernel {α : Type*} (f : α → α → Complex) (xs : List α) :
    listPfaffian (fun x y => -f x y) xs =
      (-1 : Complex) ^ (xs.length / 2) * listPfaffian f xs := by
  simpa using listPfaffian_smul_kernel (-1 : Complex) f xs

lemma listPfaffian_eq_zero_of_odd_length {α : Type*} (f : α → α → Complex) :
    ∀ xs : List α, Odd xs.length → listPfaffian f xs = 0
  | [], hodd => by
      simp at hodd
  | x :: tail, hodd => by
      rw [listPfaffian]
      apply List.sum_eq_zero
      intro term hterm
      rcases List.mem_map.mp hterm with ⟨yi, hyi, rfl⟩
      have hlt : yi.2 < tail.length := by
        simpa using List.snd_lt_of_mem_zipIdx hyi
      have htail_even : Even tail.length := by
        rw [Nat.even_iff]
        rw [Nat.odd_iff] at hodd
        simp at hodd
        omega
      have hlen : (tail.eraseIdx yi.2).length = tail.length - 1 :=
        List.length_eraseIdx_of_lt hlt
      have hodd_erase : Odd (tail.eraseIdx yi.2).length := by
        rw [hlen]
        rw [Nat.odd_iff]
        rw [Nat.even_iff] at htail_even
        omega
      have hrec :=
        listPfaffian_eq_zero_of_odd_length f (tail.eraseIdx yi.2) hodd_erase
      rw [hrec]
      ring
termination_by xs _ => xs.length
decreasing_by
  simp_wf
  have hlt : yi.2 < tail.length := by
    simpa using List.snd_lt_of_mem_zipIdx hyi
  rw [List.length_eraseIdx_of_lt hlt]
  omega

lemma listPfaffian_four {α : Type*} (f : α → α → Complex)
    (a b c d : α) :
    listPfaffian f [a, b, c, d] =
      f a b * f c d - f a c * f b d + f a d * f b c := by
  rw [listPfaffian]
  simp
  ring

lemma listPfaffian_six {α : Type*} (f : α → α → Complex)
    (a b c d e g : α) :
    listPfaffian f [a, b, c, d, e, g] =
      f a b * listPfaffian f [c, d, e, g] -
        f a c * listPfaffian f [b, d, e, g] +
        f a d * listPfaffian f [b, c, e, g] -
        f a e * listPfaffian f [b, c, d, g] +
        f a g * listPfaffian f [b, c, d, e] := by
  rw [listPfaffian]
  simp
  ring

lemma listPfaffian_six_explicit {α : Type*} (f : α → α → Complex)
    (a b c d e g : α) :
    listPfaffian f [a, b, c, d, e, g] =
      f a b * f c d * f e g -
        f a b * f c e * f d g +
        f a b * f c g * f d e -
        f a c * f b d * f e g +
        f a c * f b e * f d g -
        f a c * f b g * f d e +
        f a d * f b c * f e g -
        f a d * f b e * f c g +
        f a d * f b g * f c e -
        f a e * f b c * f d g +
        f a e * f b d * f c g -
        f a e * f b g * f c d +
        f a g * f b c * f d e -
        f a g * f b d * f c e +
        f a g * f b e * f c d := by
  rw [listPfaffian_six]
  simp [listPfaffian_four]
  ring

def twoColumnMatrix {m : Type*} (u v : m → Complex) : Matrix m (Fin 2) Complex :=
  fun i j => if j = 0 then u i else v i

lemma twoColumnMatrix_zero {m : Type*} (u v : m → Complex) (i : m) :
    twoColumnMatrix u v i 0 = u i := by
  simp [twoColumnMatrix]

lemma twoColumnMatrix_one {m : Type*} (u v : m → Complex) (i : m) :
    twoColumnMatrix u v i 1 = v i := by
  simp [twoColumnMatrix]

lemma skewTwoByTwo_transpose (d : Complex) :
    (skewTwoByTwo d).transpose = -(skewTwoByTwo d) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [skewTwoByTwo]

lemma fin_two_skew_eq_skewTwoByTwo
    (M : Matrix (Fin 2) (Fin 2) Complex)
    (hM : M.transpose = -M) (d : Complex) (hd : M 0 1 = d) :
    M = skewTwoByTwo d := by
  ext i j
  fin_cases i <;> fin_cases j
  · exact diagonal_eq_zero_of_transpose_eq_neg_complex' M hM 0
  · exact hd
  · have h := congrFun (congrFun hM (0 : Fin 2)) (1 : Fin 2)
    have hentry : M 1 0 = -M 0 1 := by
      simpa [Matrix.transpose_apply] using h
    simp [skewTwoByTwo, hentry, hd]
  · exact diagonal_eq_zero_of_transpose_eq_neg_complex' M hM 1

set_option linter.flexible false in
lemma pfaffian_schur_congruence_block
    {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (A : Matrix m m Complex) [Invertible A]
    (B : Matrix m n Complex) (D : Matrix n n Complex)
    (hskewInv : A⁻¹.transpose = -A⁻¹) :
    let S : Matrix (m ⊕ n) (m ⊕ n) Complex :=
      Matrix.fromBlocks 1 0 (B.transpose * A⁻¹) 1
    S * Matrix.fromBlocks A B (-B.transpose) D * S.transpose =
      Matrix.fromBlocks A 0 0 (D + B.transpose * A⁻¹ * B) := by
  intro S
  subst S
  have hdet : IsUnit A.det := Matrix.isUnit_det_of_invertible A
  simp [Matrix.fromBlocks_multiply, Matrix.fromBlocks_transpose, Matrix.transpose_mul,
    Matrix.transpose_transpose, Matrix.mul_assoc]
  constructor
  · rw [hskewInv]
    simp [Matrix.mul_nonsing_inv_cancel_left A B hdet]
  · rw [add_comm]

lemma pfaffian_schur_congruence_det
    {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (A : Matrix m m Complex) [Invertible A]
    (B : Matrix m n Complex) (D : Matrix n n Complex)
    (hskewInv : A⁻¹.transpose = -A⁻¹) :
    (Matrix.fromBlocks A B (-B.transpose) D).det =
      A.det * (D + B.transpose * A⁻¹ * B).det := by
  let S : Matrix (m ⊕ n) (m ⊕ n) Complex :=
    Matrix.fromBlocks 1 0 (B.transpose * A⁻¹) 1
  have hcong :
      S * Matrix.fromBlocks A B (-B.transpose) D * S.transpose =
        Matrix.fromBlocks A 0 0 (D + B.transpose * A⁻¹ * B) := by
    simpa [S] using pfaffian_schur_congruence_block A B D hskewInv
  have hSdet : S.det = 1 := by
    dsimp [S]
    rw [Matrix.det_fromBlocks_zero₁₂]
    simp
  calc
    (Matrix.fromBlocks A B (-B.transpose) D).det =
        S.det * (Matrix.fromBlocks A B (-B.transpose) D).det * S.transpose.det := by
      rw [hSdet, Matrix.det_transpose, hSdet]
      ring
    _ = (S * Matrix.fromBlocks A B (-B.transpose) D * S.transpose).det := by
      rw [Matrix.det_mul, Matrix.det_mul]
    _ = (Matrix.fromBlocks A 0 0 (D + B.transpose * A⁻¹ * B)).det := by
      rw [hcong]
    _ = A.det * (D + B.transpose * A⁻¹ * B).det := by
      rw [Matrix.det_fromBlocks_zero₂₁]

lemma two_column_schur_bottom_entry
    {m : Type*} [Fintype m]
    (A : Matrix m m Complex) (u v : m → Complex) (c : Complex) :
    (skewTwoByTwo c + (twoColumnMatrix u v).transpose * A * twoColumnMatrix u v) 0 1 =
      c + dotProduct u (A.mulVec v) := by
  calc
    (skewTwoByTwo c + (twoColumnMatrix u v).transpose * A * twoColumnMatrix u v) 0 1 =
        c + dotProduct (Matrix.vecMul u A) v := by
      simp [skewTwoByTwo, twoColumnMatrix, Matrix.mul_apply, Matrix.vecMul, dotProduct]
    _ = c + dotProduct u (A.mulVec v) := by
      rw [(Matrix.dotProduct_mulVec u A v).symm]

lemma two_column_schur_bottom_block_eq_skewTwoByTwo
    {m : Nat} (A : Matrix (Fin m) (Fin m) Complex)
    (hA : A.transpose = -A) (u v : Fin m → Complex) (c : Complex) :
    skewTwoByTwo c + (twoColumnMatrix u v).transpose * A * twoColumnMatrix u v =
      skewTwoByTwo (c + dotProduct u (A.mulVec v)) := by
  let B : Matrix (Fin m) (Fin 2) Complex := twoColumnMatrix u v
  let M : Matrix (Fin 2) (Fin 2) Complex := skewTwoByTwo c + B.transpose * A * B
  have hBskew : (B.transpose * A * B).transpose = -(B.transpose * A * B) := by
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hA]
    simp [Matrix.mul_assoc]
  have hMskew : M.transpose = -M := by
    simp [M, Matrix.transpose_add, skewTwoByTwo_transpose, hBskew]
    abel
  have hentry :
      M 0 1 = c + dotProduct u (A.mulVec v) := by
    simpa [M, B] using two_column_schur_bottom_entry A u v c
  simpa [M, B] using
    fin_two_skew_eq_skewTwoByTwo M hMskew
      (c + dotProduct u (A.mulVec v)) hentry

lemma det_two_column_schur_bottom_block
    {m : Nat} (A : Matrix (Fin m) (Fin m) Complex)
    (hA : A.transpose = -A) (u v : Fin m → Complex) (c : Complex) :
    (skewTwoByTwo c + (twoColumnMatrix u v).transpose * A * twoColumnMatrix u v).det =
      (c + dotProduct u (A.mulVec v)) ^ 2 := by
  rw [two_column_schur_bottom_block_eq_skewTwoByTwo A hA u v c]
  exact det_skewTwoByTwo (c + dotProduct u (A.mulVec v))

lemma det_two_column_skew_block_of_skew_inverse
    {m : Nat} (A : Matrix (Fin m) (Fin m) Complex) [Invertible A]
    (hskewInv : A⁻¹.transpose = -A⁻¹)
    (u v : Fin m → Complex) (c : Complex) :
    (Matrix.fromBlocks A (twoColumnMatrix u v)
      (-(twoColumnMatrix u v).transpose) (skewTwoByTwo c)).det =
        A.det * (c + dotProduct u (A⁻¹.mulVec v)) ^ 2 := by
  rw [pfaffian_schur_congruence_det A (twoColumnMatrix u v) (skewTwoByTwo c) hskewInv]
  rw [det_two_column_schur_bottom_block A⁻¹ hskewInv u v c]

lemma det_two_column_skew_block
    {m : Nat} (A : Matrix (Fin m) (Fin m) Complex) [Invertible A]
    (hA : A.transpose = -A)
    (u v : Fin m → Complex) (c : Complex) :
    (Matrix.fromBlocks A (twoColumnMatrix u v)
      (-(twoColumnMatrix u v).transpose) (skewTwoByTwo c)).det =
        A.det * (c + dotProduct u (A⁻¹.mulVec v)) ^ 2 :=
  det_two_column_skew_block_of_skew_inverse A
    (nonsing_inv_transpose_eq_neg_of_transpose_eq_neg_complex A hA) u v c

lemma skewTwoByTwo_inv_of_nonzero (d : Complex) (hd : d ≠ 0) :
    (skewTwoByTwo d)⁻¹ = skewTwoByTwo (-d⁻¹) := by
  apply Matrix.inv_eq_right_inv
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, skewTwoByTwo, Fin.sum_univ_two, hd]

lemma dotProduct_skewTwoByTwo_inv_mulVec
    (d : Complex) (hd : d ≠ 0) (u v : Fin 2 → Complex) :
    dotProduct u ((skewTwoByTwo d)⁻¹.mulVec v) =
      (-u 0 * v 1 + u 1 * v 0) / d := by
  rw [skewTwoByTwo_inv_of_nonzero d hd]
  simp [Matrix.mulVec, dotProduct, skewTwoByTwo, Fin.sum_univ_two]
  field_simp [hd]

lemma det_fin_two_skew_block_of_nonzero
    (a c : Complex) (u v : Fin 2 → Complex) (ha : a ≠ 0) :
    (Matrix.fromBlocks (skewTwoByTwo a) (twoColumnMatrix u v)
      (-(twoColumnMatrix u v).transpose) (skewTwoByTwo c)).det =
        (a * c - u 0 * v 1 + v 0 * u 1) ^ 2 := by
  have hdetUnit : IsUnit (skewTwoByTwo a).det := by
    rw [det_skewTwoByTwo]
    exact isUnit_iff_ne_zero.mpr (pow_ne_zero 2 ha)
  letI : Invertible (skewTwoByTwo a).det := hdetUnit.invertible
  letI : Invertible (skewTwoByTwo a) :=
    Matrix.invertibleOfDetInvertible (skewTwoByTwo a)
  rw [det_two_column_skew_block (skewTwoByTwo a)
    (skewTwoByTwo_transpose a) u v c]
  rw [dotProduct_skewTwoByTwo_inv_mulVec a ha u v]
  rw [det_skewTwoByTwo]
  field_simp [ha]
  ring_nf

lemma det_four_skew_block_of_nonzero
    (a01 a02 a03 a12 a13 a23 : Complex) (ha01 : a01 ≠ 0) :
    (Matrix.fromBlocks (skewTwoByTwo a01)
      (twoColumnMatrix ![a02, a12] ![a03, a13])
      (-(twoColumnMatrix ![a02, a12] ![a03, a13]).transpose)
      (skewTwoByTwo a23)).det =
        (a01 * a23 - a02 * a13 + a03 * a12) ^ 2 := by
  simpa only [Matrix.cons_val_zero, Matrix.cons_val_one] using
    det_fin_two_skew_block_of_nonzero a01 a23
      (![a02, a12]) (![a03, a13]) ha01

def skewFourByFour
    (a01 a02 a03 a12 a13 a23 : Complex) : Matrix (Fin 4) (Fin 4) Complex :=
  !![0, a01, a02, a03;
    -a01, 0, a12, a13;
    -a02, -a12, 0, a23;
    -a03, -a13, -a23, 0]

def skewFourAdjugateCandidate
    (a01 a02 a03 a12 a13 a23 : Complex) : Matrix (Fin 4) (Fin 4) Complex :=
  !![0, -a23, a13, -a12;
    a23, 0, -a03, a02;
    -a13, a03, 0, -a01;
    a12, -a02, a01, 0]

def skewFourPfaffian
    (a01 a02 a03 a12 a13 a23 : Complex) : Complex :=
  a01 * a23 - a02 * a13 + a03 * a12

lemma det_skewFourByFour
    (a01 a02 a03 a12 a13 a23 : Complex) :
    (skewFourByFour a01 a02 a03 a12 a13 a23).det =
      skewFourPfaffian a01 a02 a03 a12 a13 a23 ^ 2 := by
  rw [Matrix.det_succ_row_zero]
  rw [Fin.sum_univ_four]
  simp only [skewFourByFour, skewFourPfaffian]
  norm_num [Matrix.det_fin_three]
  simp [Fin.succAbove]
  ring_nf

lemma skewFourByFour_mul_adjugateCandidate
    (a01 a02 a03 a12 a13 a23 : Complex) :
    skewFourByFour a01 a02 a03 a12 a13 a23 *
        skewFourAdjugateCandidate a01 a02 a03 a12 a13 a23 =
      (skewFourPfaffian a01 a02 a03 a12 a13 a23) • 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [skewFourByFour, skewFourAdjugateCandidate, skewFourPfaffian,
      Matrix.mul_apply, Fin.sum_univ_four]
  all_goals ring

lemma skewFourAdjugateCandidate_mul_skewFourByFour
    (a01 a02 a03 a12 a13 a23 : Complex) :
    skewFourAdjugateCandidate a01 a02 a03 a12 a13 a23 *
        skewFourByFour a01 a02 a03 a12 a13 a23 =
      (skewFourPfaffian a01 a02 a03 a12 a13 a23) • 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [skewFourByFour, skewFourAdjugateCandidate, skewFourPfaffian,
      Matrix.mul_apply, Fin.sum_univ_four]
  all_goals ring

lemma skewFourByFour_inv_of_pfaffian_ne_zero
    (a01 a02 a03 a12 a13 a23 : Complex)
    (hpf : skewFourPfaffian a01 a02 a03 a12 a13 a23 ≠ 0) :
    (skewFourByFour a01 a02 a03 a12 a13 a23)⁻¹ =
      (skewFourPfaffian a01 a02 a03 a12 a13 a23)⁻¹ •
        skewFourAdjugateCandidate a01 a02 a03 a12 a13 a23 := by
  apply Matrix.inv_eq_right_inv
  rw [Matrix.mul_smul, skewFourByFour_mul_adjugateCandidate, smul_smul,
    inv_mul_cancel₀ hpf]
  simp

lemma dotProduct_skewFourByFour_inv_mulVec
    (a01 a02 a03 a12 a13 a23 : Complex)
    (hpf : skewFourPfaffian a01 a02 a03 a12 a13 a23 ≠ 0)
    (u v : Fin 4 → Complex) :
    dotProduct u
        ((skewFourByFour a01 a02 a03 a12 a13 a23)⁻¹.mulVec v) =
      (u 0 * (-a23 * v 1 + a13 * v 2 - a12 * v 3) +
        u 1 * (a23 * v 0 - a03 * v 2 + a02 * v 3) +
        u 2 * (-a13 * v 0 + a03 * v 1 - a01 * v 3) +
        u 3 * (a12 * v 0 - a02 * v 1 + a01 * v 2)) /
        skewFourPfaffian a01 a02 a03 a12 a13 a23 := by
  rw [skewFourByFour_inv_of_pfaffian_ne_zero a01 a02 a03 a12 a13 a23 hpf]
  simp [dotProduct, Matrix.mulVec, skewFourAdjugateCandidate, Fin.sum_univ_four,
    smul_eq_mul]
  field_simp [hpf]
  ring

end

end SunConjecture34
end SunFormalization
