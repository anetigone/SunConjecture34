import Mathlib.LinearAlgebra.Matrix.SchurComplement
import SunFormalization.SunConjecture34.Indexing

set_option linter.style.header false

/-!
Verified pieces of the linear-algebra reduction in Section 2 of the paper.

This file records the matrices `H` and `T` used in the reduction and proves
the structural facts that do not depend on the still-missing inverse/Pfaffian
data.
-/

namespace SunFormalization
namespace SunConjecture34

noncomputable section

/-- The block `H = C[{0,...,n-2},{0,...,n-2}]` from the paper. -/
def reductionH (p n : Nat) [Fact p.Prime] :
    Matrix (Fin (n - 1)) (Fin (n - 1)) Complex :=
  chapmanBlock p (n - 1)

/-- The block `T = C[{0,...,n-3},{0,...,n-3}]` from the paper. -/
def reductionT (p n : Nat) [Fact p.Prime] :
    Matrix (Fin (n - 2)) (Fin (n - 2)) Complex :=
  chapmanBlock p (n - 2)

/-- The equivalence splitting the full Chapman index set as
`{0,...,n-2} ⊔ {n-1,n}`. -/
def reductionFullBlockEquiv (n : Nat) (hn : 1 <= n) :
    Fin (n - 1) ⊕ Fin 2 ≃ Fin (n + 1) :=
  finSumFinEquiv.trans (finCongr (by omega : (n - 1) + 2 = n + 1))

/-- Chapman's full matrix, reindexed in the block order used by the reduction. -/
def reductionFullBlock (p n : Nat) [Fact p.Prime] (hn : 1 <= n) :
    Matrix (Fin (n - 1) ⊕ Fin 2) (Fin (n - 1) ⊕ Fin 2) Complex :=
  Matrix.reindex (reductionFullBlockEquiv n hn).symm
    (reductionFullBlockEquiv n hn).symm (chapmanBlock p (n + 1))

/-- The all-ones vector of a fixed finite length. -/
def oneVec (m : Nat) : Fin m → Complex :=
  fun _ => 1

@[simp]
lemma oneVec_apply (m : Nat) (i : Fin m) : oneVec m i = 1 :=
  rfl

/-- The rank-one all-ones matrix `11ᵀ`. -/
def oneRankMatrix (m : Nat) : Matrix (Fin m) (Fin m) Complex :=
  Matrix.replicateCol Unit (oneVec m) * Matrix.replicateRow Unit (oneVec m)

/-- The matrix `B = H + 11ᵀ` from the determinant reduction. -/
def reductionB (p n : Nat) [Fact p.Prime] :
    Matrix (Fin (n - 1)) (Fin (n - 1)) Complex :=
  reductionH p n + oneRankMatrix (n - 1)

/-- The vector `u = H⁻¹1` from the determinant reduction. -/
def reductionU (p n : Nat) [Fact p.Prime] : Fin (n - 1) → Complex :=
  (reductionH p n)⁻¹.mulVec (oneVec (n - 1))

/-- The Sherman--Morrison inverse candidate `H⁻¹ + uuᵀ` for `B`. -/
def reductionBInvCandidate (p n : Nat) [Fact p.Prime] :
    Matrix (Fin (n - 1)) (Fin (n - 1)) Complex :=
  (reductionH p n)⁻¹ + Matrix.vecMulVec (reductionU p n) (reductionU p n)

lemma oneRankMatrix_eq_vecMulVec (m : Nat) :
    oneRankMatrix m = Matrix.vecMulVec (oneVec m) (oneVec m) := by
  ext i j
  simp [oneRankMatrix, Matrix.mul_apply, Matrix.vecMulVec]

lemma reductionH_eq_full_submatrix (p n : Nat) [Fact p.Prime] :
    reductionH p n =
      (chapmanBlock p (n + 1)).submatrix
        (Fin.castLE (by omega : n - 1 <= n + 1))
        (Fin.castLE (by omega : n - 1 <= n + 1)) := by
  ext i j
  rfl

lemma reductionFullBlock_toBlocks₁₁ (p n : Nat) [Fact p.Prime] (hn : 1 <= n) :
    (reductionFullBlock p n hn).toBlocks₁₁ = reductionH p n := by
  ext i j
  simp [reductionFullBlock, reductionFullBlockEquiv, reductionH,
    Matrix.reindex_apply, Matrix.toBlocks₁₁, Function.comp_def]

lemma reductionFullBlock_det (p n : Nat) [Fact p.Prime] (hn : 1 <= n) :
    (reductionFullBlock p n hn).det = (chapmanBlock p (n + 1)).det := by
  simp [reductionFullBlock]

lemma reductionFullBlock_inv_toBlocks₁₂_zero_one
    (p n : Nat) [Fact p.Prime] (hn : 1 <= n) (hn2 : 2 <= n) :
    (reductionFullBlock p n hn)⁻¹.toBlocks₁₂
        (⟨0, by omega⟩ : Fin (n - 1)) 1 =
      (chapmanBlock p (n + 1))⁻¹
        (⟨0, by omega⟩ : Fin (n + 1)) (Fin.last n) := by
  rw [reductionFullBlock]
  rw [Matrix.inv_reindex]
  simp only [Matrix.toBlocks₁₂, Matrix.reindex_apply, Matrix.submatrix_apply,
    Equiv.symm_symm]
  change (chapmanBlock p (n + 1))⁻¹
      ((reductionFullBlockEquiv n hn) (Sum.inl (⟨0, by omega⟩ : Fin (n - 1))))
      ((reductionFullBlockEquiv n hn) (Sum.inr (1 : Fin 2))) =
    (chapmanBlock p (n + 1))⁻¹ (⟨0, by omega⟩ : Fin (n + 1)) (Fin.last n)
  have hrow : (reductionFullBlockEquiv n hn)
      (Sum.inl (⟨0, by omega⟩ : Fin (n - 1))) =
        (⟨0, by omega⟩ : Fin (n + 1)) := by
    ext
    simp [reductionFullBlockEquiv]
  have hcol : (reductionFullBlockEquiv n hn) (Sum.inr (1 : Fin 2)) =
      Fin.last n := by
    ext
    simp [reductionFullBlockEquiv, Fin.natAdd, Fin.last]
    omega
  rw [hrow, hcol]

lemma reductionFullBlock_inv_toBlocks₁₂_zero_zero
    (p n : Nat) [Fact p.Prime] (hn : 1 <= n) (hn2 : 2 <= n) :
    (reductionFullBlock p n hn)⁻¹.toBlocks₁₂
        (⟨0, by omega⟩ : Fin (n - 1)) 0 =
      (chapmanBlock p (n + 1))⁻¹
        (⟨0, by omega⟩ : Fin (n + 1))
        (⟨n - 1, by omega⟩ : Fin (n + 1)) := by
  rw [reductionFullBlock]
  rw [Matrix.inv_reindex]
  simp only [Matrix.toBlocks₁₂, Matrix.reindex_apply, Matrix.submatrix_apply,
    Equiv.symm_symm]
  change (chapmanBlock p (n + 1))⁻¹
      ((reductionFullBlockEquiv n hn) (Sum.inl (⟨0, by omega⟩ : Fin (n - 1))))
      ((reductionFullBlockEquiv n hn) (Sum.inr (0 : Fin 2))) =
    (chapmanBlock p (n + 1))⁻¹ (⟨0, by omega⟩ : Fin (n + 1))
      (⟨n - 1, by omega⟩ : Fin (n + 1))
  have hrow : (reductionFullBlockEquiv n hn)
      (Sum.inl (⟨0, by omega⟩ : Fin (n - 1))) =
        (⟨0, by omega⟩ : Fin (n + 1)) := by
    ext
    simp [reductionFullBlockEquiv]
  have hcol : (reductionFullBlockEquiv n hn) (Sum.inr (0 : Fin 2)) =
      (⟨n - 1, by omega⟩ : Fin (n + 1)) := by
    ext
    simp [reductionFullBlockEquiv, Fin.natAdd]
  rw [hrow, hcol]

lemma reductionFullBlock_inv_toBlocks₂₂_zero_one
    (p n : Nat) [Fact p.Prime] (hn : 1 <= n) :
    (reductionFullBlock p n hn)⁻¹.toBlocks₂₂ 0 1 =
      (chapmanBlock p (n + 1))⁻¹
        (⟨n - 1, by omega⟩ : Fin (n + 1)) (Fin.last n) := by
  rw [reductionFullBlock]
  rw [Matrix.inv_reindex]
  simp only [Matrix.toBlocks₂₂, Matrix.reindex_apply, Matrix.submatrix_apply,
    Equiv.symm_symm]
  change (chapmanBlock p (n + 1))⁻¹
      ((reductionFullBlockEquiv n hn) (Sum.inr (0 : Fin 2)))
      ((reductionFullBlockEquiv n hn) (Sum.inr (1 : Fin 2))) =
    (chapmanBlock p (n + 1))⁻¹ (⟨n - 1, by omega⟩ : Fin (n + 1)) (Fin.last n)
  have hrow : (reductionFullBlockEquiv n hn) (Sum.inr (0 : Fin 2)) =
      (⟨n - 1, by omega⟩ : Fin (n + 1)) := by
    ext
    simp [reductionFullBlockEquiv, Fin.natAdd]
  have hcol : (reductionFullBlockEquiv n hn) (Sum.inr (1 : Fin 2)) =
      Fin.last n := by
    ext
    simp [reductionFullBlockEquiv, Fin.natAdd, Fin.last]
    omega
  rw [hrow, hcol]

lemma chapmanBlock_pred_last_eq_zero_last_of_zero_one_eq_zero_last
    {p n : Nat} [Fact p.Prime] [Invertible (chapmanBlock p (n + 1))]
    (hp4 : p % 4 = 3) (hn : 0 < n)
    (hentry :
      (chapmanBlock p (n + 1))⁻¹
          (⟨0, by omega⟩ : Fin (n + 1)) (⟨1, by omega⟩ : Fin (n + 1)) =
        (chapmanBlock p (n + 1))⁻¹
          (⟨0, by omega⟩ : Fin (n + 1)) (Fin.last n)) :
    (chapmanBlock p (n + 1))⁻¹
        (⟨n - 1, by omega⟩ : Fin (n + 1)) (Fin.last n) =
      (chapmanBlock p (n + 1))⁻¹
        (⟨0, by omega⟩ : Fin (n + 1)) (Fin.last n) := by
  rw [chapmanBlock_inv_pred_last_eq_zero_one_of_mod_four_eq_three hp4 hn]
  exact hentry

lemma chapmanBlock_half_pred_last_eq_zero_last_of_zero_one_eq_zero_last
    {p : Nat} [Fact p.Prime] (hp7 : 7 <= p) (hp4 : p % 4 = 3)
    (hdetC : (chapmanBlock p (p / 2 + 1)).det = 1)
    (hentry :
      (chapmanBlock p (p / 2 + 1))⁻¹
          (⟨0, by omega⟩ : Fin (p / 2 + 1))
          (⟨1, by omega⟩ : Fin (p / 2 + 1)) =
        (chapmanBlock p (p / 2 + 1))⁻¹
          (⟨0, by omega⟩ : Fin (p / 2 + 1)) (Fin.last (p / 2))) :
    (chapmanBlock p (p / 2 + 1))⁻¹
        (⟨p / 2 - 1, by omega⟩ : Fin (p / 2 + 1)) (Fin.last (p / 2)) =
      (chapmanBlock p (p / 2 + 1))⁻¹
        (⟨0, by omega⟩ : Fin (p / 2 + 1)) (Fin.last (p / 2)) := by
  have hCunit : IsUnit (chapmanBlock p (p / 2 + 1)).det := by
    rw [hdetC]
    exact isUnit_one
  letI : Invertible (chapmanBlock p (p / 2 + 1)).det := hCunit.invertible
  letI : Invertible (chapmanBlock p (p / 2 + 1)) :=
    Matrix.invertibleOfDetInvertible (chapmanBlock p (p / 2 + 1))
  exact chapmanBlock_pred_last_eq_zero_last_of_zero_one_eq_zero_last
    (p := p) (n := p / 2) hp4 (by omega : 0 < p / 2) hentry

lemma reductionFullBlock_entry_eq_of_chapmanBlock_zero_one_eq_zero_last
    {p n : Nat} [Fact p.Prime] (hp4 : p % 4 = 3)
    (hn1 : 1 <= n) (hn2 : 2 <= n)
    (hdetC : (chapmanBlock p (n + 1)).det = 1)
    (hentry :
      (chapmanBlock p (n + 1))⁻¹
          (⟨0, by omega⟩ : Fin (n + 1)) (⟨1, by omega⟩ : Fin (n + 1)) =
        (chapmanBlock p (n + 1))⁻¹
          (⟨0, by omega⟩ : Fin (n + 1)) (Fin.last n)) :
    (reductionFullBlock p n hn1)⁻¹.toBlocks₂₂ 0 1 =
      (reductionFullBlock p n hn1)⁻¹.toBlocks₁₂
        (⟨0, by omega⟩ : Fin (n - 1)) 1 := by
  have hCunit : IsUnit (chapmanBlock p (n + 1)).det := by
    rw [hdetC]
    exact isUnit_one
  letI : Invertible (chapmanBlock p (n + 1)).det := hCunit.invertible
  letI : Invertible (chapmanBlock p (n + 1)) :=
    Matrix.invertibleOfDetInvertible (chapmanBlock p (n + 1))
  rw [reductionFullBlock_inv_toBlocks₂₂_zero_one p n hn1]
  rw [reductionFullBlock_inv_toBlocks₁₂_zero_one p n hn1 hn2]
  exact chapmanBlock_pred_last_eq_zero_last_of_zero_one_eq_zero_last
    (p := p) (n := n) hp4 (by omega : 0 < n) hentry

lemma reductionFullBlock_half_entry_eq_of_chapmanBlock_zero_one_eq_zero_last
    {p : Nat} [Fact p.Prime] (hp7 : 7 <= p) (hp4 : p % 4 = 3)
    (hdetC : (chapmanBlock p (p / 2 + 1)).det = 1)
    (hentry :
      (chapmanBlock p (p / 2 + 1))⁻¹
          (⟨0, by omega⟩ : Fin (p / 2 + 1))
          (⟨1, by omega⟩ : Fin (p / 2 + 1)) =
        (chapmanBlock p (p / 2 + 1))⁻¹
          (⟨0, by omega⟩ : Fin (p / 2 + 1)) (Fin.last (p / 2))) :
    (reductionFullBlock p (p / 2) (by omega : 1 <= p / 2))⁻¹.toBlocks₂₂ 0 1 =
      (reductionFullBlock p (p / 2) (by omega : 1 <= p / 2))⁻¹.toBlocks₁₂
        (⟨0, by omega⟩ : Fin (p / 2 - 1)) 1 := by
  exact reductionFullBlock_entry_eq_of_chapmanBlock_zero_one_eq_zero_last
    (p := p) (n := p / 2) hp4
    (by omega : 1 <= p / 2) (by omega : 2 <= p / 2)
    hdetC hentry

lemma reductionFullBlock_inv_mulVec_one_inr_one
    (p n : Nat) [Fact p.Prime] (hn : 1 <= n) :
    ((reductionFullBlock p n hn)⁻¹.mulVec
        (fun _ : Fin (n - 1) ⊕ Fin 2 => (1 : Complex))) (Sum.inr (1 : Fin 2)) =
      ((chapmanBlock p (n + 1))⁻¹.mulVec
        (fun _ : Fin (n + 1) => (1 : Complex))) (Fin.last n) := by
  rw [reductionFullBlock]
  rw [Matrix.inv_reindex]
  rw [Matrix.reindex_apply]
  rw [Matrix.submatrix_mulVec_equiv]
  change ((chapmanBlock p (n + 1))⁻¹.mulVec
      ((fun _ : Fin (n - 1) ⊕ Fin 2 => (1 : Complex)) ∘
        (reductionFullBlockEquiv n hn).symm))
      ((reductionFullBlockEquiv n hn) (Sum.inr (1 : Fin 2))) =
    ((chapmanBlock p (n + 1))⁻¹.mulVec
      (fun _ : Fin (n + 1) => (1 : Complex))) (Fin.last n)
  have hone : ((fun _ : Fin (n - 1) ⊕ Fin 2 => (1 : Complex)) ∘
        (reductionFullBlockEquiv n hn).symm) =
      (fun _ : Fin (n + 1) => (1 : Complex)) := by
    rfl
  rw [hone]
  have hidx : (reductionFullBlockEquiv n hn) (Sum.inr (1 : Fin 2)) =
      Fin.last n := by
    ext
    simp [reductionFullBlockEquiv, Fin.natAdd, Fin.last]
    omega
  rw [hidx]

lemma reductionFullBlock_inv_mulVec_one_inr_zero
    (p n : Nat) [Fact p.Prime] (hn : 1 <= n) :
    ((reductionFullBlock p n hn)⁻¹.mulVec
        (fun _ : Fin (n - 1) ⊕ Fin 2 => (1 : Complex))) (Sum.inr (0 : Fin 2)) =
      ((chapmanBlock p (n + 1))⁻¹.mulVec
        (fun _ : Fin (n + 1) => (1 : Complex)))
        (⟨n - 1, by omega⟩ : Fin (n + 1)) := by
  rw [reductionFullBlock]
  rw [Matrix.inv_reindex]
  rw [Matrix.reindex_apply]
  rw [Matrix.submatrix_mulVec_equiv]
  change ((chapmanBlock p (n + 1))⁻¹.mulVec
      ((fun _ : Fin (n - 1) ⊕ Fin 2 => (1 : Complex)) ∘
        (reductionFullBlockEquiv n hn).symm))
      ((reductionFullBlockEquiv n hn) (Sum.inr (0 : Fin 2))) =
    ((chapmanBlock p (n + 1))⁻¹.mulVec
      (fun _ : Fin (n + 1) => (1 : Complex)))
        (⟨n - 1, by omega⟩ : Fin (n + 1))
  have hone : ((fun _ : Fin (n - 1) ⊕ Fin 2 => (1 : Complex)) ∘
        (reductionFullBlockEquiv n hn).symm) =
      (fun _ : Fin (n + 1) => (1 : Complex)) := by
    rfl
  rw [hone]
  have hidx : (reductionFullBlockEquiv n hn) (Sum.inr (0 : Fin 2)) =
      (⟨n - 1, by omega⟩ : Fin (n + 1)) := by
    ext
    simp [reductionFullBlockEquiv, Fin.natAdd]
  rw [hidx]

lemma reductionFullBlock_inv_mulVec_one_inl_zero
    (p n : Nat) [Fact p.Prime] (hn : 1 <= n) (hn2 : 2 <= n) :
    ((reductionFullBlock p n hn)⁻¹.mulVec
        (fun _ : Fin (n - 1) ⊕ Fin 2 => (1 : Complex)))
        (Sum.inl (⟨0, by omega⟩ : Fin (n - 1))) =
      ((chapmanBlock p (n + 1))⁻¹.mulVec
        (fun _ : Fin (n + 1) => (1 : Complex))) (0 : Fin (n + 1)) := by
  rw [reductionFullBlock]
  rw [Matrix.inv_reindex]
  rw [Matrix.reindex_apply]
  rw [Matrix.submatrix_mulVec_equiv]
  change ((chapmanBlock p (n + 1))⁻¹.mulVec
      ((fun _ : Fin (n - 1) ⊕ Fin 2 => (1 : Complex)) ∘
        (reductionFullBlockEquiv n hn).symm))
      ((reductionFullBlockEquiv n hn) (Sum.inl (⟨0, by omega⟩ : Fin (n - 1)))) =
    ((chapmanBlock p (n + 1))⁻¹.mulVec
      (fun _ : Fin (n + 1) => (1 : Complex))) (0 : Fin (n + 1))
  have hone : ((fun _ : Fin (n - 1) ⊕ Fin 2 => (1 : Complex)) ∘
        (reductionFullBlockEquiv n hn).symm) =
      (fun _ : Fin (n + 1) => (1 : Complex)) := by
    rfl
  rw [hone]
  have hidx : (reductionFullBlockEquiv n hn)
      (Sum.inl (⟨0, by omega⟩ : Fin (n - 1))) = (0 : Fin (n + 1)) := by
    ext
    simp [reductionFullBlockEquiv]
  rw [hidx]

lemma reductionFullBlock_transpose_eq_neg
    (p n : Nat) [Fact p.Prime] (hn : 1 <= n) (hp4 : p % 4 = 3) :
    (reductionFullBlock p n hn).transpose = -(reductionFullBlock p n hn) := by
  rw [reductionFullBlock, Matrix.transpose_reindex,
    chapmanBlock_transpose_of_mod_four_eq_three p (n + 1) hp4]
  ext i j
  rfl

lemma reductionFullBlock_inv_toBlocks₂₂_eq_skewTwoByTwo
    (p n : Nat) [Fact p.Prime] (hn : 1 <= n) (hp4 : p % 4 = 3)
    (hdetC : (chapmanBlock p (n + 1)).det = 1) (d : Complex)
    (hdEntry : (reductionFullBlock p n hn)⁻¹.toBlocks₂₂ 0 1 = d) :
    (reductionFullBlock p n hn)⁻¹.toBlocks₂₂ = skewTwoByTwo d := by
  let A := reductionFullBlock p n hn
  have hdetA : A.det = 1 := by
    rw [show A.det = (chapmanBlock p (n + 1)).det by
      simp [A, reductionFullBlock_det]]
    exact hdetC
  have hAunit : IsUnit A.det := by
    rw [hdetA]
    exact isUnit_one
  letI : Invertible A.det := hAunit.invertible
  letI : Invertible A := Matrix.invertibleOfDetInvertible A
  exact toBlocks₂₂_nonsing_inv_eq_skewTwoByTwo_of_transpose_eq_neg_complex
    A (by simpa [A] using reductionFullBlock_transpose_eq_neg p n hn hp4) d
    (by simpa [A] using hdEntry)

lemma reductionH_det_eq_one_of_full_inverse_bottomRight_skew
    (p n : Nat) [Fact p.Prime] (hn : 1 <= n)
    (hdetC : (chapmanBlock p (n + 1)).det = 1) (d : Complex)
    (hD : (reductionFullBlock p n hn)⁻¹.toBlocks₂₂ = skewTwoByTwo d)
    (hd : d * d = 1) :
    (reductionH p n).det = 1 := by
  have hdetA : (reductionFullBlock p n hn).det = 1 := by
    rw [reductionFullBlock_det p n hn, hdetC]
  have h := det_topLeft_block_of_inv_bottomRight_skew_det_one_complex
    (reductionFullBlock p n hn) hdetA d hD hd
  rwa [reductionFullBlock_toBlocks₁₁ p n hn] at h

lemma reductionU_eq_block_gamma_of_inverse_block_data
    (p n : Nat) [Fact p.Prime] [Invertible (reductionH p n)] (hn : 1 <= n)
    (hdetC : (chapmanBlock p (n + 1)).det = 1) (i : Fin (n - 1))
    (d r : Complex)
    (hD : (reductionFullBlock p n hn)⁻¹.toBlocks₂₂ = skewTwoByTwo d)
    (hd : d * d = 1)
    (hU0 : (reductionFullBlock p n hn)⁻¹.toBlocks₁₂ i 0 = r)
    (hU1 : (reductionFullBlock p n hn)⁻¹.toBlocks₁₂ i 1 = d) :
    let gamma : Fin (n - 1) ⊕ Fin 2 → Complex :=
      (reductionFullBlock p n hn)⁻¹.mulVec (fun _ => (1 : Complex))
    reductionU p n i =
      gamma (Sum.inl i) - gamma (Sum.inr 0) + (r * d) * gamma (Sum.inr 1) := by
  let A := reductionFullBlock p n hn
  have hdetA : A.det = 1 := by
    rw [show A.det = (chapmanBlock p (n + 1)).det by
      simp [A, reductionFullBlock_det]]
    exact hdetC
  have hAunit : IsUnit A.det := by
    rw [hdetA]
    exact isUnit_one
  letI : Invertible A.det := hAunit.invertible
  letI : Invertible A := Matrix.invertibleOfDetInvertible A
  have htop : A.toBlocks₁₁ = reductionH p n := by
    simpa [A] using reductionFullBlock_toBlocks₁₁ p n hn
  letI : Invertible A.toBlocks₁₁ := by
    rw [htop]
    infer_instance
  have h := topLeft_inv_mulVec_one_eq_gamma_of_inverse_block_data_complex
    A i d r (by simpa [A] using hD) hd
    (by simpa [A] using hU0) (by simpa [A] using hU1)
  simpa [A, reductionU, oneVec, htop] using h

lemma reductionT_eq_reductionH_submatrix (p n : Nat) [Fact p.Prime] :
    reductionT p n =
      (reductionH p n).submatrix
        (Fin.castLE (by omega : n - 2 <= n - 1))
        (Fin.castLE (by omega : n - 2 <= n - 1)) := by
  ext i j
  rfl

lemma reductionH_transpose_eq_neg
    (p n : Nat) [Fact p.Prime] (hp4 : p % 4 = 3) :
    (reductionH p n).transpose = -(reductionH p n) :=
  chapmanBlock_transpose_of_mod_four_eq_three p (n - 1) hp4

lemma reductionT_transpose_eq_neg
    (p n : Nat) [Fact p.Prime] (hp4 : p % 4 = 3) :
    (reductionT p n).transpose = -(reductionT p n) :=
  chapmanBlock_transpose_of_mod_four_eq_three p (n - 2) hp4

lemma reductionH_reindex_rev_eq_neg
    (p n : Nat) [Fact p.Prime] (hp4 : p % 4 = 3) :
    (Matrix.reindex (Fin.revPerm : Equiv.Perm (Fin (n - 1)))
        (Fin.revPerm : Equiv.Perm (Fin (n - 1))) (reductionH p n)) =
      -(reductionH p n) :=
  chapmanBlock_reindex_rev_eq_neg p (n - 1) hp4

lemma reductionT_reindex_rev_eq_neg
    (p n : Nat) [Fact p.Prime] (hp4 : p % 4 = 3) :
    (Matrix.reindex (Fin.revPerm : Equiv.Perm (Fin (n - 2)))
        (Fin.revPerm : Equiv.Perm (Fin (n - 2))) (reductionT p n)) =
      -(reductionT p n) :=
  chapmanBlock_reindex_rev_eq_neg p (n - 2) hp4

lemma reductionT_det_eq_zero {p n : Nat} [Fact p.Prime]
    (hp : p = 2 * n + 1) (hp7 : 7 <= p) (hp4 : p % 4 = 3) :
    (reductionT p n).det = 0 :=
  chapmanBlock_reductionT_det_eq_zero hp hp7 hp4

lemma odd_reductionT_half_size {p : Nat} [Fact p.Prime]
    (hp7 : 7 <= p) (hp4 : p % 4 = 3) :
    Odd (p / 2 - 2) :=
  odd_trunc_index_of_eq_two_mul_add_one_mod_four_eq_three
    (eq_two_mul_half_add_one_of_mod_four_eq_three hp4) hp7 hp4

lemma reductionT_half_det_eq_zero {p : Nat} [Fact p.Prime]
    (hp7 : 7 <= p) (hp4 : p % 4 = 3) :
    (reductionT p (p / 2)).det = 0 :=
  reductionT_det_eq_zero
    (p := p) (n := p / 2)
    (eq_two_mul_half_add_one_of_mod_four_eq_three hp4) hp7 hp4

lemma reductionH_inv_one_quadratic_zero
    (p n : Nat) [Fact p.Prime] [Invertible (reductionH p n)]
    (hp4 : p % 4 = 3) :
    dotProduct (oneVec (n - 1)) ((reductionH p n)⁻¹.mulVec (oneVec (n - 1))) = 0 :=
  dotProduct_nonsing_inv_mulVec_self_eq_zero_of_transpose_eq_neg_complex
    (reductionH p n) (reductionH_transpose_eq_neg p n hp4) (oneVec (n - 1))

lemma reductionH_inv_one_vecMul_eq_neg
    (p n : Nat) [Fact p.Prime] [Invertible (reductionH p n)]
    (hp4 : p % 4 = 3) :
    Matrix.vecMul (oneVec (n - 1)) (reductionH p n)⁻¹ =
      -((reductionH p n)⁻¹.mulVec (oneVec (n - 1))) :=
  vecMul_nonsing_inv_eq_neg_mulVec_of_transpose_eq_neg_complex
    (reductionH p n) (reductionH_transpose_eq_neg p n hp4) (oneVec (n - 1))

lemma reductionU_quadratic_zero
    (p n : Nat) [Fact p.Prime] [Invertible (reductionH p n)]
    (hp4 : p % 4 = 3) :
    dotProduct (oneVec (n - 1)) (reductionU p n) = 0 := by
  unfold reductionU
  exact reductionH_inv_one_quadratic_zero p n hp4

lemma reductionH_inv_one_vecMul_eq_neg_reductionU
    (p n : Nat) [Fact p.Prime] [Invertible (reductionH p n)]
    (hp4 : p % 4 = 3) :
    Matrix.vecMul (oneVec (n - 1)) (reductionH p n)⁻¹ = -(reductionU p n) := by
  unfold reductionU
  exact reductionH_inv_one_vecMul_eq_neg p n hp4

lemma reductionU_rev_eq_neg
    (p n : Nat) [Fact p.Prime] [Invertible (reductionH p n)]
    (hp4 : p % 4 = 3) (i : Fin (n - 1)) :
    reductionU p n i.rev = -reductionU p n i := by
  unfold reductionU oneVec
  exact nonsing_inv_mulVec_one_rev_eq_neg_of_reindex_rev_eq_neg_complex
    (reductionH p n) (reductionH_reindex_rev_eq_neg p n hp4) i

lemma reductionU_last_eq_neg_zero
    (p n : Nat) [Fact p.Prime] [Invertible (reductionH p n)]
    (hn : 3 <= n) (hp4 : p % 4 = 3) :
    reductionU p n (⟨n - 2, by omega⟩ : Fin (n - 1)) =
      -reductionU p n (⟨0, by omega⟩ : Fin (n - 1)) := by
  have h := reductionU_rev_eq_neg p n hp4 (⟨0, by omega⟩ : Fin (n - 1))
  simpa [Fin.val_rev] using h

lemma reductionH_add_one_rank_one_det
    (p n : Nat) [Fact p.Prime] (hp4 : p % 4 = 3)
    (hdetH : (reductionH p n).det = 1) :
    ((reductionH p n) +
      Matrix.replicateCol Unit (oneVec (n - 1)) *
      Matrix.replicateRow Unit (oneVec (n - 1))).det = 1 := by
  let A := reductionH p n
  let u := oneVec (n - 1)
  have hAunit : IsUnit A.det := by
    rw [show A.det = 1 by exact hdetH]
    exact isUnit_one
  letI : Invertible A.det := hAunit.invertible
  letI : Invertible A := Matrix.invertibleOfDetInvertible A
  have hquad : dotProduct u (A⁻¹.mulVec u) = 0 := by
    exact dotProduct_nonsing_inv_mulVec_self_eq_zero_of_transpose_eq_neg_complex A
      (by simpa [A] using reductionH_transpose_eq_neg p n hp4) u
  have hentry :
      (Matrix.replicateRow Unit u * A⁻¹ * Matrix.replicateCol Unit u) PUnit.unit PUnit.unit =
        0 := by
    rw [replicateRow_mul_replicateCol_entry_eq_dotProduct_mulVec A⁻¹ u, hquad]
  rw [show reductionH p n = A by rfl]
  rw [show oneVec (n - 1) = u by rfl]
  rw [Matrix.det_add_replicateCol_mul_replicateRow (ι := Unit) hAunit u u]
  simp [Matrix.det_unique, hentry, hdetH, A]

lemma reductionB_det_eq_one
    (p n : Nat) [Fact p.Prime] (hp4 : p % 4 = 3)
    (hdetH : (reductionH p n).det = 1) :
    (reductionB p n).det = 1 := by
  unfold reductionB oneRankMatrix
  exact reductionH_add_one_rank_one_det p n hp4 hdetH

lemma reductionB_mul_invCandidate_eq_one
    (p n : Nat) [Fact p.Prime] [Invertible (reductionH p n)]
    (hp4 : p % 4 = 3) :
    reductionB p n * reductionBInvCandidate p n = 1 := by
  unfold reductionB reductionBInvCandidate reductionU
  rw [oneRankMatrix_eq_vecMulVec]
  exact skew_rankOne_update_mul_inv_add_rankOne_eq_one_complex
    (reductionH p n) (reductionH_transpose_eq_neg p n hp4) (oneVec (n - 1))

lemma invCandidate_mul_reductionB_eq_one
    (p n : Nat) [Fact p.Prime] [Invertible (reductionH p n)]
    (hp4 : p % 4 = 3) :
    reductionBInvCandidate p n * reductionB p n = 1 := by
  unfold reductionB reductionBInvCandidate reductionU
  rw [oneRankMatrix_eq_vecMulVec]
  exact inv_add_rankOne_mul_skew_rankOne_update_eq_one_complex
    (reductionH p n) (reductionH_transpose_eq_neg p n hp4) (oneVec (n - 1))

lemma reductionB_inv_eq_invCandidate
    (p n : Nat) [Fact p.Prime] [Invertible (reductionH p n)]
    (hp4 : p % 4 = 3) :
    (reductionB p n)⁻¹ = reductionBInvCandidate p n :=
  Matrix.inv_eq_right_inv (reductionB_mul_invCandidate_eq_one p n hp4)

lemma reductionB_topLeft_submatrix_eq
    (p n : Nat) [Fact p.Prime] (hn : 3 <= n) :
    (reductionB p n).submatrix
        ((finCongr (by omega : (n - 2) + 1 = n - 1)) ∘ Fin.castSucc)
        ((finCongr (by omega : (n - 2) + 1 = n - 1)) ∘ Fin.castSucc) =
      reductionT p n + oneRankMatrix (n - 2) := by
  ext i j
  simp [reductionB, reductionH, reductionT, oneRankMatrix, Matrix.mul_apply]

lemma reductionT_add_oneRank_det_eq_reductionB_inv_last_last
    (p n : Nat) [Fact p.Prime] (hn : 3 <= n)
    (hp4 : p % 4 = 3) (hdetH : (reductionH p n).det = 1) :
    (reductionT p n + oneRankMatrix (n - 2)).det =
      (reductionB p n)⁻¹ (⟨n - 2, by omega⟩ : Fin (n - 1))
        (⟨n - 2, by omega⟩ : Fin (n - 1)) := by
  let e : Fin ((n - 2) + 1) ≃ Fin (n - 1) :=
    finCongr (by omega : (n - 2) + 1 = n - 1)
  have hsub :
      (reductionB p n).submatrix (e ∘ Fin.castSucc) (e ∘ Fin.castSucc) =
        reductionT p n + oneRankMatrix (n - 2) := by
    simpa [e] using reductionB_topLeft_submatrix_eq p n hn
  have hdetB : (reductionB p n).det = 1 := reductionB_det_eq_one p n hp4 hdetH
  have h := det_topLeft_submatrix_eq_nonsing_inv_last_last_of_det_eq_one_complex_reindex
    (A := reductionB p n) e hdetB
  rw [hsub] at h
  simpa [e] using h

lemma reductionB_inv_last_last_eq_invCandidate_last_last
    (p n : Nat) [Fact p.Prime] [Invertible (reductionH p n)]
    (hn : 3 <= n) (hp4 : p % 4 = 3) :
    (reductionB p n)⁻¹ (⟨n - 2, by omega⟩ : Fin (n - 1))
        (⟨n - 2, by omega⟩ : Fin (n - 1)) =
      (reductionH p n)⁻¹ (⟨n - 2, by omega⟩ : Fin (n - 1))
          (⟨n - 2, by omega⟩ : Fin (n - 1)) +
        reductionU p n (⟨n - 2, by omega⟩ : Fin (n - 1)) *
          reductionU p n (⟨n - 2, by omega⟩ : Fin (n - 1)) := by
  rw [reductionB_inv_eq_invCandidate p n hp4]
  simp [reductionBInvCandidate, Matrix.vecMulVec]

lemma reductionH_inv_last_last_eq_zero
    (p n : Nat) [Fact p.Prime] [Invertible (reductionH p n)]
    (hn : 3 <= n) (hp4 : p % 4 = 3) :
    (reductionH p n)⁻¹ (⟨n - 2, by omega⟩ : Fin (n - 1))
        (⟨n - 2, by omega⟩ : Fin (n - 1)) = 0 :=
  diagonal_eq_zero_of_transpose_eq_neg_complex (reductionH p n)⁻¹
    (nonsing_inv_transpose_eq_neg_of_transpose_eq_neg_complex
      (reductionH p n) (reductionH_transpose_eq_neg p n hp4))
    (⟨n - 2, by omega⟩ : Fin (n - 1))

lemma reductionT_add_oneRank_det_eq_reductionU_zero_sq
    (p n : Nat) [Fact p.Prime] [Invertible (reductionH p n)]
    (hn : 3 <= n) (hp4 : p % 4 = 3)
    (hdetH : (reductionH p n).det = 1) :
    (reductionT p n + oneRankMatrix (n - 2)).det =
      reductionU p n (⟨0, by omega⟩ : Fin (n - 1)) *
        reductionU p n (⟨0, by omega⟩ : Fin (n - 1)) := by
  rw [reductionT_add_oneRank_det_eq_reductionB_inv_last_last p n hn hp4 hdetH]
  rw [reductionB_inv_last_last_eq_invCandidate_last_last p n hn hp4]
  rw [reductionH_inv_last_last_eq_zero p n hn hp4,
    reductionU_last_eq_neg_zero p n hn hp4]
  ring

lemma reductionT_add_oneRank_det_eq_index_square_of_u_zero
    {p n : Nat} [Fact p.Prime] [Invertible (reductionH p n)]
    (hn : 3 <= n) (hp4 : p % 4 = 3)
    (hdetH : (reductionH p n).det = 1)
    (hu0 : reductionU p n (⟨0, by omega⟩ : Fin (n - 1)) *
        reductionU p n (⟨0, by omega⟩ : Fin (n - 1)) =
      ((((n - 1 - n / 3) ^ 2 : Nat) : Complex))) :
    (reductionT p n + oneRankMatrix (n - 2)).det =
      ((((n - 1 - n / 3) ^ 2 : Nat) : Complex)) := by
  rw [reductionT_add_oneRank_det_eq_reductionU_zero_sq p n hn hp4 hdetH, hu0]

lemma reductionT_half_add_oneRank_det_eq_half_square_of_u_zero
    {p : Nat} [Fact p.Prime] [Invertible (reductionH p (p / 2))]
    (hp7 : 7 <= p) (hp4 : p % 4 = 3)
    (hdetH : (reductionH p (p / 2)).det = 1)
    (hu0 : reductionU p (p / 2) (⟨0, by omega⟩ : Fin (p / 2 - 1)) *
        reductionU p (p / 2) (⟨0, by omega⟩ : Fin (p / 2 - 1)) =
      ((((p / 2 - 1 - (p / 2) / 3) ^ 2 : Nat) : Complex))) :
    (reductionT p (p / 2) + oneRankMatrix (p / 2 - 2)).det =
      ((((p / 2 - 1 - (p / 2) / 3) ^ 2 : Nat) : Complex)) := by
  rw [reductionT_add_oneRank_det_eq_reductionU_zero_sq p (p / 2)
    (three_le_half_of_seven_le hp7) hp4 hdetH, hu0]

lemma u_zero_square_of_inverse_data
    {n : Nat} (hn : 3 <= n)
    (u0 gamma0 gammaLast gammaN rOverD : Complex)
    (hu0 : u0 = gamma0 - gammaLast + rOverD * gammaN)
    (hgamma0 : gamma0 = -gammaN)
    (hgammaLast : gammaLast = -((n : Complex) * gammaN))
    (hr : rOverD = -(((n / 3 : Nat) : Complex)))
    (hgammaSq : gammaN * gammaN = 1) :
    u0 * u0 = ((((n - 1 - n / 3) ^ 2 : Nat) : Complex)) := by
  have hcast : (((n - 1 - n / 3 : Nat) : Complex)) =
      (n : Complex) - 1 - ((n / 3 : Nat) : Complex) := by
    rw [Nat.cast_sub (by omega : n / 3 <= n - 1)]
    rw [Nat.cast_sub (by omega : 1 <= n)]
    norm_num
  have hu0coeff : u0 = (((n - 1 - n / 3 : Nat) : Complex)) * gammaN := by
    rw [hu0, hgamma0, hgammaLast, hr, hcast]
    ring
  have hpow : ((((n - 1 - n / 3) ^ 2 : Nat) : Complex) =
      (((n - 1 - n / 3 : Nat) : Complex)) ^ 2) := by
    norm_num
  rw [hu0coeff, hpow, pow_two]
  calc
    ((n - 1 - n / 3 : Nat) : Complex) * gammaN *
        (((n - 1 - n / 3 : Nat) : Complex) * gammaN) =
        (((n - 1 - n / 3 : Nat) : Complex) *
          ((n - 1 - n / 3 : Nat) : Complex)) * (gammaN * gammaN) := by
          ring
    _ = ((n - 1 - n / 3 : Nat) : Complex) *
        ((n - 1 - n / 3 : Nat) : Complex) := by
          rw [hgammaSq]
          ring

lemma reductionU_zero_square_of_block_inverse_data
    {p n : Nat} [Fact p.Prime] [Invertible (reductionH p n)]
    (hn : 3 <= n) (hdetC : (chapmanBlock p (n + 1)).det = 1)
    (d r : Complex)
    (hD : (reductionFullBlock p n (by omega : 1 <= n))⁻¹.toBlocks₂₂ = skewTwoByTwo d)
    (hd : d * d = 1)
    (hU0 : (reductionFullBlock p n (by omega : 1 <= n))⁻¹.toBlocks₁₂
        (⟨0, by omega⟩ : Fin (n - 1)) 0 = r)
    (hU1 : (reductionFullBlock p n (by omega : 1 <= n))⁻¹.toBlocks₁₂
        (⟨0, by omega⟩ : Fin (n - 1)) 1 = d) :
    let gamma : Fin (n - 1) ⊕ Fin 2 → Complex :=
      (reductionFullBlock p n (by omega : 1 <= n))⁻¹.mulVec (fun _ => (1 : Complex))
    gamma (Sum.inl (⟨0, by omega⟩ : Fin (n - 1))) = -gamma (Sum.inr 1) →
    gamma (Sum.inr 0) = -((n : Complex) * gamma (Sum.inr 1)) →
    r * d = -(((n / 3 : Nat) : Complex)) →
    gamma (Sum.inr 1) * gamma (Sum.inr 1) = 1 →
    reductionU p n (⟨0, by omega⟩ : Fin (n - 1)) *
        reductionU p n (⟨0, by omega⟩ : Fin (n - 1)) =
      ((((n - 1 - n / 3) ^ 2 : Nat) : Complex)) := by
  intro gamma hgamma0 hgammaLast hr hgammaSq
  let hn1 : 1 <= n := by omega
  let i0 : Fin (n - 1) := ⟨0, by omega⟩
  have hu0 := reductionU_eq_block_gamma_of_inverse_block_data
    (p := p) (n := n) hn1 hdetC i0 d r
    (by simpa [hn1] using hD) hd
    (by simpa [hn1, i0] using hU0)
    (by simpa [hn1, i0] using hU1)
  dsimp only at hu0
  exact u_zero_square_of_inverse_data hn
    (reductionU p n i0)
    (gamma (Sum.inl i0)) (gamma (Sum.inr 0)) (gamma (Sum.inr 1)) (r * d)
    hu0 hgamma0 hgammaLast hr hgammaSq

lemma det_X_oneRank_sub_map_eq_C_det_add_oneRank_mul_X
    {m : Nat} (A : Matrix (Fin m) (Fin m) Complex)
    (hm : Odd m) (hdetA : A.det = 0) (k : Fin m) :
    ((Polynomial.X : Polynomial Complex) • oneRankPolynomialMatrix m -
        A.map Polynomial.C).det =
      Polynomial.C ((A + oneRankMatrix m).det) * Polynomial.X := by
  let Jp : Matrix (Fin m) (Fin m) (Polynomial Complex) :=
    Matrix.replicateCol Unit (fun _ : Fin m => (1 : Polynomial Complex)) *
      Matrix.replicateRow Unit (fun _ : Fin m => (1 : Polynomial Complex))
  have hleft :
      (Polynomial.X : Polynomial Complex) • oneRankPolynomialMatrix m - A.map Polynomial.C =
        -(A.map Polynomial.C + (-(Polynomial.X : Polynomial Complex)) • Jp) := by
    ext i j
    simp [Jp, oneRankPolynomialMatrix, onePolynomialVec, Matrix.vecMulVec, Matrix.mul_apply]
    ring
  rw [hleft, Matrix.det_neg]
  rw [show Fintype.card (Fin m) = m by simp]
  rw [show (-1 : Polynomial Complex) ^ m = -1 by exact Odd.neg_one_pow hm]
  have hlin := det_add_smul_allOnes_rankOne_eq_affine
    (A := A.map Polynomial.C) k (-(Polynomial.X : Polynomial Complex))
  have hdetMap : (A.map Polynomial.C).det = 0 := by
    simpa [hdetA] using (Polynomial.C.map_det A).symm
  have hconst :
      (A.map Polynomial.C + Jp).det = Polynomial.C ((A + oneRankMatrix m).det) := by
    have hmat : A.map Polynomial.C + Jp = (A + oneRankMatrix m).map Polynomial.C := by
      ext i j
      simp [Jp, oneRankMatrix, Matrix.mul_apply]
    rw [hmat]
    simpa using (Polynomial.C.map_det (A + oneRankMatrix m)).symm
  rw [hlin, hdetMap, hconst]
  ring

lemma det_X_oneRank_sub_reductionT_map_eq_C_det_add_oneRank_mul_X
    {p n : Nat} [Fact p.Prime]
    (hn : 3 <= n) (hm : Odd (n - 2)) (hdetT : (reductionT p n).det = 0) :
    ((Polynomial.X : Polynomial Complex) • oneRankPolynomialMatrix (n - 2) -
        (reductionT p n).map Polynomial.C).det =
      Polynomial.C ((reductionT p n + oneRankMatrix (n - 2)).det) *
        Polynomial.X :=
  det_X_oneRank_sub_map_eq_C_det_add_oneRank_mul_X
    (reductionT p n) hm hdetT (⟨0, by omega⟩ : Fin (n - 2))

lemma det_X_oneRank_sub_reductionT_half_map_eq_C_det_add_oneRank_mul_X
    {p : Nat} [Fact p.Prime] (hp7 : 7 <= p) (hp4 : p % 4 = 3) :
    ((Polynomial.X : Polynomial Complex) • oneRankPolynomialMatrix (p / 2 - 2) -
        (reductionT p (p / 2)).map Polynomial.C).det =
      Polynomial.C ((reductionT p (p / 2) + oneRankMatrix (p / 2 - 2)).det) *
        Polynomial.X :=
  det_X_oneRank_sub_reductionT_map_eq_C_det_add_oneRank_mul_X
    (p := p) (n := p / 2)
    (three_le_half_of_seven_le hp7)
    (odd_reductionT_half_size hp7 hp4)
    (reductionT_half_det_eq_zero hp7 hp4)

lemma truncatedMatrix_reindex_eq_allX_sub_reductionTPolynomial
    {p n : Nat} [Fact p.Prime]
    (hp : p = 2 * n + 1) (hn : 2 <= n) (hp4 : p % 4 = 3) :
    (Matrix.reindex
        (finCongr (truncSize_eq_of_eq_two_mul_add_one hp hn))
        (finCongr (truncSize_eq_of_eq_two_mul_add_one hp hn))
        (truncatedMatrix p)) =
      allXMatrix (n - 2) - chapmanPolynomialMatrix p (n - 2) := by
  rw [truncatedMatrix_eq_allX_sub_chapmanPolynomialMatrix p hp4]
  ext i j
  rfl

lemma truncatedMatrix_det_eq_allX_sub_reductionTPolynomial_det
    {p n : Nat} [Fact p.Prime]
    (hp : p = 2 * n + 1) (hn : 2 <= n) (hp4 : p % 4 = 3) :
    (truncatedMatrix p).det =
      (allXMatrix (n - 2) - chapmanPolynomialMatrix p (n - 2)).det := by
  have hmat :=
    truncatedMatrix_reindex_eq_allX_sub_reductionTPolynomial hp hn hp4
  have hdet := congrArg Matrix.det hmat
  rw [Matrix.det_reindex_self] at hdet
  exact hdet

lemma chapmanPolynomialMatrix_eq_reductionT_map (p n : Nat) [Fact p.Prime] :
    chapmanPolynomialMatrix p (n - 2) = (reductionT p n).map Polynomial.C := by
  ext i j
  rfl

lemma allX_sub_chapmanPolynomialMatrix_eq_X_oneRank_sub_reductionT_map
    (p n : Nat) [Fact p.Prime] :
    allXMatrix (n - 2) - chapmanPolynomialMatrix p (n - 2) =
      (Polynomial.X : Polynomial Complex) • oneRankPolynomialMatrix (n - 2) -
        (reductionT p n).map Polynomial.C := by
  rw [allXMatrix_eq_X_smul_oneRankPolynomialMatrix,
    chapmanPolynomialMatrix_eq_reductionT_map]

lemma truncatedMatrix_det_eq_allX_sub_reductionTPolynomial_det_half
    {p : Nat} [Fact p.Prime] (hp7 : 7 <= p) (hp4 : p % 4 = 3) :
    (truncatedMatrix p).det =
      (allXMatrix (p / 2 - 2) - chapmanPolynomialMatrix p (p / 2 - 2)).det :=
  truncatedMatrix_det_eq_allX_sub_reductionTPolynomial_det
    (p := p) (n := p / 2)
    (eq_two_mul_half_add_one_of_mod_four_eq_three hp4)
    (two_le_half_of_seven_le hp7) hp4

lemma truncatedMatrix_det_eq_X_oneRank_sub_reductionT_map_det_half
    {p : Nat} [Fact p.Prime] (hp7 : 7 <= p) (hp4 : p % 4 = 3) :
    (truncatedMatrix p).det =
      ((Polynomial.X : Polynomial Complex) • oneRankPolynomialMatrix (p / 2 - 2) -
        (reductionT p (p / 2)).map Polynomial.C).det := by
  rw [truncatedMatrix_det_eq_allX_sub_reductionTPolynomial_det_half hp7 hp4,
    allX_sub_chapmanPolynomialMatrix_eq_X_oneRank_sub_reductionT_map]

lemma truncatedMatrix_det_eq_C_reductionT_half_add_oneRank_det_mul_X
    {p : Nat} [Fact p.Prime] (hp7 : 7 <= p) (hp4 : p % 4 = 3) :
    (truncatedMatrix p).det =
      Polynomial.C ((reductionT p (p / 2) + oneRankMatrix (p / 2 - 2)).det) *
        Polynomial.X := by
  rw [truncatedMatrix_det_eq_X_oneRank_sub_reductionT_map_det_half hp7 hp4,
    det_X_oneRank_sub_reductionT_half_map_eq_C_det_add_oneRank_mul_X hp7 hp4]

lemma truncatedMatrix_det_eq_half_square_X_of_reduction_data
    {p : Nat} [Fact p.Prime] [Invertible (reductionH p (p / 2))]
    (hp7 : 7 <= p) (hp4 : p % 4 = 3)
    (hdetH : (reductionH p (p / 2)).det = 1)
    (hu0 : reductionU p (p / 2) (⟨0, by omega⟩ : Fin (p / 2 - 1)) *
        reductionU p (p / 2) (⟨0, by omega⟩ : Fin (p / 2 - 1)) =
      ((((p / 2 - 1 - (p / 2) / 3) ^ 2 : Nat) : Complex))) :
    (truncatedMatrix p).det =
      Polynomial.C ((((p / 2 - 1 - (p / 2) / 3) ^ 2 : Nat) : Complex)) *
        Polynomial.X := by
  rw [truncatedMatrix_det_eq_C_reductionT_half_add_oneRank_det_mul_X hp7 hp4,
    reductionT_half_add_oneRank_det_eq_half_square_of_u_zero hp7 hp4 hdetH hu0]

theorem statement_of_reduction_data
    (p : Nat) [Fact p.Prime] [Invertible (reductionH p (p / 2))]
    (hp7 : 7 <= p) (hp4 : p % 4 = 3)
    (hdetH : (reductionH p (p / 2)).det = 1)
    (hu0 : reductionU p (p / 2) (⟨0, by omega⟩ : Fin (p / 2 - 1)) *
        reductionU p (p / 2) (⟨0, by omega⟩ : Fin (p / 2 - 1)) =
      ((((p / 2 - 1 - (p / 2) / 3) ^ 2 : Nat) : Complex))) :
    Statement p := by
  unfold Statement
  rw [truncatedMatrix_det_eq_half_square_X_of_reduction_data hp7 hp4 hdetH hu0,
    targetPolynomial_eq_half_square_X hp4]

theorem statement_of_block_inverse_data
    (p : Nat) [Fact p.Prime] (hp7 : 7 <= p) (hp4 : p % 4 = 3)
    (d r : Complex)
    (hdetC : (chapmanBlock p (p / 2 + 1)).det = 1)
    (hD : (reductionFullBlock p (p / 2) (by omega : 1 <= p / 2))⁻¹.toBlocks₂₂ =
      skewTwoByTwo d)
    (hd : d * d = 1)
    (hU0 : (reductionFullBlock p (p / 2) (by omega : 1 <= p / 2))⁻¹.toBlocks₁₂
        (⟨0, by omega⟩ : Fin (p / 2 - 1)) 0 = r)
    (hU1 : (reductionFullBlock p (p / 2) (by omega : 1 <= p / 2))⁻¹.toBlocks₁₂
        (⟨0, by omega⟩ : Fin (p / 2 - 1)) 1 = d) :
    let gamma : Fin (p / 2 - 1) ⊕ Fin 2 → Complex :=
      (reductionFullBlock p (p / 2) (by omega : 1 <= p / 2))⁻¹.mulVec
        (fun _ => (1 : Complex))
    gamma (Sum.inl (⟨0, by omega⟩ : Fin (p / 2 - 1))) = -gamma (Sum.inr 1) →
    gamma (Sum.inr 0) = -(((p / 2 : Nat) : Complex) * gamma (Sum.inr 1)) →
    r * d = -(((((p / 2) / 3 : Nat)) : Complex)) →
    gamma (Sum.inr 1) * gamma (Sum.inr 1) = 1 →
    Statement p := by
  intro gamma hgamma0 hgammaLast hr hgammaSq
  have hn1 : 1 <= p / 2 := by omega
  have hdetH : (reductionH p (p / 2)).det = 1 :=
    reductionH_det_eq_one_of_full_inverse_bottomRight_skew p (p / 2) hn1 hdetC d
      (by simpa [hn1] using hD) hd
  have hdetUnit : IsUnit (reductionH p (p / 2)).det := by
    rw [hdetH]
    exact isUnit_one
  letI : Invertible (reductionH p (p / 2)).det := hdetUnit.invertible
  letI : Invertible (reductionH p (p / 2)) :=
    Matrix.invertibleOfDetInvertible (reductionH p (p / 2))
  have hu0 := reductionU_zero_square_of_block_inverse_data
    (p := p) (n := p / 2) (three_le_half_of_seven_le hp7) hdetC d r
    (by simpa [hn1] using hD) hd
    (by simpa [hn1] using hU0)
    (by simpa [hn1] using hU1)
  dsimp only at hu0
  exact statement_of_reduction_data p hp7 hp4 hdetH
    (hu0 hgamma0 hgammaLast hr hgammaSq)

theorem statement_of_inverse_entry_data
    (p : Nat) [Fact p.Prime] (hp7 : 7 <= p) (hp4 : p % 4 = 3)
    (d r : Complex)
    (hdetC : (chapmanBlock p (p / 2 + 1)).det = 1)
    (hDEntry : (reductionFullBlock p (p / 2) (by omega : 1 <= p / 2))⁻¹.toBlocks₂₂
        0 1 = d)
    (hd : d * d = 1)
    (hU0 : (reductionFullBlock p (p / 2) (by omega : 1 <= p / 2))⁻¹.toBlocks₁₂
        (⟨0, by omega⟩ : Fin (p / 2 - 1)) 0 = r)
    (hU1 : (reductionFullBlock p (p / 2) (by omega : 1 <= p / 2))⁻¹.toBlocks₁₂
        (⟨0, by omega⟩ : Fin (p / 2 - 1)) 1 = d) :
    let gamma : Fin (p / 2 - 1) ⊕ Fin 2 → Complex :=
      (reductionFullBlock p (p / 2) (by omega : 1 <= p / 2))⁻¹.mulVec
        (fun _ => (1 : Complex))
    gamma (Sum.inl (⟨0, by omega⟩ : Fin (p / 2 - 1))) = -gamma (Sum.inr 1) →
    gamma (Sum.inr 0) = -(((p / 2 : Nat) : Complex) * gamma (Sum.inr 1)) →
    r * d = -(((((p / 2) / 3 : Nat)) : Complex)) →
    gamma (Sum.inr 1) * gamma (Sum.inr 1) = 1 →
    Statement p := by
  intro gamma hgamma0 hgammaLast hr hgammaSq
  have hn1 : 1 <= p / 2 := by omega
  have hD :
      (reductionFullBlock p (p / 2) hn1)⁻¹.toBlocks₂₂ = skewTwoByTwo d :=
    reductionFullBlock_inv_toBlocks₂₂_eq_skewTwoByTwo p (p / 2) hn1 hp4 hdetC d
      (by simpa [hn1] using hDEntry)
  exact statement_of_block_inverse_data p hp7 hp4 d r hdetC
    (by simpa [hn1] using hD) hd
    (by simpa [hn1] using hU0)
    (by simpa [hn1] using hU1)
    hgamma0 hgammaLast hr hgammaSq

end

end SunConjecture34
end SunFormalization
