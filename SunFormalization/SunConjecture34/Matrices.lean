import Mathlib.Tactic
import Mathlib.Data.Fin.Rev
import SunFormalization.SunConjecture34.Legendre

set_option linter.style.header false

/-!
Matrix-level facts about Legendre-symbol blocks.
-/

namespace SunFormalization
namespace SunConjecture34

noncomputable section

/-- The constant Legendre-symbol block of size `m`. -/
def symbolMatrix (p m : Nat) [Fact p.Prime] : Matrix (Fin m) (Fin m) Complex :=
  fun j k => legendreComplex p ((j.val : Int) - (k.val : Int))

/-- Chapman's orientation for Legendre-symbol blocks: entry `(i,j)` is `chi(j-i)`. -/
def chapmanBlock (p m : Nat) [Fact p.Prime] : Matrix (Fin m) (Fin m) Complex :=
  fun i j => legendreComplex p ((j.val : Int) - (i.val : Int))

@[simp]
lemma symbolMatrix_apply (p m : Nat) [Fact p.Prime] (j k : Fin m) :
    symbolMatrix p m j k = legendreComplex p ((j.val : Int) - (k.val : Int)) :=
  rfl

lemma symbolMatrix_diag (p m : Nat) [Fact p.Prime] (i : Fin m) :
    symbolMatrix p m i i = 0 := by
  unfold symbolMatrix legendreComplex
  norm_num

@[simp]
lemma chapmanBlock_apply (p m : Nat) [Fact p.Prime] (i j : Fin m) :
    chapmanBlock p m i j = legendreComplex p ((j.val : Int) - (i.val : Int)) :=
  rfl

lemma chapmanBlock_eq_symbolMatrix_transpose (p m : Nat) [Fact p.Prime] :
    chapmanBlock p m = (symbolMatrix p m).transpose := by
  rfl

lemma chapmanBlock_diag (p m : Nat) [Fact p.Prime] (i : Fin m) :
    chapmanBlock p m i i = 0 := by
  unfold chapmanBlock legendreComplex
  norm_num

lemma symbolMatrix_transpose_of_mod_four_eq_three
    (p m : Nat) [Fact p.Prime] (hp4 : p % 4 = 3) :
    (symbolMatrix p m).transpose = -(symbolMatrix p m) := by
  ext j k
  simp only [Matrix.transpose_apply, symbolMatrix_apply, Matrix.neg_apply]
  have h : ((k.val : Int) - (j.val : Int)) = -((j.val : Int) - (k.val : Int)) := by
    ring
  rw [h, legendreComplex_neg_of_mod_four_eq_three p hp4]

lemma chapmanBlock_transpose_of_mod_four_eq_three
    (p m : Nat) [Fact p.Prime] (hp4 : p % 4 = 3) :
    (chapmanBlock p m).transpose = -(chapmanBlock p m) := by
  ext i j
  simp only [Matrix.transpose_apply, chapmanBlock_apply, Matrix.neg_apply]
  have h : ((i.val : Int) - (j.val : Int)) = -((j.val : Int) - (i.val : Int)) := by
    ring
  rw [h, legendreComplex_neg_of_mod_four_eq_three p hp4]

lemma fin_rev_sub_eq_neg_sub (m : Nat) (i j : Fin m) :
    ((j.rev.val : Int) - (i.rev.val : Int)) =
      -((j.val : Int) - (i.val : Int)) := by
  rw [Fin.val_rev, Fin.val_rev]
  omega

lemma chapmanBlock_reindex_rev_eq_neg
    (p m : Nat) [Fact p.Prime] (hp4 : p % 4 = 3) :
    (Matrix.reindex (Fin.revPerm : Equiv.Perm (Fin m)) (Fin.revPerm : Equiv.Perm (Fin m))
      (chapmanBlock p m)) = -(chapmanBlock p m) := by
  ext i j
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Fin.revPerm_symm,
    Fin.revPerm_apply, chapmanBlock_apply, Matrix.neg_apply]
  rw [fin_rev_sub_eq_neg_sub m i j, legendreComplex_neg_of_mod_four_eq_three p hp4]

end

end SunConjecture34
end SunFormalization
