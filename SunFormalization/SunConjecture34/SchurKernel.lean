import Mathlib.RingTheory.PowerSeries.WellKnown
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Data.List.Indexes
import SunFormalization.SunConjecture34.VsemirnovProducts
import SunFormalization.SunConjecture34.Indexing
import SunFormalization.SunConjecture34.LinearAlgebra
import SunFormalization.SunConjecture34.PfaffianSchur

set_option linter.style.header false

/-!
Elementary definitions and specializations for the Schur kernel used in the
Vsemirnov resolvent calculation.
-/

namespace SunFormalization
namespace SunConjecture34

noncomputable section

open Finset

def schurKernel {ι : Type*} (a : ι → Complex) (i j : ι) : Complex :=
  (a j - a i) / (1 - a i * a j)

def schurResolventVector {ι : Type*} (a : ι → Complex) (z : Complex) (i : ι) :
    Complex :=
  (z - a i) / (1 - a i * z)

def schurResolventProduct {ι : Type*} (s : Finset ι) (a : ι → Complex)
    (z : Complex) : Complex :=
  ∏ i ∈ s, schurResolventVector a z i

def schurScalarKernel (x y : Complex) : Complex :=
  (y - x) / (1 - x * y)

def schurCayley (x : Complex) : Complex :=
  (1 + x) / (1 - x)

def schurNegCayley (x : Complex) : Complex :=
  (x - 1) / (x + 1)

def cauchySchurKernel (x y : Complex) : Complex :=
  (y - x) / (y + x)

def schurPairwiseDenomNonzero {ι : Type*} (a : ι → Complex) : Prop :=
  ∀ i j : ι, i ≠ j → 1 - a i * a j ≠ 0

def cauchyPairwiseDenomNonzero {ι : Type*} (u : ι → Complex) : Prop :=
  ∀ i j : ι, i ≠ j → u j + u i ≠ 0

lemma schurKernel_eq_schurScalarKernel {ι : Type*} (a : ι → Complex) (i j : ι) :
    schurKernel a i j = schurScalarKernel (a i) (a j) := by
  rfl

lemma schurKernel_ne_zero_of_apply_ne {ι : Type*} (a : ι → Complex)
    {i j : ι} (hij : a i ≠ a j) (hden : 1 - a i * a j ≠ 0) :
    schurKernel a i j ≠ 0 := by
  unfold schurKernel
  exact div_ne_zero (sub_ne_zero.mpr (Ne.symm hij)) hden

lemma schurResolventVector_eq_schurScalarKernel {ι : Type*}
    (a : ι → Complex) (z : Complex) (i : ι) :
    schurResolventVector a z i = schurScalarKernel (a i) z := by
  rfl

lemma schurKernel_inv_nodes {ι : Type*} (a : ι → Complex) (i j : ι)
    (hi : a i ≠ 0) (hj : a j ≠ 0)
    (hden : 1 - a i * a j ≠ 0) :
    schurKernel (fun k => (a k)⁻¹) i j = schurKernel a i j := by
  have hxy : a i * a j ≠ 0 := mul_ne_zero hi hj
  have hden_sub : a i * a j - 1 ≠ 0 := by
    have hneg : -(1 - a i * a j) ≠ 0 := neg_ne_zero.mpr hden
    convert hneg using 1
    ring
  have hden_inv : 1 - (a i)⁻¹ * (a j)⁻¹ ≠ 0 := by
    have heq :
        1 - (a i)⁻¹ * (a j)⁻¹ =
          (a i * a j - 1) / (a i * a j) := by
      field_simp [hi, hj]
    rw [heq]
    exact div_ne_zero hden_sub hxy
  have hden_comm : 1 - a j * a i ≠ 0 := by
    convert hden using 1
    ring
  have hden_sub_comm : a j * a i - 1 ≠ 0 := by
    have hneg : -(1 - a j * a i) ≠ 0 := neg_ne_zero.mpr hden_comm
    convert hneg using 1
    ring
  unfold schurKernel
  field_simp [hi, hj, hden, hden_inv]
  field_simp [hden_comm, hden_sub_comm]
  ring

lemma schurScalarKernel_inv_nodes (x y : Complex)
    (hx : x ≠ 0) (hy : y ≠ 0) (hden : 1 - x * y ≠ 0) :
    schurScalarKernel x⁻¹ y⁻¹ = schurScalarKernel x y := by
  have hxy : x * y ≠ 0 := mul_ne_zero hx hy
  have hden_sub : x * y - 1 ≠ 0 := by
    have hneg : -(1 - x * y) ≠ 0 := neg_ne_zero.mpr hden
    convert hneg using 1
    ring
  have hden_inv : 1 - x⁻¹ * y⁻¹ ≠ 0 := by
    have heq : 1 - x⁻¹ * y⁻¹ = (x * y - 1) / (x * y) := by
      field_simp [hx, hy]
    rw [heq]
    exact div_ne_zero hden_sub hxy
  have hden_comm : 1 - y * x ≠ 0 := by
    convert hden using 1
    ring
  have hden_sub_comm : y * x - 1 ≠ 0 := by
    have hneg : -(1 - y * x) ≠ 0 := neg_ne_zero.mpr hden_comm
    convert hneg using 1
    ring
  unfold schurScalarKernel
  field_simp [hx, hy, hden, hden_inv]
  field_simp [hden_comm, hden_sub_comm]
  ring

lemma schurPairwiseDenomNonzero_inv_nodes {ι : Type*} (a : ι → Complex)
    (hzero : ∀ i, a i ≠ 0) (hden : schurPairwiseDenomNonzero a) :
    schurPairwiseDenomNonzero (fun i => (a i)⁻¹) := by
  intro i j hij
  have hi : a i ≠ 0 := hzero i
  have hj : a j ≠ 0 := hzero j
  have hxy : a i * a j ≠ 0 := mul_ne_zero hi hj
  have hden_sub : a i * a j - 1 ≠ 0 := by
    have hneg : -(1 - a i * a j) ≠ 0 := neg_ne_zero.mpr (hden i j hij)
    convert hneg using 1
    ring
  have heq :
      1 - (a i)⁻¹ * (a j)⁻¹ =
        (a i * a j - 1) / (a i * a j) := by
    field_simp [hi, hj]
  rw [heq]
  exact div_ne_zero hden_sub hxy

lemma schurCayley_add_eq
    (x y : Complex) (hx : 1 - x ≠ 0) (hy : 1 - y ≠ 0) :
    schurCayley y + schurCayley x =
      (2 * (1 - x * y)) / ((1 - y) * (1 - x)) := by
  unfold schurCayley
  field_simp [hx, hy]
  ring

lemma schurCayley_sub_eq
    (x y : Complex) (hx : 1 - x ≠ 0) (hy : 1 - y ≠ 0) :
    schurCayley y - schurCayley x =
      (2 * (y - x)) / ((1 - y) * (1 - x)) := by
  unfold schurCayley
  field_simp [hx, hy]
  ring

lemma schurNegCayley_schurCayley (x : Complex) (hx : 1 - x ≠ 0) :
    schurNegCayley (schurCayley x) = x := by
  unfold schurNegCayley schurCayley
  field_simp [hx]
  ring

lemma schurCayley_add_one_ne_zero (x : Complex) (hx : 1 - x ≠ 0) :
    schurCayley x + 1 ≠ 0 := by
  have htwo : (2 : Complex) ≠ 0 := by
    norm_num
  have h : schurCayley x + 1 = 2 / (1 - x) := by
    unfold schurCayley
    field_simp [hx]
    ring
  rw [h]
  exact div_ne_zero htwo hx

lemma schurCayley_add_ne_zero
    {x y : Complex} (hx : 1 - x ≠ 0) (hy : 1 - y ≠ 0)
    (hxy : 1 - x * y ≠ 0) :
    schurCayley y + schurCayley x ≠ 0 := by
  have htwo : (2 : Complex) ≠ 0 := by norm_num
  rw [schurCayley_add_eq x y hx hy]
  exact div_ne_zero (mul_ne_zero htwo hxy) (mul_ne_zero hy hx)

lemma schurCayley_sub_ne_zero
    {x y : Complex} (hx : 1 - x ≠ 0) (hy : 1 - y ≠ 0)
    (hxy : x ≠ y) :
    schurCayley y - schurCayley x ≠ 0 := by
  have htwo : (2 : Complex) ≠ 0 := by norm_num
  have hdenprod : (1 - y) * (1 - x) ≠ 0 := mul_ne_zero hy hx
  rw [schurCayley_sub_eq x y hx hy]
  exact div_ne_zero (mul_ne_zero htwo (sub_ne_zero.mpr (Ne.symm hxy))) hdenprod

lemma schurCayley_neg_one :
    schurCayley (-1) = 0 := by
  unfold schurCayley
  norm_num

lemma schurCayley_ne_zero (x : Complex)
    (hx : 1 - x ≠ 0) (hneg : x ≠ -1) :
    schurCayley x ≠ 0 := by
  have hnum : 1 + x ≠ 0 := by
    intro h
    apply hneg
    linear_combination h
  unfold schurCayley
  exact div_ne_zero hnum hx

lemma cauchySchurKernel_ne_zero
    {x y : Complex} (hxy : x ≠ y) (hsum : y + x ≠ 0) :
    cauchySchurKernel x y ≠ 0 := by
  unfold cauchySchurKernel
  exact div_ne_zero (sub_ne_zero.mpr (Ne.symm hxy)) hsum

lemma cauchySchurKernel_swap (x y : Complex) :
    cauchySchurKernel y x = -cauchySchurKernel x y := by
  unfold cauchySchurKernel
  ring_nf

lemma schurScalarKernel_swap (x y : Complex) :
    schurScalarKernel y x = -schurScalarKernel x y := by
  unfold schurScalarKernel
  ring_nf

lemma schurScalarKernel_one_left (y : Complex) (hy : y ≠ 1) :
    schurScalarKernel 1 y = -1 := by
  have hden : 1 - y ≠ 0 := sub_ne_zero.mpr (Ne.symm hy)
  unfold schurScalarKernel
  field_simp [hden]
  ring

lemma prod_univ_erase_eq_succAbove
    {M : Type*} [CommMonoid M] {n : Nat}
    (i : Fin (n + 1)) (f : Fin (n + 1) → M) :
    (∏ j ∈ (Finset.univ.erase i), f j) =
      ∏ j : Fin n, f (i.succAbove j) := by
  have herase : (Finset.univ.erase i) = Finset.map i.succAboveEmb Finset.univ := by
    rw [Fin.univ_succAbove n i]
    simp
  rw [herase]
  rw [Finset.prod_map]
  rfl

lemma univ_erase_succ_eq_insert_map_succ {n : Nat} (i : Fin n) :
    (Finset.univ.erase i.succ : Finset (Fin (n + 1))) =
      insert (0 : Fin (n + 1)) (Finset.map (Fin.succEmb n) (Finset.univ.erase i)) := by
  ext j
  cases j using Fin.cases with
  | zero =>
      simp only [Finset.mem_erase, ne_eq, Finset.mem_univ, and_true, Finset.map_erase,
        Fin.coe_succEmb, Finset.mem_insert, Finset.mem_map, Fin.succ_ne_zero, and_false,
        exists_false, or_false, iff_true]
      exact fun h => Fin.succ_ne_zero i (Eq.symm h)
  | succ j =>
      simp

lemma cauchyKernel_product_cons_erase_succ
    (x : Complex) (xs : List Complex) (i : Fin xs.length) :
    (∏ j ∈ (Finset.univ.erase i.succ),
        cauchySchurKernel (xs.get i) ((x :: xs).get j)) =
      cauchySchurKernel (xs.get i) x *
        ∏ j ∈ (Finset.univ.erase i),
          cauchySchurKernel (xs.get i) (xs.get j) := by
  have hset := univ_erase_succ_eq_insert_map_succ i
  rw [hset]
  rw [Finset.prod_insert]
  · rw [Finset.prod_map]
    rfl
  · simp

lemma schurKernel_product_cons_erase_succ
    (x : Complex) (xs : List Complex) (i : Fin xs.length) :
    (∏ j ∈ (Finset.univ.erase i.succ),
        schurScalarKernel (xs.get i) ((x :: xs).get j)) =
      schurScalarKernel (xs.get i) x *
        ∏ j ∈ (Finset.univ.erase i),
          schurScalarKernel (xs.get i) (xs.get j) := by
  have hset := univ_erase_succ_eq_insert_map_succ i
  rw [hset]
  rw [Finset.prod_insert]
  · rw [Finset.prod_map]
    rfl
  · simp

lemma one_sub_schurCayley_mul_ne_zero_of_cauchy
    {x y : Complex} (hx : 1 - x ≠ 0) (hy : 1 - y ≠ 0)
    (hxy : y + x ≠ 0) :
    1 - schurCayley x * schurCayley y ≠ 0 := by
  have htwo : (2 : Complex) ≠ 0 := by
    norm_num
  have hsum : -(2 * (x + y)) ≠ 0 := by
    exact neg_ne_zero.mpr (mul_ne_zero htwo (by simpa [add_comm] using hxy))
  have heq :
      1 - schurCayley x * schurCayley y =
        -(2 * (x + y)) / ((1 - x) * (1 - y)) := by
    unfold schurCayley
    field_simp [hx, hy]
    ring
  rw [heq]
  exact div_ne_zero hsum (mul_ne_zero hx hy)

lemma schurCayley_pair_den_ne_zero
    {x y : Complex} (hxy : 1 - x * y ≠ 0) :
    2 - y * x * 2 ≠ 0 := by
  have htwo : (2 : Complex) ≠ 0 := by norm_num
  have hprod : (2 : Complex) * (1 - x * y) ≠ 0 := mul_ne_zero htwo hxy
  convert hprod using 1
  ring

lemma schurScalarKernel_comm_denom_ne_zero
    {x y : Complex} (hxy : 1 - x * y ≠ 0) :
    1 - y * x ≠ 0 := by
  convert hxy using 1
  ring

lemma schurScalarKernel_eq_cauchySchurKernel_cayley
    (x y : Complex) (hx : 1 - x ≠ 0) (hy : 1 - y ≠ 0)
    (hxy : 1 - x * y ≠ 0) :
    schurScalarKernel x y =
      cauchySchurKernel (schurCayley x) (schurCayley y) := by
  have hsum : schurCayley y + schurCayley x ≠ 0 :=
    schurCayley_add_ne_zero hx hy hxy
  have hdenprod : (1 - y) * (1 - x) ≠ 0 := mul_ne_zero hy hx
  have htwo : (2 : Complex) ≠ 0 := by norm_num
  have htop : 2 * (1 - x * y) ≠ 0 := mul_ne_zero htwo hxy
  unfold schurScalarKernel cauchySchurKernel
  rw [schurCayley_sub_eq x y hx hy, schurCayley_add_eq x y hx hy]
  field_simp [hxy, hdenprod, htop]

lemma schurCayley_pairwiseDenomNonzero
    {ι : Type*} (a : ι → Complex)
    (hunit : ∀ i, 1 - a i ≠ 0)
    (hden : schurPairwiseDenomNonzero a) :
    cauchyPairwiseDenomNonzero (fun i => schurCayley (a i)) := by
  intro i j hij
  exact schurCayley_add_ne_zero (hunit i) (hunit j) (hden i j hij)

lemma schurCayley_comp_injective_of_injective
    {ι : Type*} (a : ι → Complex)
    (hunit : ∀ i, 1 - a i ≠ 0)
    (hinj : Function.Injective a) :
    Function.Injective (fun i => schurCayley (a i)) := by
  intro i j hij_cayley
  by_contra hij
  have haij : a i ≠ a j := by
    intro ha
    exact hij (hinj ha)
  have hsub :
      schurCayley (a j) - schurCayley (a i) ≠ 0 :=
    schurCayley_sub_ne_zero (hunit i) (hunit j) haij
  apply hsub
  exact sub_eq_zero.mpr hij_cayley.symm

lemma schurCayley_comp_injOn_of_injOn
    {ι : Type*} {s : Finset ι} (a : ι → Complex)
    (hunit : ∀ i ∈ s, 1 - a i ≠ 0)
    (hinj : Set.InjOn a s) :
    Set.InjOn (fun i => schurCayley (a i)) s := by
  intro i hi j hj hij_cayley
  by_contra hij
  have haij : a i ≠ a j := by
    intro ha
    exact hij (hinj hi hj ha)
  have hsub :
      schurCayley (a j) - schurCayley (a i) ≠ 0 :=
    schurCayley_sub_ne_zero (hunit i hi) (hunit j hj) haij
  apply hsub
  exact sub_eq_zero.mpr hij_cayley.symm

lemma cauchySchurKernel_cayley_ne_zero
    {x y : Complex} (hx : 1 - x ≠ 0) (hy : 1 - y ≠ 0)
    (hxy : x ≠ y) (hden : 1 - x * y ≠ 0) :
    cauchySchurKernel (schurCayley x) (schurCayley y) ≠ 0 := by
  have hsub :
      schurCayley y - schurCayley x ≠ 0 :=
    schurCayley_sub_ne_zero hx hy hxy
  have hcne : schurCayley x ≠ schurCayley y := by
    intro h
    apply hsub
    exact sub_eq_zero.mpr h.symm
  exact cauchySchurKernel_ne_zero hcne (schurCayley_add_ne_zero hx hy hden)

lemma schurNegCayley_add_eq
    (x y : Complex) (hx : x + 1 ≠ 0) (hy : y + 1 ≠ 0) :
    schurNegCayley y + schurNegCayley x =
      -(2 * (1 - x * y)) / ((y + 1) * (x + 1)) := by
  unfold schurNegCayley
  field_simp [hx, hy]
  ring

lemma schurNegCayley_sub_eq
    (x y : Complex) (hx : x + 1 ≠ 0) (hy : y + 1 ≠ 0) :
    schurNegCayley y - schurNegCayley x =
      (2 * (y - x)) / ((y + 1) * (x + 1)) := by
  unfold schurNegCayley
  field_simp [hx, hy]
  ring

lemma schurNegCayley_add_ne_zero
    {x y : Complex} (hx : x + 1 ≠ 0) (hy : y + 1 ≠ 0)
    (hxy : 1 - x * y ≠ 0) :
    schurNegCayley y + schurNegCayley x ≠ 0 := by
  have htwo : (2 : Complex) ≠ 0 := by norm_num
  rw [schurNegCayley_add_eq x y hx hy]
  exact div_ne_zero (neg_ne_zero.mpr (mul_ne_zero htwo hxy)) (mul_ne_zero hy hx)

lemma schurNegCayley_sub_ne_zero
    {x y : Complex} (hx : x + 1 ≠ 0) (hy : y + 1 ≠ 0)
    (hxy : x ≠ y) :
    schurNegCayley y - schurNegCayley x ≠ 0 := by
  have htwo : (2 : Complex) ≠ 0 := by norm_num
  rw [schurNegCayley_sub_eq x y hx hy]
  exact div_ne_zero (mul_ne_zero htwo (sub_ne_zero.mpr (Ne.symm hxy)))
    (mul_ne_zero hy hx)

lemma schurNegCayley_ne_one (x : Complex) (hx : x + 1 ≠ 0) :
    schurNegCayley x ≠ 1 := by
  unfold schurNegCayley
  intro h
  have h' : x - 1 = x + 1 := by
    simpa using (div_eq_iff hx).mp h
  have htwozero : (2 : Complex) = 0 := by
    calc
      (2 : Complex) = (x + 1) - (x - 1) := by ring
      _ = 0 := by rw [← h']; ring
  norm_num at htwozero

lemma schurNegCayley_ne_zero (x : Complex)
    (hunit : x + 1 ≠ 0) (hone : 1 - x ≠ 0) :
    schurNegCayley x ≠ 0 := by
  unfold schurNegCayley
  have hnum : x - 1 ≠ 0 := by
    intro h
    apply hone
    calc
      1 - x = -(x - 1) := by ring
      _ = 0 := by rw [h]; simp
  exact div_ne_zero hnum hunit

lemma schurNegCayley_comp_injective_of_injective
    {ι : Type*} (a : ι → Complex)
    (hunit : ∀ i, a i + 1 ≠ 0)
    (hinj : Function.Injective a) :
    Function.Injective (fun i => schurNegCayley (a i)) := by
  intro i j hij_cayley
  by_contra hij
  have haij : a i ≠ a j := by
    intro ha
    exact hij (hinj ha)
  have hsub : schurNegCayley (a j) - schurNegCayley (a i) ≠ 0 :=
    schurNegCayley_sub_ne_zero (hunit i) (hunit j) haij
  apply hsub
  exact sub_eq_zero.mpr hij_cayley.symm

lemma schurScalarKernel_eq_neg_cauchySchurKernel_neg_cayley
    (x y : Complex) (hx : x + 1 ≠ 0) (hy : y + 1 ≠ 0)
    (hxy : 1 - x * y ≠ 0) :
    schurScalarKernel x y =
      -cauchySchurKernel (schurNegCayley x) (schurNegCayley y) := by
  have hsum : schurNegCayley y + schurNegCayley x ≠ 0 :=
    schurNegCayley_add_ne_zero hx hy hxy
  have hdenprod : (y + 1) * (x + 1) ≠ 0 := mul_ne_zero hy hx
  have htwo : (2 : Complex) ≠ 0 := by norm_num
  have htop : 2 * (1 - x * y) ≠ 0 := mul_ne_zero htwo hxy
  unfold schurScalarKernel cauchySchurKernel
  rw [schurNegCayley_sub_eq x y hx hy, schurNegCayley_add_eq x y hx hy]
  field_simp [hxy, hsum, hdenprod, htop]

lemma schurNegCayley_pairwiseDenomNonzero
    {ι : Type*} (a : ι → Complex)
    (hunit : ∀ i, a i + 1 ≠ 0)
    (hden : schurPairwiseDenomNonzero a) :
    cauchyPairwiseDenomNonzero (fun i => schurNegCayley (a i)) := by
  intro i j hij
  exact schurNegCayley_add_ne_zero (hunit i) (hunit j) (hden i j hij)

def schurResolventProductList (a : List Complex) (z : Complex) : Complex :=
  (a.map fun x => schurScalarKernel x z).prod

def schurPairProductList : List Complex → Complex
  | [] => 1
  | x :: xs => (xs.map fun y => schurScalarKernel x y).prod * schurPairProductList xs

def cauchyPairProductList : List Complex → Complex
  | [] => 1
  | x :: xs => (xs.map fun y => cauchySchurKernel x y).prod * cauchyPairProductList xs

def cauchyPairProductFin {m : Nat} (a : Fin m → Complex) : Complex :=
  cauchyPairProductList (List.ofFn a)

def schurPairProductFin {m : Nat} (a : Fin m → Complex) : Complex :=
  schurPairProductList (List.ofFn a)

lemma schurPairProductList_map_inv_eq (xs : List Complex)
    (hzero : ∀ x ∈ xs, x ≠ 0) (hnodup : xs.Nodup)
    (hden : ∀ x ∈ xs, ∀ y ∈ xs, x ≠ y → 1 - x * y ≠ 0) :
    schurPairProductList (xs.map fun x => x⁻¹) = schurPairProductList xs := by
  induction xs with
  | nil =>
      simp [schurPairProductList]
  | cons x xs ih =>
      have hxnot : x ∉ xs := (List.nodup_cons.mp hnodup).1
      have hnodup_tail : xs.Nodup := (List.nodup_cons.mp hnodup).2
      have hzero_tail : ∀ y ∈ xs, y ≠ 0 := by
        intro y hy
        exact hzero y (by simp [hy])
      have hden_tail :
          ∀ y ∈ xs, ∀ z ∈ xs, y ≠ z → 1 - y * z ≠ 0 := by
        intro y hy z hz hyz
        exact hden y (by simp [hy]) z (by simp [hz]) hyz
      have htail :
          schurPairProductList (xs.map fun y => y⁻¹) = schurPairProductList xs :=
        ih hzero_tail hnodup_tail hden_tail
      have hhead :
          (xs.map fun y => schurScalarKernel x⁻¹ y⁻¹).prod =
            (xs.map fun y => schurScalarKernel x y).prod := by
        apply congrArg List.prod
        apply List.map_congr_left
        intro y hy
        have hxy : x ≠ y := by
          intro h
          exact hxnot (by simpa [h] using hy)
        exact schurScalarKernel_inv_nodes x y
          (hzero x (by simp)) (hzero y (by simp [hy]))
          (hden x (by simp) y (by simp [hy]) hxy)
      simp only [List.map_cons, schurPairProductList, List.map_map,
        Function.comp_def]
      rw [hhead, htail]

lemma schurPairProductFin_inv_nodes {m : Nat} (a : Fin m → Complex)
    (hzero : ∀ i, a i ≠ 0) (hinj : Function.Injective a)
    (hden : schurPairwiseDenomNonzero a) :
    schurPairProductFin (fun i => (a i)⁻¹) = schurPairProductFin a := by
  unfold schurPairProductFin
  simpa [List.map_ofFn] using
    schurPairProductList_map_inv_eq (List.ofFn a)
      (by
        intro x hx
        rcases List.mem_ofFn.mp hx with ⟨i, rfl⟩
        exact hzero i)
      (List.nodup_ofFn_ofInjective hinj)
      (by
        intro x hx y hy hxy
        rcases List.mem_ofFn.mp hx with ⟨i, rfl⟩
        rcases List.mem_ofFn.mp hy with ⟨j, rfl⟩
        exact hden i j (fun hij => hxy (by simp [hij])))

def schurAugmentedNodeFin {m : Nat} (a : Fin m → Complex) (z w : Complex) :
    Fin (m + 2) → Complex :=
  Fin.append a ![z, w]

def schurPfaffianList (a : List Complex) : Complex :=
  listPfaffian schurScalarKernel a

def cauchyPfaffianList (a : List Complex) : Complex :=
  listPfaffian cauchySchurKernel a

def schurPfaffianProductFormula (a : List Complex) : Prop :=
  schurPfaffianList a = schurPairProductList a

def cauchyPfaffianProductFormula (a : List Complex) : Prop :=
  cauchyPfaffianList a = cauchyPairProductList a

def schurPfaffianProductRecurrence (x : Complex) (xs : List Complex) : Prop :=
  (xs.zipIdx.map fun yi =>
      (-1 : Complex) ^ yi.2 * schurScalarKernel x yi.1 *
        schurPairProductList (xs.eraseIdx yi.2)).sum =
    schurPairProductList (x :: xs)

def cauchyPfaffianProductRecurrence (x : Complex) (xs : List Complex) : Prop :=
  (xs.zipIdx.map fun yi =>
      (-1 : Complex) ^ yi.2 * cauchySchurKernel x yi.1 *
        cauchyPairProductList (xs.eraseIdx yi.2)).sum =
    cauchyPairProductList (x :: xs)

def schurPfaffianNormalizedRecurrence (x : Complex) (xs : List Complex) : Prop :=
  (xs.zipIdx.map fun yi =>
      ((-1 : Complex) ^ yi.2 * schurScalarKernel x yi.1 *
        schurPairProductList (xs.eraseIdx yi.2)) *
        (schurPairProductList xs)⁻¹).sum =
    (xs.map fun y => schurScalarKernel x y).prod

def cauchyPfaffianNormalizedRecurrence (x : Complex) (xs : List Complex) : Prop :=
  (xs.zipIdx.map fun yi =>
      ((-1 : Complex) ^ yi.2 * cauchySchurKernel x yi.1 *
        cauchyPairProductList (xs.eraseIdx yi.2)) *
        (cauchyPairProductList xs)⁻¹).sum =
    (xs.map fun y => cauchySchurKernel x y).prod

lemma cauchyPfaffianNormalizedRecurrence_of_get_barycentric
    (x : Complex) (xs : List Complex)
    (hbar :
      (∑ i : Fin xs.length,
        cauchySchurKernel x (xs.get i) *
          (∏ j ∈ (Finset.univ.erase i),
            cauchySchurKernel (xs.get i) (xs.get j))⁻¹) =
        ∏ i : Fin xs.length, cauchySchurKernel x (xs.get i))
    (hratio :
      ∀ i : Fin xs.length,
        (((-1 : Complex) ^ (i : Nat) *
            cauchyPairProductList (xs.eraseIdx (i : Nat))) *
            (cauchyPairProductList xs)⁻¹) =
          (∏ j ∈ (Finset.univ.erase i),
            cauchySchurKernel (xs.get i) (xs.get j))⁻¹) :
    cauchyPfaffianNormalizedRecurrence x xs := by
  unfold cauchyPfaffianNormalizedRecurrence
  have hmap :
      (xs.zipIdx.map fun yi =>
          ((-1 : Complex) ^ yi.2 * cauchySchurKernel x yi.1 *
            cauchyPairProductList (xs.eraseIdx yi.2)) *
            (cauchyPairProductList xs)⁻¹) =
        xs.mapIdx fun i y =>
          ((-1 : Complex) ^ i * cauchySchurKernel x y *
            cauchyPairProductList (xs.eraseIdx i)) *
            (cauchyPairProductList xs)⁻¹ := by
    rw [List.mapIdx_eq_zipIdx_map]
  rw [hmap]
  have hsum :
      (xs.mapIdx fun i y =>
          ((-1 : Complex) ^ i * cauchySchurKernel x y *
            cauchyPairProductList (xs.eraseIdx i)) *
            (cauchyPairProductList xs)⁻¹).sum =
        ∑ i : Fin xs.length,
          cauchySchurKernel x (xs.get i) *
            (∏ j ∈ (Finset.univ.erase i),
              cauchySchurKernel (xs.get i) (xs.get j))⁻¹ := by
    rw [List.mapIdx_eq_ofFn]
    rw [List.sum_ofFn]
    refine Finset.sum_congr rfl ?_
    intro i hi
    have hr := hratio i
    calc
      ((-1 : Complex) ^ (i : Nat) * cauchySchurKernel x (xs.get i) *
            cauchyPairProductList (xs.eraseIdx (i : Nat))) *
            (cauchyPairProductList xs)⁻¹ =
          cauchySchurKernel x (xs.get i) *
            (((-1 : Complex) ^ (i : Nat) *
                cauchyPairProductList (xs.eraseIdx (i : Nat))) *
                (cauchyPairProductList xs)⁻¹) := by ring
      _ = cauchySchurKernel x (xs.get i) *
            (∏ j ∈ (Finset.univ.erase i),
              cauchySchurKernel (xs.get i) (xs.get j))⁻¹ := by
            rw [hr]
  have hlist :
      (xs.map fun y => cauchySchurKernel x y) =
        List.ofFn (fun i : Fin xs.length => cauchySchurKernel x (xs.get i)) := by
    calc
      (xs.map fun y => cauchySchurKernel x y) =
          ((List.ofFn xs.get).map fun y => cauchySchurKernel x y) := by
            exact (congrArg
              (fun l : List Complex => l.map fun y => cauchySchurKernel x y)
              (List.ofFn_get xs)).symm
      _ = List.ofFn ((fun y => cauchySchurKernel x y) ∘ xs.get) := by
            rw [List.map_ofFn]
      _ = List.ofFn (fun i : Fin xs.length => cauchySchurKernel x (xs.get i)) := by
            rfl
  have hprod :
      (xs.map fun y => cauchySchurKernel x y).prod =
        ∏ i : Fin xs.length, cauchySchurKernel x (xs.get i) := by
    rw [hlist]
    rw [List.prod_ofFn]
  rw [hsum, hprod]
  exact hbar

lemma cauchyPairProductList_ratio_of_factor
    (xs : List Complex) (i : Fin xs.length)
    (hfactor :
      cauchyPairProductList xs =
        cauchyPairProductList (xs.eraseIdx (i : Nat)) *
          ((-1 : Complex) ^ (i : Nat) *
            ∏ j ∈ (Finset.univ.erase i),
              cauchySchurKernel (xs.get i) (xs.get j)))
    (hprod : cauchyPairProductList xs ≠ 0) :
      (((-1 : Complex) ^ (i : Nat) *
          cauchyPairProductList (xs.eraseIdx (i : Nat))) *
          (cauchyPairProductList xs)⁻¹) =
        (∏ j ∈ (Finset.univ.erase i),
          cauchySchurKernel (xs.get i) (xs.get j))⁻¹ := by
  let A := cauchyPairProductList (xs.eraseIdx (i : Nat))
  let B := (-1 : Complex) ^ (i : Nat)
  let C := ∏ j ∈ (Finset.univ.erase i), cauchySchurKernel (xs.get i) (xs.get j)
  have hB : B ≠ 0 := by
    dsimp [B]
    exact pow_ne_zero _ (by norm_num : (-1 : Complex) ≠ 0)
  have hA : A ≠ 0 := by
    intro hzero
    apply hprod
    rw [hfactor]
    change A * (B * C) = 0
    rw [hzero]
    simp
  have hBC : B * C ≠ 0 := by
    intro hzero
    apply hprod
    rw [hfactor]
    change A * (B * C) = 0
    rw [hzero]
    simp
  have hC : C ≠ 0 := by
    intro hzero
    exact hBC (by simp [hzero])
  rw [hfactor]
  change (B * A) * (A * (B * C))⁻¹ = C⁻¹
  field_simp [hA, hB, hC]

lemma cauchyPairProductList_factor_eraseIdx
    (xs : List Complex) (i : Fin xs.length) :
    cauchyPairProductList xs =
      cauchyPairProductList (xs.eraseIdx (i : Nat)) *
        ((-1 : Complex) ^ (i : Nat) *
          ∏ j ∈ (Finset.univ.erase i),
            cauchySchurKernel (xs.get i) (xs.get j)) := by
  induction xs with
  | nil =>
      exact Fin.elim0 i
  | cons x xs ih =>
      cases i using Fin.cases with
      | zero =>
          simp [cauchyPairProductList, List.eraseIdx_zero]
          rw [prod_univ_erase_eq_succAbove]
          simp [Fin.prod_univ_fun_getElem, mul_comm]
      | succ i =>
          simp [cauchyPairProductList, List.eraseIdx_cons_succ]
          have htail := ih i
          have hhead :
              (List.map (fun y => cauchySchurKernel x y) xs).prod =
                cauchySchurKernel x (xs.get i) *
                  (List.map (fun y => cauchySchurKernel x y)
                    (xs.eraseIdx (i : Nat))).prod := by
            have hi_map :
                (i : Nat) < (List.map (fun y => cauchySchurKernel x y) xs).length := by
              simp
            have h := List.CommMonoid.mul_prod_eraseIdx
              (l := List.map (fun y => cauchySchurKernel x y) xs)
              (i := (i : Nat)) hi_map
            rw [List.eraseIdx_map] at h
            simpa using h.symm
          rw [hhead, htail]
          erw [cauchyKernel_product_cons_erase_succ]
          rw [cauchySchurKernel_swap]
          ring

lemma cauchyPairProductList_ratio
    (xs : List Complex) (i : Fin xs.length)
    (hprod : cauchyPairProductList xs ≠ 0) :
      (((-1 : Complex) ^ (i : Nat) *
          cauchyPairProductList (xs.eraseIdx (i : Nat))) *
          (cauchyPairProductList xs)⁻¹) =
        (∏ j ∈ (Finset.univ.erase i),
          cauchySchurKernel (xs.get i) (xs.get j))⁻¹ :=
  cauchyPairProductList_ratio_of_factor xs i
    (cauchyPairProductList_factor_eraseIdx xs i) hprod

lemma schurPairProductList_ratio_of_factor
    (xs : List Complex) (i : Fin xs.length)
    (hfactor :
      schurPairProductList xs =
        schurPairProductList (xs.eraseIdx (i : Nat)) *
          ((-1 : Complex) ^ (i : Nat) *
            ∏ j ∈ (Finset.univ.erase i),
              schurScalarKernel (xs.get i) (xs.get j)))
    (hprod : schurPairProductList xs ≠ 0) :
      (((-1 : Complex) ^ (i : Nat) *
          schurPairProductList (xs.eraseIdx (i : Nat))) *
          (schurPairProductList xs)⁻¹) =
        (∏ j ∈ (Finset.univ.erase i),
          schurScalarKernel (xs.get i) (xs.get j))⁻¹ := by
  let A := schurPairProductList (xs.eraseIdx (i : Nat))
  let B := (-1 : Complex) ^ (i : Nat)
  let C := ∏ j ∈ (Finset.univ.erase i), schurScalarKernel (xs.get i) (xs.get j)
  have hB : B ≠ 0 := by
    dsimp [B]
    exact pow_ne_zero _ (by norm_num : (-1 : Complex) ≠ 0)
  have hA : A ≠ 0 := by
    intro hzero
    apply hprod
    rw [hfactor]
    change A * (B * C) = 0
    rw [hzero]
    simp
  have hBC : B * C ≠ 0 := by
    intro hzero
    apply hprod
    rw [hfactor]
    change A * (B * C) = 0
    rw [hzero]
    simp
  have hC : C ≠ 0 := by
    intro hzero
    exact hBC (by simp [hzero])
  rw [hfactor]
  change (B * A) * (A * (B * C))⁻¹ = C⁻¹
  field_simp [hA, hB, hC]

lemma schurPairProductList_factor_eraseIdx
    (xs : List Complex) (i : Fin xs.length) :
    schurPairProductList xs =
      schurPairProductList (xs.eraseIdx (i : Nat)) *
        ((-1 : Complex) ^ (i : Nat) *
          ∏ j ∈ (Finset.univ.erase i),
            schurScalarKernel (xs.get i) (xs.get j)) := by
  induction xs with
  | nil =>
      exact Fin.elim0 i
  | cons x xs ih =>
      cases i using Fin.cases with
      | zero =>
          simp [schurPairProductList, List.eraseIdx_zero]
          rw [prod_univ_erase_eq_succAbove]
          simp [Fin.prod_univ_fun_getElem, mul_comm]
      | succ i =>
          simp [schurPairProductList, List.eraseIdx_cons_succ]
          have htail := ih i
          have hhead :
              (List.map (fun y => schurScalarKernel x y) xs).prod =
                schurScalarKernel x (xs.get i) *
                  (List.map (fun y => schurScalarKernel x y)
                    (xs.eraseIdx (i : Nat))).prod := by
            have hi_map :
                (i : Nat) < (List.map (fun y => schurScalarKernel x y) xs).length := by
              simp
            have h := List.CommMonoid.mul_prod_eraseIdx
              (l := List.map (fun y => schurScalarKernel x y) xs)
              (i := (i : Nat)) hi_map
            rw [List.eraseIdx_map] at h
            simpa using h.symm
          rw [hhead, htail]
          erw [schurKernel_product_cons_erase_succ]
          rw [schurScalarKernel_swap]
          ring

lemma schurPairProductList_ratio
    (xs : List Complex) (i : Fin xs.length)
    (hprod : schurPairProductList xs ≠ 0) :
      (((-1 : Complex) ^ (i : Nat) *
          schurPairProductList (xs.eraseIdx (i : Nat))) *
          (schurPairProductList xs)⁻¹) =
        (∏ j ∈ (Finset.univ.erase i),
          schurScalarKernel (xs.get i) (xs.get j))⁻¹ :=
  schurPairProductList_ratio_of_factor xs i
    (schurPairProductList_factor_eraseIdx xs i) hprod

lemma schurPfaffianNormalizedRecurrence_of_get_barycentric
    (x : Complex) (xs : List Complex)
    (hbar :
      (∑ i : Fin xs.length,
        schurScalarKernel x (xs.get i) *
          (∏ j ∈ (Finset.univ.erase i),
            schurScalarKernel (xs.get i) (xs.get j))⁻¹) =
        ∏ i : Fin xs.length, schurScalarKernel x (xs.get i))
    (hratio :
      ∀ i : Fin xs.length,
        (((-1 : Complex) ^ (i : Nat) *
            schurPairProductList (xs.eraseIdx (i : Nat))) *
            (schurPairProductList xs)⁻¹) =
          (∏ j ∈ (Finset.univ.erase i),
            schurScalarKernel (xs.get i) (xs.get j))⁻¹) :
    schurPfaffianNormalizedRecurrence x xs := by
  unfold schurPfaffianNormalizedRecurrence
  have hmap :
      (xs.zipIdx.map fun yi =>
          ((-1 : Complex) ^ yi.2 * schurScalarKernel x yi.1 *
            schurPairProductList (xs.eraseIdx yi.2)) *
            (schurPairProductList xs)⁻¹) =
        xs.mapIdx fun i y =>
          ((-1 : Complex) ^ i * schurScalarKernel x y *
            schurPairProductList (xs.eraseIdx i)) *
            (schurPairProductList xs)⁻¹ := by
    rw [List.mapIdx_eq_zipIdx_map]
  rw [hmap]
  have hsum :
      (xs.mapIdx fun i y =>
          ((-1 : Complex) ^ i * schurScalarKernel x y *
            schurPairProductList (xs.eraseIdx i)) *
            (schurPairProductList xs)⁻¹).sum =
        ∑ i : Fin xs.length,
          schurScalarKernel x (xs.get i) *
            (∏ j ∈ (Finset.univ.erase i),
              schurScalarKernel (xs.get i) (xs.get j))⁻¹ := by
    rw [List.mapIdx_eq_ofFn]
    rw [List.sum_ofFn]
    refine Finset.sum_congr rfl ?_
    intro i hi
    have hr := hratio i
    calc
      ((-1 : Complex) ^ (i : Nat) * schurScalarKernel x (xs.get i) *
            schurPairProductList (xs.eraseIdx (i : Nat))) *
            (schurPairProductList xs)⁻¹ =
          schurScalarKernel x (xs.get i) *
            (((-1 : Complex) ^ (i : Nat) *
                schurPairProductList (xs.eraseIdx (i : Nat))) *
                (schurPairProductList xs)⁻¹) := by ring
      _ = schurScalarKernel x (xs.get i) *
            (∏ j ∈ (Finset.univ.erase i),
              schurScalarKernel (xs.get i) (xs.get j))⁻¹ := by
            rw [hr]
  have hlist :
      (xs.map fun y => schurScalarKernel x y) =
        List.ofFn (fun i : Fin xs.length => schurScalarKernel x (xs.get i)) := by
    calc
      (xs.map fun y => schurScalarKernel x y) =
          ((List.ofFn xs.get).map fun y => schurScalarKernel x y) := by
            exact (congrArg
              (fun l : List Complex => l.map fun y => schurScalarKernel x y)
              (List.ofFn_get xs)).symm
      _ = List.ofFn ((fun y => schurScalarKernel x y) ∘ xs.get) := by
            rw [List.map_ofFn]
      _ = List.ofFn (fun i : Fin xs.length => schurScalarKernel x (xs.get i)) := by
            rfl
  have hprod :
      (xs.map fun y => schurScalarKernel x y).prod =
        ∏ i : Fin xs.length, schurScalarKernel x (xs.get i) := by
    rw [hlist]
    rw [List.prod_ofFn]
  rw [hsum, hprod]
  exact hbar

lemma schurPfaffianNormalizedRecurrence_of_get_barycentric_auto
    (x : Complex) (xs : List Complex)
    (hbar :
      (∑ i : Fin xs.length,
        schurScalarKernel x (xs.get i) *
          (∏ j ∈ (Finset.univ.erase i),
            schurScalarKernel (xs.get i) (xs.get j))⁻¹) =
        ∏ i : Fin xs.length, schurScalarKernel x (xs.get i))
    (hprod : schurPairProductList xs ≠ 0) :
    schurPfaffianNormalizedRecurrence x xs :=
  schurPfaffianNormalizedRecurrence_of_get_barycentric x xs hbar
    (fun i => schurPairProductList_ratio xs i hprod)

lemma schurPfaffianNormalizedRecurrence_one_of_weight_sum
    (xs : List Complex)
    (hodd : Odd xs.length)
    (hnotone : ∀ i : Fin xs.length, xs.get i ≠ 1)
    (hweight :
      (∑ i : Fin xs.length,
        (∏ j ∈ (Finset.univ.erase i),
          schurScalarKernel (xs.get i) (xs.get j))⁻¹) = 1)
    (hprod : schurPairProductList xs ≠ 0) :
    schurPfaffianNormalizedRecurrence 1 xs := by
  apply schurPfaffianNormalizedRecurrence_of_get_barycentric_auto
  · calc
      (∑ i : Fin xs.length,
          schurScalarKernel 1 (xs.get i) *
            (∏ j ∈ Finset.univ.erase i,
              schurScalarKernel (xs.get i) (xs.get j))⁻¹) =
          ∑ i : Fin xs.length,
            -((∏ j ∈ Finset.univ.erase i,
              schurScalarKernel (xs.get i) (xs.get j))⁻¹) := by
            refine Finset.sum_congr rfl ?_
            intro i hi
            rw [schurScalarKernel_one_left (xs.get i) (hnotone i)]
            ring
      _ = -∑ i : Fin xs.length,
            (∏ j ∈ Finset.univ.erase i,
              schurScalarKernel (xs.get i) (xs.get j))⁻¹ := by
            rw [Finset.sum_neg_distrib]
      _ = -1 := by rw [hweight]
      _ = ∏ i : Fin xs.length, schurScalarKernel 1 (xs.get i) := by
            calc
              (-1 : Complex) =
                  ∏ i : Fin xs.length, (-1 : Complex) := by
                    rw [prod_const]
                    simpa [Finset.card_univ] using (Odd.neg_one_pow hodd).symm
              _ = ∏ i : Fin xs.length, schurScalarKernel 1 (xs.get i) := by
                    refine Finset.prod_congr rfl ?_
                    intro i hi
                    exact (schurScalarKernel_one_left (xs.get i) (hnotone i)).symm
  · exact hprod

lemma schurPfaffianProductRecurrence_iff_normalized
    (x : Complex) (xs : List Complex)
    (hprod : schurPairProductList xs ≠ 0) :
    schurPfaffianProductRecurrence x xs ↔
      schurPfaffianNormalizedRecurrence x xs := by
  constructor
  · intro hrec
    unfold schurPfaffianProductRecurrence at hrec
    unfold schurPfaffianNormalizedRecurrence
    rw [List.sum_map_mul_right]
    rw [hrec]
    simp [schurPairProductList, hprod]
  · intro hnorm
    unfold schurPfaffianNormalizedRecurrence at hnorm
    unfold schurPfaffianProductRecurrence
    have hmul := congrArg (fun t : Complex => t * schurPairProductList xs) hnorm
    rw [List.sum_map_mul_right] at hmul
    simpa [hprod, schurPairProductList] using hmul

lemma cauchyPfaffianProductRecurrence_iff_normalized
    (x : Complex) (xs : List Complex)
    (hprod : cauchyPairProductList xs ≠ 0) :
    cauchyPfaffianProductRecurrence x xs ↔
      cauchyPfaffianNormalizedRecurrence x xs := by
  constructor
  · intro hrec
    unfold cauchyPfaffianProductRecurrence at hrec
    unfold cauchyPfaffianNormalizedRecurrence
    rw [List.sum_map_mul_right]
    rw [hrec]
    simp [cauchyPairProductList, hprod]
  · intro hnorm
    unfold cauchyPfaffianNormalizedRecurrence at hnorm
    unfold cauchyPfaffianProductRecurrence
    have hmul := congrArg (fun t : Complex => t * cauchyPairProductList xs) hnorm
    rw [List.sum_map_mul_right] at hmul
    simpa [hprod, cauchyPairProductList] using hmul

lemma schurPfaffianProductRecurrence_singleton (x y : Complex) :
    schurPfaffianProductRecurrence x [y] := by
  simp [schurPfaffianProductRecurrence, schurPairProductList]

lemma cauchyPfaffianProductRecurrence_singleton (x y : Complex) :
    cauchyPfaffianProductRecurrence x [y] := by
  simp [cauchyPfaffianProductRecurrence, cauchyPairProductList]

lemma schurPfaffianNormalizedRecurrence_singleton (x y : Complex) :
    schurPfaffianNormalizedRecurrence x [y] := by
  simp [schurPfaffianNormalizedRecurrence, schurPairProductList]

lemma cauchyPfaffianNormalizedRecurrence_singleton (x y : Complex) :
    cauchyPfaffianNormalizedRecurrence x [y] := by
  simp [cauchyPfaffianNormalizedRecurrence, cauchyPairProductList]

def cauchyOddAuxPolynomial {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (u : ι → Complex) : Polynomial Complex :=
  Polynomial.C ((2 : Complex)⁻¹) *
    Polynomial.divX
      ((∏ i ∈ s, (Polynomial.X + Polynomial.C (u i))) +
        (∏ i ∈ s, (Polynomial.X - Polynomial.C (u i))))

def cauchyEvenAuxPolynomial {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (u : ι → Complex) : Polynomial Complex :=
  Polynomial.C ((2 : Complex)⁻¹) *
    Polynomial.divX
      ((∏ i ∈ s, (Polynomial.X + Polynomial.C (u i))) -
        (∏ i ∈ s, (Polynomial.X - Polynomial.C (u i))))

lemma cauchyOddAuxPolynomial_eval
    {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (u : ι → Complex)
    (hodd : Odd s.card) {i : ι} (hi : i ∈ s) (hui : u i ≠ 0) :
    Polynomial.eval (u i) (cauchyOddAuxPolynomial s u) =
      ∏ j ∈ s.erase i, (u i + u j) := by
  let R : Polynomial Complex :=
    (∏ i ∈ s, (Polynomial.X + Polynomial.C (u i))) +
      (∏ i ∈ s, (Polynomial.X - Polynomial.C (u i)))
  have hcoeff0 : R.coeff 0 = 0 := by
    simp [R, Polynomial.coeff_zero_prod, Finset.prod_neg, hodd.neg_one_pow]
  have hplus :
      Polynomial.eval (u i) (∏ j ∈ s, (Polynomial.X + Polynomial.C (u j))) =
        (2 * u i) * ∏ j ∈ s.erase i, (u i + u j) := by
    rw [Polynomial.eval_prod]
    simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
    rw [← Finset.mul_prod_erase s (fun j => u i + u j) hi]
    ring
  have hminus :
      Polynomial.eval (u i) (∏ j ∈ s, (Polynomial.X - Polynomial.C (u j))) = 0 := by
    rw [Polynomial.eval_prod]
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    exact Finset.prod_eq_zero_iff.mpr ⟨i, hi, sub_self (u i)⟩
  have hReval : Polynomial.eval (u i) R =
      (2 * u i) * ∏ j ∈ s.erase i, (u i + u j) := by
    simp [R, hplus, hminus]
  have hmul := congrArg (fun P : Polynomial Complex => Polynomial.eval (u i) P)
    (Polynomial.divX_mul_X_add R)
  have hmul' : Polynomial.eval (u i) (Polynomial.divX R) * u i =
      (2 * u i) * ∏ j ∈ s.erase i, (u i + u j) := by
    simpa [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X,
      Polynomial.eval_C, hcoeff0, hReval] using hmul
  have hdiv : Polynomial.eval (u i) (Polynomial.divX R) =
      2 * ∏ j ∈ s.erase i, (u i + u j) := by
    apply mul_right_cancel₀ hui
    simpa [mul_assoc, mul_left_comm, mul_comm] using hmul'
  simp [cauchyOddAuxPolynomial, R, hdiv]

lemma cauchyEvenAuxPolynomial_eval
    {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (u : ι → Complex)
    (heven : Even s.card) {i : ι} (hi : i ∈ s) (hui : u i ≠ 0) :
    Polynomial.eval (u i) (cauchyEvenAuxPolynomial s u) =
      ∏ j ∈ s.erase i, (u i + u j) := by
  let R : Polynomial Complex :=
    (∏ i ∈ s, (Polynomial.X + Polynomial.C (u i))) -
      (∏ i ∈ s, (Polynomial.X - Polynomial.C (u i)))
  have hcoeff0 : R.coeff 0 = 0 := by
    simp [R, Polynomial.coeff_zero_prod, Finset.prod_neg, heven.neg_one_pow]
  have hplus :
      Polynomial.eval (u i) (∏ j ∈ s, (Polynomial.X + Polynomial.C (u j))) =
        (2 * u i) * ∏ j ∈ s.erase i, (u i + u j) := by
    rw [Polynomial.eval_prod]
    simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
    rw [← Finset.mul_prod_erase s (fun j => u i + u j) hi]
    ring
  have hminus :
      Polynomial.eval (u i) (∏ j ∈ s, (Polynomial.X - Polynomial.C (u j))) = 0 := by
    rw [Polynomial.eval_prod]
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    exact Finset.prod_eq_zero_iff.mpr ⟨i, hi, sub_self (u i)⟩
  have hReval : Polynomial.eval (u i) R =
      (2 * u i) * ∏ j ∈ s.erase i, (u i + u j) := by
    simp [R, hplus, hminus]
  have hmul := congrArg (fun P : Polynomial Complex => Polynomial.eval (u i) P)
    (Polynomial.divX_mul_X_add R)
  have hmul' : Polynomial.eval (u i) (Polynomial.divX R) * u i =
      (2 * u i) * ∏ j ∈ s.erase i, (u i + u j) := by
    simpa [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X,
      Polynomial.eval_C, hcoeff0, hReval] using hmul
  have hdiv : Polynomial.eval (u i) (Polynomial.divX R) =
      2 * ∏ j ∈ s.erase i, (u i + u j) := by
    apply mul_right_cancel₀ hui
    simpa [mul_assoc, mul_left_comm, mul_comm] using hmul'
  simp [cauchyEvenAuxPolynomial, R, hdiv]

lemma cauchyOddAuxPolynomial_coeff_card_sub_one
    {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (u : ι → Complex)
    (hs : 0 < s.card) :
    (cauchyOddAuxPolynomial s u).coeff (s.card - 1) = 1 := by
  let R : Polynomial Complex :=
    (∏ i ∈ s, (Polynomial.X + Polynomial.C (u i))) +
      (∏ i ∈ s, (Polynomial.X - Polynomial.C (u i)))
  have hplus : (∏ i ∈ s, (Polynomial.X + Polynomial.C (u i))).coeff s.card = 1 := by
    have h := (Polynomial.monic_prod_X_sub_C (fun i => -u i) s).coeff_natDegree
    rw [Polynomial.natDegree_finsetProd_X_sub_C_eq_card] at h
    simpa [sub_neg_eq_add] using h
  have hminus : (∏ i ∈ s, (Polynomial.X - Polynomial.C (u i))).coeff s.card = 1 := by
    have h := (Polynomial.monic_prod_X_sub_C u s).coeff_natDegree
    rw [Polynomial.natDegree_finsetProd_X_sub_C_eq_card] at h
    simpa using h
  have hRcoeff : R.coeff s.card = 2 := by
    simp [R, Polynomial.coeff_add, hplus, hminus]
    norm_num
  have hsucc : s.card - 1 + 1 = s.card := Nat.sub_add_cancel hs
  simp [cauchyOddAuxPolynomial, R, Polynomial.coeff_C_mul,
    Polynomial.coeff_divX, hsucc, hRcoeff]

lemma cauchyEvenAuxPolynomial_coeff_card_sub_one
    {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (u : ι → Complex)
    (hs : 0 < s.card) :
    (cauchyEvenAuxPolynomial s u).coeff (s.card - 1) = 0 := by
  let R : Polynomial Complex :=
    (∏ i ∈ s, (Polynomial.X + Polynomial.C (u i))) -
      (∏ i ∈ s, (Polynomial.X - Polynomial.C (u i)))
  have hplus : (∏ i ∈ s, (Polynomial.X + Polynomial.C (u i))).coeff s.card = 1 := by
    have h := (Polynomial.monic_prod_X_sub_C (fun i => -u i) s).coeff_natDegree
    rw [Polynomial.natDegree_finsetProd_X_sub_C_eq_card] at h
    simpa [sub_neg_eq_add] using h
  have hminus : (∏ i ∈ s, (Polynomial.X - Polynomial.C (u i))).coeff s.card = 1 := by
    have h := (Polynomial.monic_prod_X_sub_C u s).coeff_natDegree
    rw [Polynomial.natDegree_finsetProd_X_sub_C_eq_card] at h
    simpa using h
  have hRcoeff : R.coeff s.card = 0 := by
    simp [R, hplus, hminus]
  have hsucc : s.card - 1 + 1 = s.card := Nat.sub_add_cancel hs
  simp [cauchyEvenAuxPolynomial, R, Polynomial.coeff_C_mul,
    Polynomial.coeff_divX, hsucc, hRcoeff]

lemma cauchyOddAuxPolynomial_degree_lt_card
    {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (u : ι → Complex)
    (hs : 0 < s.card) :
    (cauchyOddAuxPolynomial s u).degree < (s.card : WithBot Nat) := by
  let R : Polynomial Complex :=
    (∏ i ∈ s, (Polynomial.X + Polynomial.C (u i))) +
      (∏ i ∈ s, (Polynomial.X - Polynomial.C (u i)))
  have hplus_nat : (∏ i ∈ s, (Polynomial.X + Polynomial.C (u i))).natDegree = s.card := by
    simpa [sub_neg_eq_add] using
      (Polynomial.natDegree_finsetProd_X_sub_C_eq_card (s := s) (f := fun i => -u i))
  have hminus_nat : (∏ i ∈ s, (Polynomial.X - Polynomial.C (u i))).natDegree = s.card := by
    simp [Polynomial.natDegree_finsetProd_X_sub_C_eq_card]
  have hRnat : R.natDegree ≤ s.card := by
    have h0 := Polynomial.natDegree_add_le
      (∏ i ∈ s, (Polynomial.X + Polynomial.C (u i)))
      (∏ i ∈ s, (Polynomial.X - Polynomial.C (u i)))
    have hmax :
        max (∏ i ∈ s, (Polynomial.X + Polynomial.C (u i))).natDegree
          (∏ i ∈ s, (Polynomial.X - Polynomial.C (u i))).natDegree ≤ s.card := by
      rw [hplus_nat, hminus_nat]
      simp
    exact le_trans (by simpa [R] using h0) hmax
  have hdivnat : (Polynomial.divX R).natDegree ≤ s.card - 1 := by
    rw [Polynomial.natDegree_divX_eq_natDegree_tsub_one]
    exact Nat.sub_le_sub_right hRnat 1
  have hauxnat : (cauchyOddAuxPolynomial s u).natDegree ≤ s.card - 1 := by
    calc
      (cauchyOddAuxPolynomial s u).natDegree ≤
          (Polynomial.C ((2 : Complex)⁻¹)).natDegree + (Polynomial.divX R).natDegree := by
        simpa [cauchyOddAuxPolynomial, R] using (Polynomial.natDegree_mul_le
          (p := Polynomial.C ((2 : Complex)⁻¹)) (q := Polynomial.divX R))
      _ = (Polynomial.divX R).natDegree := by simp
      _ ≤ s.card - 1 := hdivnat
  exact lt_of_le_of_lt
    (le_trans Polynomial.degree_le_natDegree (WithBot.coe_le_coe.mpr hauxnat))
    (WithBot.coe_lt_coe.mpr (Nat.sub_one_lt (Nat.ne_of_gt hs)))

lemma cauchyEvenAuxPolynomial_degree_lt_card
    {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (u : ι → Complex)
    (hs : 0 < s.card) :
    (cauchyEvenAuxPolynomial s u).degree < (s.card : WithBot Nat) := by
  let R : Polynomial Complex :=
    (∏ i ∈ s, (Polynomial.X + Polynomial.C (u i))) -
      (∏ i ∈ s, (Polynomial.X - Polynomial.C (u i)))
  have hplus_nat : (∏ i ∈ s, (Polynomial.X + Polynomial.C (u i))).natDegree = s.card := by
    simpa [sub_neg_eq_add] using
      (Polynomial.natDegree_finsetProd_X_sub_C_eq_card (s := s) (f := fun i => -u i))
  have hminus_nat : (∏ i ∈ s, (Polynomial.X - Polynomial.C (u i))).natDegree = s.card := by
    simp [Polynomial.natDegree_finsetProd_X_sub_C_eq_card]
  have hRnat : R.natDegree ≤ s.card := by
    have h0 := Polynomial.natDegree_sub_le
      (∏ i ∈ s, (Polynomial.X + Polynomial.C (u i)))
      (∏ i ∈ s, (Polynomial.X - Polynomial.C (u i)))
    have hmax :
        max (∏ i ∈ s, (Polynomial.X + Polynomial.C (u i))).natDegree
          (∏ i ∈ s, (Polynomial.X - Polynomial.C (u i))).natDegree ≤ s.card := by
      rw [hplus_nat, hminus_nat]
      simp
    exact le_trans (by simpa [R] using h0) hmax
  have hdivnat : (Polynomial.divX R).natDegree ≤ s.card - 1 := by
    rw [Polynomial.natDegree_divX_eq_natDegree_tsub_one]
    exact Nat.sub_le_sub_right hRnat 1
  have hauxnat : (cauchyEvenAuxPolynomial s u).natDegree ≤ s.card - 1 := by
    calc
      (cauchyEvenAuxPolynomial s u).natDegree ≤
          (Polynomial.C ((2 : Complex)⁻¹)).natDegree + (Polynomial.divX R).natDegree := by
        simpa [cauchyEvenAuxPolynomial, R] using (Polynomial.natDegree_mul_le
          (p := Polynomial.C ((2 : Complex)⁻¹)) (q := Polynomial.divX R))
      _ = (Polynomial.divX R).natDegree := by simp
      _ ≤ s.card - 1 := hdivnat
  exact lt_of_le_of_lt
    (le_trans Polynomial.degree_le_natDegree (WithBot.coe_le_coe.mpr hauxnat))
    (WithBot.coe_lt_coe.mpr (Nat.sub_one_lt (Nat.ne_of_gt hs)))

lemma cauchyBarycentricRawWeightSum_eq_one
    {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (u : ι → Complex)
    (hodd : Odd s.card) (hinj : Set.InjOn u s)
    (hnonzero : ∀ i ∈ s, u i ≠ 0) :
    (∑ i ∈ s,
        (∏ j ∈ s.erase i, (u i + u j)) /
          ∏ j ∈ s.erase i, (u i - u j)) = 1 := by
  have hs : 0 < s.card := hodd.pos
  have hlag :=
    Lagrange.coeff_eq_sum (s := s) (v := u) (P := cauchyOddAuxPolynomial s u)
      hinj (cauchyOddAuxPolynomial_degree_lt_card s u hs)
  calc
    (∑ i ∈ s,
        (∏ j ∈ s.erase i, (u i + u j)) /
          ∏ j ∈ s.erase i, (u i - u j))
        = ∑ i ∈ s, Polynomial.eval (u i) (cauchyOddAuxPolynomial s u) /
          ∏ j ∈ s.erase i, (u i - u j) := by
            refine Finset.sum_congr rfl ?_
            intro i hi
            rw [cauchyOddAuxPolynomial_eval s u hodd hi (hnonzero i hi)]
    _ = (cauchyOddAuxPolynomial s u).coeff (s.card - 1) := hlag.symm
    _ = 1 := cauchyOddAuxPolynomial_coeff_card_sub_one s u hs

lemma cauchyBarycentricRawWeightSum_eq_zero_of_even
    {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (u : ι → Complex)
    (heven : Even s.card) (hinj : Set.InjOn u s)
    (hnonzero : ∀ i ∈ s, u i ≠ 0) :
    (∑ i ∈ s,
        (∏ j ∈ s.erase i, (u i + u j)) /
          ∏ j ∈ s.erase i, (u i - u j)) = 0 := by
  by_cases hs0 : s.card = 0
  · have hs_empty : s = ∅ := Finset.card_eq_zero.mp hs0
    simp [hs_empty]
  · have hs : 0 < s.card := Nat.pos_of_ne_zero hs0
    have hlag :=
      Lagrange.coeff_eq_sum (s := s) (v := u) (P := cauchyEvenAuxPolynomial s u)
        hinj (cauchyEvenAuxPolynomial_degree_lt_card s u hs)
    calc
      (∑ i ∈ s,
          (∏ j ∈ s.erase i, (u i + u j)) /
            ∏ j ∈ s.erase i, (u i - u j))
          = ∑ i ∈ s, Polynomial.eval (u i) (cauchyEvenAuxPolynomial s u) /
            ∏ j ∈ s.erase i, (u i - u j) := by
              refine Finset.sum_congr rfl ?_
              intro i hi
              rw [cauchyEvenAuxPolynomial_eval s u heven hi (hnonzero i hi)]
      _ = (cauchyEvenAuxPolynomial s u).coeff (s.card - 1) := hlag.symm
      _ = 0 := cauchyEvenAuxPolynomial_coeff_card_sub_one s u hs

lemma cauchyKernelProduct_erase_inv_eq_rawWeight
    {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (u : ι → Complex)
    (hodd : Odd s.card) {i : ι} (hi : i ∈ s) :
    (∏ j ∈ s.erase i, cauchySchurKernel (u i) (u j))⁻¹ =
      (∏ j ∈ s.erase i, (u i + u j)) /
        ∏ j ∈ s.erase i, (u i - u j) := by
  have herase_even : Even (s.erase i).card := by
    rw [Finset.card_erase_of_mem hi]
    exact Nat.Odd.sub_odd hodd odd_one
  have hnum : (∏ j ∈ s.erase i, (u j + u i)) =
      ∏ j ∈ s.erase i, (u i + u j) := by
    refine Finset.prod_congr rfl ?_
    intro j hj
    ring
  have hden : (∏ j ∈ s.erase i, (u j - u i)) =
      ∏ j ∈ s.erase i, (u i - u j) := by
    calc
      (∏ j ∈ s.erase i, (u j - u i)) =
          ∏ j ∈ s.erase i, -(u i - u j) := by
            refine Finset.prod_congr rfl ?_
            intro j hj
            ring
      _ = (-1 : Complex) ^ (s.erase i).card *
          ∏ j ∈ s.erase i, (u i - u j) := by
            rw [Finset.prod_neg]
      _ = ∏ j ∈ s.erase i, (u i - u j) := by
            rw [herase_even.neg_one_pow]
            simp
  unfold cauchySchurKernel
  rw [Finset.prod_div_distrib, inv_div]
  rw [hnum, hden]

lemma cauchyKernelProduct_erase_inv_eq_neg_rawWeight_of_even
    {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (u : ι → Complex)
    (heven : Even s.card) {i : ι} (hi : i ∈ s) :
    (∏ j ∈ s.erase i, cauchySchurKernel (u i) (u j))⁻¹ =
      -((∏ j ∈ s.erase i, (u i + u j)) /
        ∏ j ∈ s.erase i, (u i - u j)) := by
  have hspos : 0 < s.card := Finset.card_pos.mpr ⟨i, hi⟩
  have herase_odd : Odd (s.erase i).card := by
    rw [Finset.card_erase_of_mem hi]
    rcases heven with ⟨k, hk⟩
    rw [hk]
    use k - 1
    omega
  have hnum : (∏ j ∈ s.erase i, (u j + u i)) =
      ∏ j ∈ s.erase i, (u i + u j) := by
    refine Finset.prod_congr rfl ?_
    intro j hj
    ring
  have hden : (∏ j ∈ s.erase i, (u j - u i)) =
      -∏ j ∈ s.erase i, (u i - u j) := by
    calc
      (∏ j ∈ s.erase i, (u j - u i)) =
          ∏ j ∈ s.erase i, -(u i - u j) := by
            refine Finset.prod_congr rfl ?_
            intro j hj
            ring
      _ = (-1 : Complex) ^ (s.erase i).card *
          ∏ j ∈ s.erase i, (u i - u j) := by
            rw [Finset.prod_neg]
      _ = -∏ j ∈ s.erase i, (u i - u j) := by
            rw [herase_odd.neg_one_pow]
            ring
  unfold cauchySchurKernel
  rw [Finset.prod_div_distrib, inv_div]
  rw [hnum, hden]
  ring

lemma cauchyBarycentricKernelWeightSum_eq_one
    {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (u : ι → Complex)
    (hodd : Odd s.card) (hinj : Set.InjOn u s)
    (hnonzero : ∀ i ∈ s, u i ≠ 0) :
    (∑ i ∈ s,
        (∏ j ∈ s.erase i, cauchySchurKernel (u i) (u j))⁻¹) = 1 := by
  calc
    (∑ i ∈ s,
        (∏ j ∈ s.erase i, cauchySchurKernel (u i) (u j))⁻¹)
        = ∑ i ∈ s,
            (∏ j ∈ s.erase i, (u i + u j)) /
              ∏ j ∈ s.erase i, (u i - u j) := by
            refine Finset.sum_congr rfl ?_
            intro i hi
            rw [cauchyKernelProduct_erase_inv_eq_rawWeight s u hodd hi]
    _ = 1 := cauchyBarycentricRawWeightSum_eq_one s u hodd hinj hnonzero

lemma cauchyBarycentricKernelWeightSum_eq_zero_of_even
    {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (u : ι → Complex)
    (heven : Even s.card) (hinj : Set.InjOn u s)
    (hnonzero : ∀ i ∈ s, u i ≠ 0) :
    (∑ i ∈ s,
        (∏ j ∈ s.erase i, cauchySchurKernel (u i) (u j))⁻¹) = 0 := by
  calc
    (∑ i ∈ s,
        (∏ j ∈ s.erase i, cauchySchurKernel (u i) (u j))⁻¹)
        = ∑ i ∈ s,
            -((∏ j ∈ s.erase i, (u i + u j)) /
              ∏ j ∈ s.erase i, (u i - u j)) := by
            refine Finset.sum_congr rfl ?_
            intro i hi
            rw [cauchyKernelProduct_erase_inv_eq_neg_rawWeight_of_even s u heven hi]
    _ = -∑ i ∈ s,
            (∏ j ∈ s.erase i, (u i + u j)) /
              ∏ j ∈ s.erase i, (u i - u j) := by
            rw [Finset.sum_neg_distrib]
    _ = 0 := by
            rw [cauchyBarycentricRawWeightSum_eq_zero_of_even s u heven hinj hnonzero]
            simp

lemma cauchyBarycentricKernelWeightSum_eq_one_of_single_zero
    {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (u : ι → Complex)
    (hodd : Odd s.card) (hinj : Set.InjOn u s)
    {z : ι} (hz : z ∈ s) (hz0 : u z = 0)
    (hnonzero : ∀ i ∈ s.erase z, u i ≠ 0) :
    (∑ i ∈ s,
        (∏ j ∈ s.erase i, cauchySchurKernel (u i) (u j))⁻¹) = 1 := by
  let F : ι → Complex := fun i =>
    (∏ j ∈ s.erase i, cauchySchurKernel (u i) (u j))⁻¹
  have hzero_term : F z = 1 := by
    have hprod :
        (∏ j ∈ s.erase z, cauchySchurKernel (u z) (u j)) = 1 := by
      apply Finset.prod_eq_one
      intro j hj
      have hjnz : u j ≠ 0 := hnonzero j hj
      unfold cauchySchurKernel
      rw [hz0]
      field_simp [hjnz]
      ring
    dsimp [F]
    rw [hprod]
    simp
  have ht_even : Even (s.erase z).card := by
    rw [Finset.card_erase_of_mem hz]
    exact Nat.Odd.sub_odd hodd odd_one
  have hinj_t : Set.InjOn u (s.erase z) := by
    intro i hi j hj hij
    exact hinj (Finset.erase_subset z s hi) (Finset.erase_subset z s hj) hij
  have hsum_t :
      (∑ i ∈ s.erase z,
        (∏ j ∈ (s.erase z).erase i, cauchySchurKernel (u i) (u j))⁻¹) = 0 :=
    cauchyBarycentricKernelWeightSum_eq_zero_of_even
      (s.erase z) u ht_even hinj_t hnonzero
  have hterm :
      ∀ i ∈ s.erase z,
        F i =
          -(∏ j ∈ (s.erase z).erase i,
            cauchySchurKernel (u i) (u j))⁻¹ := by
    intro i hi
    have hui : u i ≠ 0 := hnonzero i hi
    have hset : s.erase i = insert z ((s.erase z).erase i) := by
      ext j
      by_cases hji : j = i
      · subst j
        have hiz : i ≠ z := (Finset.mem_erase.mp hi).1
        simp [hiz, hi]
      · by_cases hjz : j = z
        · subst j
          simp [hz, hji]
        · simp [hji, hjz]
    have hprod :
        (∏ j ∈ s.erase i, cauchySchurKernel (u i) (u j)) =
          cauchySchurKernel (u i) (u z) *
            ∏ j ∈ (s.erase z).erase i, cauchySchurKernel (u i) (u j) := by
      rw [hset]
      rw [Finset.prod_insert]
      simp
    have hk : cauchySchurKernel (u i) (u z) = -1 := by
      unfold cauchySchurKernel
      rw [hz0]
      field_simp [hui]
      ring
    dsimp [F]
    rw [hprod, hk]
    ring
  calc
    (∑ i ∈ s,
        (∏ j ∈ s.erase i, cauchySchurKernel (u i) (u j))⁻¹) =
        F z + ∑ i ∈ s.erase z, F i := by
          simpa [F] using (Finset.add_sum_erase s F hz).symm
    _ = 1 + ∑ i ∈ s.erase z,
          -(∏ j ∈ (s.erase z).erase i,
            cauchySchurKernel (u i) (u j))⁻¹ := by
          rw [hzero_term]
          congr 1
          refine Finset.sum_congr rfl ?_
          intro i hi
          exact hterm i hi
    _ = 1 - ∑ i ∈ s.erase z,
          (∏ j ∈ (s.erase z).erase i,
            cauchySchurKernel (u i) (u j))⁻¹ := by
          rw [Finset.sum_neg_distrib]
          ring
    _ = 1 := by
          rw [hsum_t]
          ring

lemma schurBarycentricKernelWeightSum_eq_one_of_single_neg_one
    {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (a : ι → Complex)
    (hodd : Odd s.card) (hinj : Set.InjOn a s)
    (hunit : ∀ i ∈ s, 1 - a i ≠ 0)
    (hden :
      ∀ i ∈ s, ∀ j ∈ s, i ≠ j → 1 - a i * a j ≠ 0)
    {z : ι} (hz : z ∈ s) (hzneg : a z = -1) :
    (∑ i ∈ s,
        (∏ j ∈ s.erase i, schurScalarKernel (a i) (a j))⁻¹) = 1 := by
  let u : ι → Complex := fun i => schurCayley (a i)
  have hu_inj : Set.InjOn u s :=
    schurCayley_comp_injOn_of_injOn a hunit hinj
  have huz0 : u z = 0 := by
    dsimp [u]
    rw [hzneg]
    exact schurCayley_neg_one
  have hunonzero : ∀ i ∈ s.erase z, u i ≠ 0 := by
    intro i hi
    dsimp [u]
    apply schurCayley_ne_zero
    · exact hunit i (Finset.erase_subset z s hi)
    · intro hineg
      have hiz : i ≠ z := (Finset.mem_erase.mp hi).1
      have his : i ∈ s := (Finset.mem_erase.mp hi).2
      have haeq : a i = a z := by
        calc
          a i = -1 := hineg
          _ = a z := hzneg.symm
      exact hiz (hinj his hz haeq)
  have hcauchy :=
    cauchyBarycentricKernelWeightSum_eq_one_of_single_zero
      s u hodd hu_inj hz huz0 hunonzero
  calc
    (∑ i ∈ s,
        (∏ j ∈ s.erase i, schurScalarKernel (a i) (a j))⁻¹)
        = ∑ i ∈ s,
            (∏ j ∈ s.erase i,
              cauchySchurKernel (schurCayley (a i)) (schurCayley (a j)))⁻¹ := by
            refine Finset.sum_congr rfl ?_
            intro i hi
            congr 1
            refine Finset.prod_congr rfl ?_
            intro j hj
            have hjs : j ∈ s := (Finset.mem_erase.mp hj).2
            have hij : i ≠ j := by
              intro h
              exact (Finset.mem_erase.mp hj).1 h.symm
            exact schurScalarKernel_eq_cauchySchurKernel_cayley
              (a i) (a j) (hunit i hi) (hunit j hjs)
              (hden i hi j hjs hij)
    _ = 1 := by
            simpa [u] using hcauchy

lemma schurPfaffianNormalizedRecurrence_one_of_single_neg_one
    (xs : List Complex)
    (hodd : Odd xs.length)
    (hinj : Set.InjOn xs.get (Finset.univ : Finset (Fin xs.length)))
    (hnotone : ∀ i : Fin xs.length, xs.get i ≠ 1)
    (hden :
      ∀ i j : Fin xs.length, i ≠ j →
        1 - xs.get i * xs.get j ≠ 0)
    {z : Fin xs.length} (hzneg : xs.get z = -1)
    (hprod : schurPairProductList xs ≠ 0) :
    schurPfaffianNormalizedRecurrence 1 xs := by
  apply schurPfaffianNormalizedRecurrence_one_of_weight_sum xs
    hodd hnotone
  · have hweight :=
      schurBarycentricKernelWeightSum_eq_one_of_single_neg_one
        (s := (Finset.univ : Finset (Fin xs.length))) (a := xs.get)
        (by simpa using hodd) hinj
        (by
          intro i hi
          exact sub_ne_zero.mpr (Ne.symm (hnotone i)))
        (by
          intro i hi j hj hij
          exact hden i j hij)
        (z := z) (by simp) hzneg
    simpa using hweight
  · exact hprod

lemma cauchyOddAuxPolynomial_eval_neg_eq_barycentric_sum
    {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (u : ι → Complex) (x : Complex)
    (hodd : Odd s.card) (hinj : Set.InjOn u s)
    (hnonzero : ∀ i ∈ s, u i ≠ 0) :
    Polynomial.eval (-x) (cauchyOddAuxPolynomial s u) =
      ∑ i ∈ s,
        ((∏ j ∈ s.erase i, (u i + u j)) /
          ∏ j ∈ s.erase i, (u i - u j)) *
          ∏ j ∈ s.erase i, (x + u j) := by
  have hs : 0 < s.card := hodd.pos
  have heq := Lagrange.eq_interpolate (s := s) (v := u)
    (f := cauchyOddAuxPolynomial s u) hinj
    (cauchyOddAuxPolynomial_degree_lt_card s u hs)
  have hEval0 :=
    congrArg (fun P : Polynomial Complex => Polynomial.eval (-x) P) heq
  rw [Lagrange.interpolate_eq_sum] at hEval0
  have hEval : Polynomial.eval (-x) (cauchyOddAuxPolynomial s u) =
      Polynomial.eval (-x)
        (∑ i ∈ s,
          Polynomial.C (Polynomial.eval (u i) (cauchyOddAuxPolynomial s u) /
            ∏ j ∈ s.erase i, (u i - u j)) *
            ∏ j ∈ s.erase i, (Polynomial.X - Polynomial.C (u j))) := by
    simpa using hEval0
  rw [hEval]
  simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X]
  refine Finset.sum_congr rfl ?_
  intro i hi
  rw [cauchyOddAuxPolynomial_eval s u hodd hi (hnonzero i hi)]
  congr 1
  have herase_even : Even (s.erase i).card := by
    rw [Finset.card_erase_of_mem hi]
    exact Nat.Odd.sub_odd hodd odd_one
  calc
    (∏ j ∈ s.erase i, (-x - u j)) =
        ∏ j ∈ s.erase i, -(x + u j) := by
          refine Finset.prod_congr rfl ?_
          intro j hj
          ring
    _ = (-1 : Complex) ^ (s.erase i).card * ∏ j ∈ s.erase i, (x + u j) := by
          rw [Finset.prod_neg]
    _ = ∏ j ∈ s.erase i, (x + u j) := by
          rw [herase_even.neg_one_pow]
          simp

lemma cauchyOddAuxPolynomial_eval_neg_closed
    {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (u : ι → Complex) (x : Complex)
    (hodd : Odd s.card) (hx : x ≠ 0) :
    Polynomial.eval (-x) (cauchyOddAuxPolynomial s u) =
      ((∏ i ∈ s, (u i + x)) - (∏ i ∈ s, (u i - x))) / (2 * x) := by
  let R : Polynomial Complex :=
    (∏ i ∈ s, (Polynomial.X + Polynomial.C (u i))) +
      (∏ i ∈ s, (Polynomial.X - Polynomial.C (u i)))
  have hcoeff0 : R.coeff 0 = 0 := by
    simp [R, Polynomial.coeff_zero_prod, Finset.prod_neg, hodd.neg_one_pow]
  have hplus :
      Polynomial.eval (-x) (∏ i ∈ s, (Polynomial.X + Polynomial.C (u i))) =
        ∏ i ∈ s, (u i - x) := by
    rw [Polynomial.eval_prod]
    refine Finset.prod_congr rfl ?_
    intro i hi
    simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
    ring
  have hminus :
      Polynomial.eval (-x) (∏ i ∈ s, (Polynomial.X - Polynomial.C (u i))) =
        -∏ i ∈ s, (u i + x) := by
    rw [Polynomial.eval_prod]
    calc
      (∏ i ∈ s, Polynomial.eval (-x) (Polynomial.X - Polynomial.C (u i))) =
          ∏ i ∈ s, -(u i + x) := by
            refine Finset.prod_congr rfl ?_
            intro i hi
            simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
            ring
      _ = (-1 : Complex) ^ s.card * ∏ i ∈ s, (u i + x) := by
            rw [Finset.prod_neg]
      _ = -∏ i ∈ s, (u i + x) := by
            rw [hodd.neg_one_pow]
            ring
  have hReval : Polynomial.eval (-x) R =
      (∏ i ∈ s, (u i - x)) - (∏ i ∈ s, (u i + x)) := by
    simpa [R, hplus, hminus, sub_eq_add_neg]
  have hmul := congrArg (fun P : Polynomial Complex => Polynomial.eval (-x) P)
    (Polynomial.divX_mul_X_add R)
  have hmul' : Polynomial.eval (-x) (Polynomial.divX R) * (-x) =
      (∏ i ∈ s, (u i - x)) - (∏ i ∈ s, (u i + x)) := by
    simpa [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X,
      Polynomial.eval_C, hcoeff0, hReval] using hmul
  have hxneg : -x ≠ 0 := neg_ne_zero.mpr hx
  have hdiv : Polynomial.eval (-x) (Polynomial.divX R) =
      ((∏ i ∈ s, (u i + x)) - (∏ i ∈ s, (u i - x))) / x := by
    apply mul_right_cancel₀ hxneg
    field_simp [hx]
    linear_combination hmul'
  change Polynomial.eval (-x) (Polynomial.C ((2 : Complex)⁻¹) * Polynomial.divX R) =
      ((∏ i ∈ s, (u i + x)) - (∏ i ∈ s, (u i - x))) / (2 * x)
  simp only [Polynomial.eval_mul, Polynomial.eval_C, hdiv]
  field_simp [hx]

lemma cauchyEvenAuxPolynomial_eval_neg_eq_neg_barycentric_sum
    {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (u : ι → Complex) (x : Complex)
    (heven : Even s.card) (hinj : Set.InjOn u s)
    (hnonzero : ∀ i ∈ s, u i ≠ 0) :
    Polynomial.eval (-x) (cauchyEvenAuxPolynomial s u) =
      -∑ i ∈ s,
        ((∏ j ∈ s.erase i, (u i + u j)) /
          ∏ j ∈ s.erase i, (u i - u j)) *
          ∏ j ∈ s.erase i, (x + u j) := by
  by_cases hs0 : s.card = 0
  · have hs_empty : s = ∅ := Finset.card_eq_zero.mp hs0
    simp [hs_empty, cauchyEvenAuxPolynomial]
  · have hs : 0 < s.card := Nat.pos_of_ne_zero hs0
    have heq := Lagrange.eq_interpolate (s := s) (v := u)
      (f := cauchyEvenAuxPolynomial s u) hinj
      (cauchyEvenAuxPolynomial_degree_lt_card s u hs)
    have hEval0 :=
      congrArg (fun P : Polynomial Complex => Polynomial.eval (-x) P) heq
    rw [Lagrange.interpolate_eq_sum] at hEval0
    have hEval : Polynomial.eval (-x) (cauchyEvenAuxPolynomial s u) =
        Polynomial.eval (-x)
          (∑ i ∈ s,
            Polynomial.C (Polynomial.eval (u i) (cauchyEvenAuxPolynomial s u) /
              ∏ j ∈ s.erase i, (u i - u j)) *
              ∏ j ∈ s.erase i, (Polynomial.X - Polynomial.C (u j))) := by
      simpa using hEval0
    rw [hEval]
    simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X]
    calc
      (∑ i ∈ s,
          (Polynomial.eval (u i) (cauchyEvenAuxPolynomial s u) /
              ∏ j ∈ s.erase i, (u i - u j)) *
            ∏ x_1 ∈ s.erase i, (-x - u x_1)) =
          ∑ i ∈ s,
            ((∏ j ∈ s.erase i, (u i + u j)) /
              ∏ j ∈ s.erase i, (u i - u j)) *
              (-(∏ j ∈ s.erase i, (x + u j))) := by
            refine Finset.sum_congr rfl ?_
            intro i hi
            rw [cauchyEvenAuxPolynomial_eval s u heven hi (hnonzero i hi)]
            have herase_odd : Odd (s.erase i).card := by
              rw [Finset.card_erase_of_mem hi]
              rcases heven with ⟨k, hk⟩
              rw [hk]
              use k - 1
              omega
            have hprod :
                (∏ j ∈ s.erase i, (-x - u j)) =
                  -(∏ j ∈ s.erase i, (x + u j)) := by
              calc
                (∏ j ∈ s.erase i, (-x - u j)) =
                    ∏ j ∈ s.erase i, -(x + u j) := by
                      refine Finset.prod_congr rfl ?_
                      intro j hj
                      ring
                _ = (-1 : Complex) ^ (s.erase i).card *
                    ∏ j ∈ s.erase i, (x + u j) := by
                      rw [Finset.prod_neg]
                _ = -(∏ j ∈ s.erase i, (x + u j)) := by
                      rw [herase_odd.neg_one_pow]
                      ring
            rw [hprod]
      _ = -∑ i ∈ s,
            ((∏ j ∈ s.erase i, (u i + u j)) /
              ∏ j ∈ s.erase i, (u i - u j)) *
              ∏ j ∈ s.erase i, (x + u j) := by
            rw [← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl ?_
            intro i hi
            ring

lemma cauchyEvenAuxPolynomial_eval_neg_closed
    {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (u : ι → Complex) (x : Complex)
    (heven : Even s.card) (hx : x ≠ 0) :
    Polynomial.eval (-x) (cauchyEvenAuxPolynomial s u) =
      ((∏ i ∈ s, (u i + x)) - (∏ i ∈ s, (u i - x))) / (2 * x) := by
  let R : Polynomial Complex :=
    (∏ i ∈ s, (Polynomial.X + Polynomial.C (u i))) -
      (∏ i ∈ s, (Polynomial.X - Polynomial.C (u i)))
  have hcoeff0 : R.coeff 0 = 0 := by
    simp [R, Polynomial.coeff_zero_prod, Finset.prod_neg, heven.neg_one_pow]
  have hplus :
      Polynomial.eval (-x) (∏ i ∈ s, (Polynomial.X + Polynomial.C (u i))) =
        ∏ i ∈ s, (u i - x) := by
    rw [Polynomial.eval_prod]
    refine Finset.prod_congr rfl ?_
    intro i hi
    simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
    ring
  have hminus :
      Polynomial.eval (-x) (∏ i ∈ s, (Polynomial.X - Polynomial.C (u i))) =
        ∏ i ∈ s, (u i + x) := by
    rw [Polynomial.eval_prod]
    calc
      (∏ i ∈ s, Polynomial.eval (-x) (Polynomial.X - Polynomial.C (u i))) =
          ∏ i ∈ s, -(u i + x) := by
            refine Finset.prod_congr rfl ?_
            intro i hi
            simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
            ring
      _ = (-1 : Complex) ^ s.card * ∏ i ∈ s, (u i + x) := by
            rw [Finset.prod_neg]
      _ = ∏ i ∈ s, (u i + x) := by
            rw [heven.neg_one_pow]
            simp
  have hReval : Polynomial.eval (-x) R =
      (∏ i ∈ s, (u i - x)) - (∏ i ∈ s, (u i + x)) := by
    simpa [R, hplus, hminus]
  have hmul := congrArg (fun P : Polynomial Complex => Polynomial.eval (-x) P)
    (Polynomial.divX_mul_X_add R)
  have hmul' : Polynomial.eval (-x) (Polynomial.divX R) * (-x) =
      (∏ i ∈ s, (u i - x)) - (∏ i ∈ s, (u i + x)) := by
    simpa [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X,
      Polynomial.eval_C, hcoeff0, hReval] using hmul
  have hxneg : -x ≠ 0 := neg_ne_zero.mpr hx
  have hdiv : Polynomial.eval (-x) (Polynomial.divX R) =
      ((∏ i ∈ s, (u i + x)) - (∏ i ∈ s, (u i - x))) / x := by
    apply mul_right_cancel₀ hxneg
    field_simp [hx]
    linear_combination hmul'
  change Polynomial.eval (-x) (Polynomial.C ((2 : Complex)⁻¹) * Polynomial.divX R) =
      ((∏ i ∈ s, (u i + x)) - (∏ i ∈ s, (u i - x))) / (2 * x)
  simp only [Polynomial.eval_mul, Polynomial.eval_C, hdiv]
  field_simp [hx]

lemma cauchyBarycentricRawRecurrence
    {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (u : ι → Complex) (x : Complex)
    (hodd : Odd s.card) (hinj : Set.InjOn u s)
    (hnonzero : ∀ i ∈ s, u i ≠ 0)
    (hx : x ≠ 0) (hxden : ∀ i ∈ s, x + u i ≠ 0) :
    (∑ i ∈ s,
        ((u i - x) / (x + u i)) *
          ((∏ j ∈ s.erase i, (u i + u j)) /
            ∏ j ∈ s.erase i, (u i - u j))) =
      (∏ i ∈ s, (u i - x)) / ∏ i ∈ s, (x + u i) := by
  let W : ι → Complex := fun i =>
    (∏ j ∈ s.erase i, (u i + u j)) /
      ∏ j ∈ s.erase i, (u i - u j)
  let E : ι → Complex := fun i => ∏ j ∈ s.erase i, (x + u j)
  let D : Complex := ∏ i ∈ s, (x + u i)
  let N : Complex := ∏ i ∈ s, (u i - x)
  have hDne : D ≠ 0 := by
    dsimp [D]
    exact Finset.prod_ne_zero_iff.mpr hxden
  have hWsum : ∑ i ∈ s, W i = 1 := by
    simpa [W] using cauchyBarycentricRawWeightSum_eq_one s u hodd hinj hnonzero
  have hH0 :=
    cauchyOddAuxPolynomial_eval_neg_eq_barycentric_sum s u x hodd hinj hnonzero
  have hH1 := cauchyOddAuxPolynomial_eval_neg_closed s u x hodd hx
  have hH : ∑ i ∈ s, W i * E i = (D - N) / (2 * x) := by
    dsimp [W, E, D, N]
    rw [← hH0, hH1]
    congr 2
    refine Finset.prod_congr rfl ?_
    intro i hi
    ring
  have hfactor (i : ι) (hi : i ∈ s) : D = (x + u i) * E i := by
    dsimp [D, E]
    rw [← Finset.mul_prod_erase s (fun j => x + u j) hi]
  have hmul_left :
      ((∑ i ∈ s, ((u i - x) / (x + u i)) * W i) * D) =
        D * (∑ i ∈ s, W i) - 2 * x * (∑ i ∈ s, W i * E i) := by
    rw [Finset.sum_mul]
    calc
      (∑ i ∈ s, ((u i - x) / (x + u i) * W i) * D) =
          ∑ i ∈ s, W i * (u i - x) * E i := by
            refine Finset.sum_congr rfl ?_
            intro i hi
            rw [hfactor i hi]
            field_simp [hxden i hi]
      _ = ∑ i ∈ s, (W i * (x + u i) * E i - 2 * x * (W i * E i)) := by
            refine Finset.sum_congr rfl ?_
            intro i hi
            ring
      _ = ∑ i ∈ s, (W i * D - 2 * x * (W i * E i)) := by
            refine Finset.sum_congr rfl ?_
            intro i hi
            rw [hfactor i hi]
            ring
      _ = D * (∑ i ∈ s, W i) - 2 * x * (∑ i ∈ s, W i * E i) := by
            rw [Finset.sum_sub_distrib]
            rw [← Finset.sum_mul]
            rw [← Finset.mul_sum]
            ring
  apply mul_right_cancel₀ hDne
  rw [div_mul_cancel₀ _ hDne]
  rw [hmul_left, hWsum, hH]
  field_simp [hx]
  ring

lemma cauchyBarycentricRawRecurrence_of_even
    {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (u : ι → Complex) (x : Complex)
    (heven : Even s.card) (hinj : Set.InjOn u s)
    (hnonzero : ∀ i ∈ s, u i ≠ 0)
    (hx : x ≠ 0) (hxden : ∀ i ∈ s, x + u i ≠ 0) :
    (∑ i ∈ s,
        ((u i - x) / (x + u i)) *
          ((∏ j ∈ s.erase i, (u i + u j)) /
            ∏ j ∈ s.erase i, (u i - u j))) =
      1 - (∏ i ∈ s, (u i - x)) / ∏ i ∈ s, (x + u i) := by
  let W : ι → Complex := fun i =>
    (∏ j ∈ s.erase i, (u i + u j)) /
      ∏ j ∈ s.erase i, (u i - u j)
  let E : ι → Complex := fun i => ∏ j ∈ s.erase i, (x + u j)
  let D : Complex := ∏ i ∈ s, (x + u i)
  let N : Complex := ∏ i ∈ s, (u i - x)
  have hDne : D ≠ 0 := by
    dsimp [D]
    exact Finset.prod_ne_zero_iff.mpr hxden
  have hWsum : ∑ i ∈ s, W i = 0 := by
    simpa [W] using
      cauchyBarycentricRawWeightSum_eq_zero_of_even s u heven hinj hnonzero
  have hH0 :=
    cauchyEvenAuxPolynomial_eval_neg_eq_neg_barycentric_sum
      s u x heven hinj hnonzero
  have hH1 := cauchyEvenAuxPolynomial_eval_neg_closed s u x heven hx
  have hHneg : -(∑ i ∈ s, W i * E i) = (D - N) / (2 * x) := by
    dsimp [W, E, D, N]
    rw [← hH0, hH1]
    congr 2
    refine Finset.prod_congr rfl ?_
    intro i hi
    ring
  have hH : ∑ i ∈ s, W i * E i = (N - D) / (2 * x) := by
    calc
      (∑ i ∈ s, W i * E i) = -(-(∑ i ∈ s, W i * E i)) := by ring
      _ = -((D - N) / (2 * x)) := by rw [hHneg]
      _ = (N - D) / (2 * x) := by ring
  have hfactor (i : ι) (hi : i ∈ s) : D = (x + u i) * E i := by
    dsimp [D, E]
    rw [← Finset.mul_prod_erase s (fun j => x + u j) hi]
  have hmul_left :
      ((∑ i ∈ s, ((u i - x) / (x + u i)) * W i) * D) =
        D * (∑ i ∈ s, W i) - 2 * x * (∑ i ∈ s, W i * E i) := by
    rw [Finset.sum_mul]
    calc
      (∑ i ∈ s, ((u i - x) / (x + u i) * W i) * D) =
          ∑ i ∈ s, W i * (u i - x) * E i := by
            refine Finset.sum_congr rfl ?_
            intro i hi
            rw [hfactor i hi]
            field_simp [hxden i hi]
      _ = ∑ i ∈ s, (W i * (x + u i) * E i - 2 * x * (W i * E i)) := by
            refine Finset.sum_congr rfl ?_
            intro i hi
            ring
      _ = ∑ i ∈ s, (W i * D - 2 * x * (W i * E i)) := by
            refine Finset.sum_congr rfl ?_
            intro i hi
            rw [hfactor i hi]
            ring
      _ = D * (∑ i ∈ s, W i) - 2 * x * (∑ i ∈ s, W i * E i) := by
            rw [Finset.sum_sub_distrib]
            rw [← Finset.sum_mul]
            rw [← Finset.mul_sum]
            ring
  apply mul_right_cancel₀ hDne
  rw [sub_mul]
  rw [div_mul_cancel₀ _ hDne]
  rw [hmul_left, hWsum, hH]
  field_simp [hx]
  ring

lemma cauchyBarycentricKernelRecurrence
    {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (u : ι → Complex) (x : Complex)
    (hodd : Odd s.card) (hinj : Set.InjOn u s)
    (hnonzero : ∀ i ∈ s, u i ≠ 0)
    (hx : x ≠ 0) (hxden : ∀ i ∈ s, x + u i ≠ 0) :
    (∑ i ∈ s,
        cauchySchurKernel x (u i) *
          (∏ j ∈ s.erase i, cauchySchurKernel (u i) (u j))⁻¹) =
      ∏ i ∈ s, cauchySchurKernel x (u i) := by
  calc
    (∑ i ∈ s,
        cauchySchurKernel x (u i) *
          (∏ j ∈ s.erase i, cauchySchurKernel (u i) (u j))⁻¹)
        = ∑ i ∈ s,
            ((u i - x) / (x + u i)) *
              ((∏ j ∈ s.erase i, (u i + u j)) /
                ∏ j ∈ s.erase i, (u i - u j)) := by
            refine Finset.sum_congr rfl ?_
            intro i hi
            rw [cauchyKernelProduct_erase_inv_eq_rawWeight s u hodd hi]
            unfold cauchySchurKernel
            ring_nf
    _ = (∏ i ∈ s, (u i - x)) / ∏ i ∈ s, (x + u i) :=
          cauchyBarycentricRawRecurrence s u x hodd hinj hnonzero hx hxden
    _ = ∏ i ∈ s, cauchySchurKernel x (u i) := by
          unfold cauchySchurKernel
          rw [Finset.prod_div_distrib]
          congr 1
          refine Finset.prod_congr rfl ?_
          intro i hi
          ring

lemma cauchyBarycentricKernelRecurrence_of_even
    {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (u : ι → Complex) (x : Complex)
    (heven : Even s.card) (hinj : Set.InjOn u s)
    (hnonzero : ∀ i ∈ s, u i ≠ 0)
    (hx : x ≠ 0) (hxden : ∀ i ∈ s, x + u i ≠ 0) :
    (∑ i ∈ s,
        cauchySchurKernel x (u i) *
          (∏ j ∈ s.erase i, cauchySchurKernel (u i) (u j))⁻¹) =
      (∏ i ∈ s, cauchySchurKernel x (u i)) - 1 := by
  calc
    (∑ i ∈ s,
        cauchySchurKernel x (u i) *
          (∏ j ∈ s.erase i, cauchySchurKernel (u i) (u j))⁻¹)
        = -∑ i ∈ s,
            ((u i - x) / (x + u i)) *
              ((∏ j ∈ s.erase i, (u i + u j)) /
                ∏ j ∈ s.erase i, (u i - u j)) := by
            rw [← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl ?_
            intro i hi
            rw [cauchyKernelProduct_erase_inv_eq_neg_rawWeight_of_even s u heven hi]
            unfold cauchySchurKernel
            ring_nf
    _ = -(1 - (∏ i ∈ s, (u i - x)) / ∏ i ∈ s, (x + u i)) := by
          rw [cauchyBarycentricRawRecurrence_of_even
            s u x heven hinj hnonzero hx hxden]
    _ = (∏ i ∈ s, cauchySchurKernel x (u i)) - 1 := by
          unfold cauchySchurKernel
          rw [Finset.prod_div_distrib]
          have hdenprod :
              (∏ i ∈ s, (u i + x)) = ∏ i ∈ s, (x + u i) := by
            refine Finset.prod_congr rfl ?_
            intro i hi
            ring
          rw [hdenprod]
          ring

lemma cauchyBarycentricKernelRecurrence_of_single_zero
    {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (u : ι → Complex) (x : Complex)
    (hodd : Odd s.card) (hinj : Set.InjOn u s)
    {z : ι} (hz : z ∈ s) (hz0 : u z = 0)
    (hnonzero : ∀ i ∈ s.erase z, u i ≠ 0)
    (hx : x ≠ 0) (hxden : ∀ i ∈ s, x + u i ≠ 0) :
    (∑ i ∈ s,
        cauchySchurKernel x (u i) *
          (∏ j ∈ s.erase i, cauchySchurKernel (u i) (u j))⁻¹) =
      ∏ i ∈ s, cauchySchurKernel x (u i) := by
  let F : ι → Complex := fun i =>
    cauchySchurKernel x (u i) *
      (∏ j ∈ s.erase i, cauchySchurKernel (u i) (u j))⁻¹
  let G : ι → Complex := fun i =>
    cauchySchurKernel x (u i) *
      (∏ j ∈ (s.erase z).erase i, cauchySchurKernel (u i) (u j))⁻¹
  have hKz : cauchySchurKernel x (u z) = -1 := by
    unfold cauchySchurKernel
    rw [hz0]
    field_simp [hx]
    ring
  have hWz :
      (∏ j ∈ s.erase z, cauchySchurKernel (u z) (u j))⁻¹ = 1 := by
    have hprod :
        (∏ j ∈ s.erase z, cauchySchurKernel (u z) (u j)) = 1 := by
      apply Finset.prod_eq_one
      intro j hj
      have hjnz : u j ≠ 0 := hnonzero j hj
      unfold cauchySchurKernel
      rw [hz0]
      field_simp [hjnz]
      ring
    rw [hprod]
    simp
  have hFz : F z = -1 := by
    dsimp [F]
    rw [hKz, hWz]
    ring
  have ht_even : Even (s.erase z).card := by
    rw [Finset.card_erase_of_mem hz]
    exact Nat.Odd.sub_odd hodd odd_one
  have hinj_t : Set.InjOn u (s.erase z) := by
    intro i hi j hj hij
    exact hinj (Finset.erase_subset z s hi) (Finset.erase_subset z s hj) hij
  have hxden_t : ∀ i ∈ s.erase z, x + u i ≠ 0 := by
    intro i hi
    exact hxden i (Finset.erase_subset z s hi)
  have hT :=
    cauchyBarycentricKernelRecurrence_of_even
      (s.erase z) u x ht_even hinj_t hnonzero hx hxden_t
  have hterm : ∀ i ∈ s.erase z, F i = -G i := by
    intro i hi
    have hui : u i ≠ 0 := hnonzero i hi
    have hset : s.erase i = insert z ((s.erase z).erase i) := by
      ext j
      by_cases hji : j = i
      · subst j
        have hiz : i ≠ z := (Finset.mem_erase.mp hi).1
        simp [hiz, hi]
      · by_cases hjz : j = z
        · subst j
          simp [hz, hji]
        · simp [hji, hjz]
    have hprod :
        (∏ j ∈ s.erase i, cauchySchurKernel (u i) (u j)) =
          cauchySchurKernel (u i) (u z) *
            ∏ j ∈ (s.erase z).erase i, cauchySchurKernel (u i) (u j) := by
      rw [hset]
      rw [Finset.prod_insert]
      simp
    have hk : cauchySchurKernel (u i) (u z) = -1 := by
      unfold cauchySchurKernel
      rw [hz0]
      field_simp [hui]
      ring
    dsimp [F, G]
    rw [hprod, hk]
    ring
  calc
    (∑ i ∈ s,
        cauchySchurKernel x (u i) *
          (∏ j ∈ s.erase i, cauchySchurKernel (u i) (u j))⁻¹) =
        F z + ∑ i ∈ s.erase z, F i := by
          simpa [F] using (Finset.add_sum_erase s F hz).symm
    _ = -1 + ∑ i ∈ s.erase z, -G i := by
          rw [hFz]
          congr 1
          refine Finset.sum_congr rfl ?_
          intro i hi
          exact hterm i hi
    _ = -1 - ∑ i ∈ s.erase z, G i := by
          rw [Finset.sum_neg_distrib]
          ring
    _ = -1 -
          ((∏ i ∈ s.erase z, cauchySchurKernel x (u i)) - 1) := by
          rw [hT]
    _ = -(∏ i ∈ s.erase z, cauchySchurKernel x (u i)) := by
          ring
    _ = ∏ i ∈ s, cauchySchurKernel x (u i) := by
          calc
            -(∏ i ∈ s.erase z, cauchySchurKernel x (u i)) =
                cauchySchurKernel x (u z) *
                  ∏ i ∈ s.erase z, cauchySchurKernel x (u i) := by
                  rw [hKz]
                  ring
            _ = ∏ i ∈ s, cauchySchurKernel x (u i) := by
                  rw [Finset.mul_prod_erase s (fun i => cauchySchurKernel x (u i)) hz]

lemma cauchyPfaffianNormalizedRecurrence_of_get
    (x : Complex) (xs : List Complex)
    (hodd : Odd xs.length)
    (hinj : Set.InjOn xs.get (Finset.univ : Finset (Fin xs.length)))
    (hnonzero : ∀ i : Fin xs.length, xs.get i ≠ 0)
    (hx : x ≠ 0) (hxden : ∀ i : Fin xs.length, x + xs.get i ≠ 0)
    (hprod : cauchyPairProductList xs ≠ 0) :
    cauchyPfaffianNormalizedRecurrence x xs := by
  refine cauchyPfaffianNormalizedRecurrence_of_get_barycentric x xs ?_ ?_
  · have hbar := cauchyBarycentricKernelRecurrence
      (s := (Finset.univ : Finset (Fin xs.length))) (u := xs.get) (x := x)
      (by simpa using hodd) hinj
      (by
        intro i hi
        exact hnonzero i)
      hx
      (by
        intro i hi
        exact hxden i)
    simpa using hbar
  · intro i
    exact cauchyPairProductList_ratio xs i hprod

lemma cauchyPfaffianNormalizedRecurrence_of_get_single_zero
    (x : Complex) (xs : List Complex)
    (hodd : Odd xs.length)
    (hinj : Set.InjOn xs.get (Finset.univ : Finset (Fin xs.length)))
    {z : Fin xs.length} (hz0 : xs.get z = 0)
    (hnonzero : ∀ i ∈ (Finset.univ.erase z), xs.get i ≠ 0)
    (hx : x ≠ 0) (hxden : ∀ i : Fin xs.length, x + xs.get i ≠ 0)
    (hprod : cauchyPairProductList xs ≠ 0) :
    cauchyPfaffianNormalizedRecurrence x xs := by
  refine cauchyPfaffianNormalizedRecurrence_of_get_barycentric x xs ?_ ?_
  · have hbar :=
      cauchyBarycentricKernelRecurrence_of_single_zero
        (s := (Finset.univ : Finset (Fin xs.length))) (u := xs.get) (x := x)
        (by simpa using hodd) hinj (z := z) (by simp) hz0
        (by
          intro i hi
          exact hnonzero i hi)
        hx
        (by
          intro i hi
          exact hxden i)
    simpa using hbar
  · intro i
    exact cauchyPairProductList_ratio xs i hprod

lemma cauchyPfaffianNormalizedRecurrence_of_mem_zero
    (x : Complex) (xs : List Complex)
    (hodd : Odd xs.length)
    (hnodup : xs.Nodup)
    (hzero : (0 : Complex) ∈ xs)
    (hx : x ≠ 0) (hxden : ∀ i : Fin xs.length, x + xs.get i ≠ 0)
    (hprod : cauchyPairProductList xs ≠ 0) :
    cauchyPfaffianNormalizedRecurrence x xs := by
  rcases List.mem_iff_get.mp hzero with ⟨z, hz0⟩
  have hinj : Set.InjOn xs.get (Finset.univ : Finset (Fin xs.length)) := by
    intro i hi j hj hij
    exact hnodup.injective_get hij
  have hnonzero : ∀ i ∈ (Finset.univ.erase z), xs.get i ≠ 0 := by
    intro i hi hzero_i
    have hiz : i = z := by
      apply hnodup.injective_get
      rw [hzero_i, hz0]
    exact (Finset.mem_erase.mp hi).1 hiz
  exact cauchyPfaffianNormalizedRecurrence_of_get_single_zero
    x xs hodd hinj hz0 hnonzero hx hxden hprod

lemma cauchyPfaffianNormalizedRecurrence_zero_of_get
    (xs : List Complex)
    (hodd : Odd xs.length)
    (hinj : Set.InjOn xs.get (Finset.univ : Finset (Fin xs.length)))
    (hnonzero : ∀ i : Fin xs.length, xs.get i ≠ 0)
    (hprod : cauchyPairProductList xs ≠ 0) :
    cauchyPfaffianNormalizedRecurrence 0 xs := by
  refine cauchyPfaffianNormalizedRecurrence_of_get_barycentric 0 xs ?_ ?_
  · have hsum := cauchyBarycentricKernelWeightSum_eq_one
      (s := (Finset.univ : Finset (Fin xs.length))) (u := xs.get)
      (by simpa using hodd) hinj
      (by
        intro i hi
        exact hnonzero i)
    have hK0 : ∀ i : Fin xs.length, cauchySchurKernel 0 (xs.get i) = 1 := by
      intro i
      unfold cauchySchurKernel
      rw [sub_zero, add_zero, div_self (hnonzero i)]
    have hprod0 :
        (∏ i : Fin xs.length, cauchySchurKernel 0 (xs.get i)) = 1 := by
      apply Finset.prod_eq_one
      intro i hi
      exact hK0 i
    calc
      (∑ i : Fin xs.length,
          cauchySchurKernel 0 (xs.get i) *
            (∏ j ∈ Finset.univ.erase i,
              cauchySchurKernel (xs.get i) (xs.get j))⁻¹) =
          ∑ i : Fin xs.length,
            (∏ j ∈ Finset.univ.erase i,
              cauchySchurKernel (xs.get i) (xs.get j))⁻¹ := by
            refine Finset.sum_congr rfl ?_
            intro i hi
            rw [hK0 i]
            simp
      _ = 1 := by simpa using hsum
      _ = ∏ i : Fin xs.length, cauchySchurKernel 0 (xs.get i) := by
            rw [hprod0]
  · intro i
    exact cauchyPairProductList_ratio xs i hprod

lemma schurPfaffianProductFormula_cons_of_erase_recurrence
    (x : Complex) (xs : List Complex)
    (htails :
      ∀ yi ∈ xs.zipIdx,
        schurPfaffianProductFormula (xs.eraseIdx yi.2))
    (hrec : schurPfaffianProductRecurrence x xs) :
    schurPfaffianProductFormula (x :: xs) := by
  unfold schurPfaffianProductFormula schurPfaffianList
    schurPfaffianProductRecurrence at *
  rw [listPfaffian]
  trans
    (xs.zipIdx.map fun yi =>
      (-1 : Complex) ^ yi.2 * schurScalarKernel x yi.1 *
        schurPairProductList (xs.eraseIdx yi.2)).sum
  · apply congrArg List.sum
    apply List.map_congr_left
    intro yi hyi
    have htail :
        listPfaffian schurScalarKernel (xs.eraseIdx yi.2) =
          schurPairProductList (xs.eraseIdx yi.2) := by
      simpa [schurPfaffianProductFormula, schurPfaffianList] using
        htails yi hyi
    rw [htail]
  · exact hrec

lemma cauchyPfaffianProductFormula_cons_of_erase_recurrence
    (x : Complex) (xs : List Complex)
    (htails :
      ∀ yi ∈ xs.zipIdx,
        cauchyPfaffianProductFormula (xs.eraseIdx yi.2))
    (hrec : cauchyPfaffianProductRecurrence x xs) :
    cauchyPfaffianProductFormula (x :: xs) := by
  unfold cauchyPfaffianProductFormula cauchyPfaffianList
    cauchyPfaffianProductRecurrence at *
  rw [listPfaffian]
  trans
    (xs.zipIdx.map fun yi =>
      (-1 : Complex) ^ yi.2 * cauchySchurKernel x yi.1 *
        cauchyPairProductList (xs.eraseIdx yi.2)).sum
  · apply congrArg List.sum
    apply List.map_congr_left
    intro yi hyi
    have htail :
        listPfaffian cauchySchurKernel (xs.eraseIdx yi.2) =
          cauchyPairProductList (xs.eraseIdx yi.2) := by
      simpa [cauchyPfaffianProductFormula, cauchyPfaffianList] using
        htails yi hyi
    rw [htail]
  · exact hrec

lemma schurPfaffianProductFormula_cons_iff_recurrence_of_erase
    (x : Complex) (xs : List Complex)
    (htails :
      ∀ yi ∈ xs.zipIdx,
        schurPfaffianProductFormula (xs.eraseIdx yi.2)) :
    schurPfaffianProductFormula (x :: xs) ↔
      schurPfaffianProductRecurrence x xs := by
  constructor
  · intro hformula
    unfold schurPfaffianProductFormula schurPfaffianList at hformula
    unfold schurPfaffianProductRecurrence
    rw [listPfaffian] at hformula
    calc
      (xs.zipIdx.map fun yi =>
          (-1 : Complex) ^ yi.2 * schurScalarKernel x yi.1 *
            schurPairProductList (xs.eraseIdx yi.2)).sum =
          (xs.zipIdx.map fun yi =>
            (-1 : Complex) ^ yi.2 * schurScalarKernel x yi.1 *
              listPfaffian schurScalarKernel (xs.eraseIdx yi.2)).sum := by
            apply congrArg List.sum
            apply List.map_congr_left
            intro yi hyi
            have htail :
                listPfaffian schurScalarKernel (xs.eraseIdx yi.2) =
                  schurPairProductList (xs.eraseIdx yi.2) := by
              simpa [schurPfaffianProductFormula, schurPfaffianList] using
                htails yi hyi
            rw [htail]
      _ = schurPairProductList (x :: xs) := hformula
  · intro hrec
    exact schurPfaffianProductFormula_cons_of_erase_recurrence x xs htails hrec

lemma cauchyPfaffianProductFormula_cons_iff_recurrence_of_erase
    (x : Complex) (xs : List Complex)
    (htails :
      ∀ yi ∈ xs.zipIdx,
        cauchyPfaffianProductFormula (xs.eraseIdx yi.2)) :
    cauchyPfaffianProductFormula (x :: xs) ↔
      cauchyPfaffianProductRecurrence x xs := by
  constructor
  · intro hformula
    unfold cauchyPfaffianProductFormula cauchyPfaffianList at hformula
    unfold cauchyPfaffianProductRecurrence
    rw [listPfaffian] at hformula
    calc
      (xs.zipIdx.map fun yi =>
          (-1 : Complex) ^ yi.2 * cauchySchurKernel x yi.1 *
            cauchyPairProductList (xs.eraseIdx yi.2)).sum =
          (xs.zipIdx.map fun yi =>
            (-1 : Complex) ^ yi.2 * cauchySchurKernel x yi.1 *
              listPfaffian cauchySchurKernel (xs.eraseIdx yi.2)).sum := by
            apply congrArg List.sum
            apply List.map_congr_left
            intro yi hyi
            have htail :
                listPfaffian cauchySchurKernel (xs.eraseIdx yi.2) =
                  cauchyPairProductList (xs.eraseIdx yi.2) := by
              simpa [cauchyPfaffianProductFormula, cauchyPfaffianList] using
                htails yi hyi
            rw [htail]
      _ = cauchyPairProductList (x :: xs) := hformula
  · intro hrec
    exact cauchyPfaffianProductFormula_cons_of_erase_recurrence x xs htails hrec

lemma schurPfaffianProductFormula_cons_of_normalized
    (x : Complex) (xs : List Complex)
    (htails :
      ∀ yi ∈ xs.zipIdx,
        schurPfaffianProductFormula (xs.eraseIdx yi.2))
    (hprod : schurPairProductList xs ≠ 0)
    (hnorm : schurPfaffianNormalizedRecurrence x xs) :
    schurPfaffianProductFormula (x :: xs) := by
  exact schurPfaffianProductFormula_cons_of_erase_recurrence x xs htails
    ((schurPfaffianProductRecurrence_iff_normalized x xs hprod).mpr hnorm)

lemma cauchyPfaffianProductFormula_cons_of_normalized
    (x : Complex) (xs : List Complex)
    (htails :
      ∀ yi ∈ xs.zipIdx,
        cauchyPfaffianProductFormula (xs.eraseIdx yi.2))
    (hprod : cauchyPairProductList xs ≠ 0)
    (hnorm : cauchyPfaffianNormalizedRecurrence x xs) :
    cauchyPfaffianProductFormula (x :: xs) := by
  exact cauchyPfaffianProductFormula_cons_of_erase_recurrence x xs htails
    ((cauchyPfaffianProductRecurrence_iff_normalized x xs hprod).mpr hnorm)

lemma cauchyPfaffianProductFormula_cons_of_single_zero_tail
    (x : Complex) (xs : List Complex)
    (htails :
      ∀ yi ∈ xs.zipIdx,
        cauchyPfaffianProductFormula (xs.eraseIdx yi.2))
    (hodd : Odd xs.length)
    (hinj : Set.InjOn xs.get (Finset.univ : Finset (Fin xs.length)))
    {z : Fin xs.length} (hz0 : xs.get z = 0)
    (hnonzero : ∀ i ∈ (Finset.univ.erase z), xs.get i ≠ 0)
    (hx : x ≠ 0) (hxden : ∀ i : Fin xs.length, x + xs.get i ≠ 0)
    (hprod : cauchyPairProductList xs ≠ 0) :
    cauchyPfaffianProductFormula (x :: xs) := by
  have hnorm : cauchyPfaffianNormalizedRecurrence x xs :=
    cauchyPfaffianNormalizedRecurrence_of_get_single_zero
      x xs hodd hinj hz0 hnonzero hx hxden hprod
  exact cauchyPfaffianProductFormula_cons_of_normalized x xs htails hprod hnorm

lemma cauchyPfaffianProductFormula_cons_of_mem_zero_tail
    (x : Complex) (xs : List Complex)
    (htails :
      ∀ yi ∈ xs.zipIdx,
        cauchyPfaffianProductFormula (xs.eraseIdx yi.2))
    (hodd : Odd xs.length)
    (hnodup : xs.Nodup)
    (hzero : (0 : Complex) ∈ xs)
    (hx : x ≠ 0) (hxden : ∀ i : Fin xs.length, x + xs.get i ≠ 0)
    (hprod : cauchyPairProductList xs ≠ 0) :
    cauchyPfaffianProductFormula (x :: xs) := by
  have hnorm : cauchyPfaffianNormalizedRecurrence x xs :=
    cauchyPfaffianNormalizedRecurrence_of_mem_zero
      x xs hodd hnodup hzero hx hxden hprod
  exact cauchyPfaffianProductFormula_cons_of_normalized x xs htails hprod hnorm

lemma schurPfaffianProductFormula_cons_iff_normalized_of_erase
    (x : Complex) (xs : List Complex)
    (htails :
      ∀ yi ∈ xs.zipIdx,
        schurPfaffianProductFormula (xs.eraseIdx yi.2))
    (hprod : schurPairProductList xs ≠ 0) :
    schurPfaffianProductFormula (x :: xs) ↔
      schurPfaffianNormalizedRecurrence x xs := by
  rw [schurPfaffianProductFormula_cons_iff_recurrence_of_erase x xs htails]
  exact schurPfaffianProductRecurrence_iff_normalized x xs hprod

lemma cauchyPfaffianProductFormula_cons_iff_normalized_of_erase
    (x : Complex) (xs : List Complex)
    (htails :
      ∀ yi ∈ xs.zipIdx,
        cauchyPfaffianProductFormula (xs.eraseIdx yi.2))
    (hprod : cauchyPairProductList xs ≠ 0) :
    cauchyPfaffianProductFormula (x :: xs) ↔
      cauchyPfaffianNormalizedRecurrence x xs := by
  rw [cauchyPfaffianProductFormula_cons_iff_recurrence_of_erase x xs htails]
  exact cauchyPfaffianProductRecurrence_iff_normalized x xs hprod

lemma schurPairProductList_eq_cauchyPairProductList_map_cayley
    (xs : List Complex)
    (hnodup : xs.Nodup)
    (hunit : ∀ x ∈ xs, 1 - x ≠ 0)
    (hden : ∀ x ∈ xs, ∀ y ∈ xs, x ≠ y → 1 - x * y ≠ 0) :
    schurPairProductList xs =
      cauchyPairProductList (xs.map schurCayley) := by
  induction xs with
  | nil =>
      simp [schurPairProductList, cauchyPairProductList]
  | cons x xs ih =>
      rw [schurPairProductList]
      have hxnot : x ∉ xs := (List.nodup_cons.mp hnodup).1
      have hnodup_tail : xs.Nodup := (List.nodup_cons.mp hnodup).2
      have hunit_tail : ∀ y ∈ xs, 1 - y ≠ 0 := by
        intro y hy
        exact hunit y (by simp [hy])
      have hden_tail : ∀ y ∈ xs, ∀ z ∈ xs, y ≠ z → 1 - y * z ≠ 0 := by
        intro y hy z hz hyz
        exact hden y (by simp [hy]) z (by simp [hz]) hyz
      have htail := ih hnodup_tail hunit_tail hden_tail
      have hhead :
          (xs.map fun y => schurScalarKernel x y).prod =
            (xs.map fun y => cauchySchurKernel (schurCayley x) (schurCayley y)).prod := by
        apply congrArg List.prod
        apply List.map_congr_left
        intro y hy
        exact schurScalarKernel_eq_cauchySchurKernel_cayley x y
          (hunit x (by simp)) (hunit y (by simp [hy]))
          (hden x (by simp) y (by simp [hy])
            (by
              intro hxy
              exact hxnot (by simpa [hxy] using hy)))
      calc
        (xs.map fun y => schurScalarKernel x y).prod * schurPairProductList xs
            =
          (xs.map fun y => cauchySchurKernel (schurCayley x) (schurCayley y)).prod *
            cauchyPairProductList (xs.map schurCayley) := by
              rw [hhead, htail]
        _ = cauchyPairProductList ((x :: xs).map schurCayley) := by
              change
                (xs.map fun y => cauchySchurKernel (schurCayley x) (schurCayley y)).prod *
                  cauchyPairProductList (xs.map schurCayley) =
                ((xs.map schurCayley).map fun y =>
                    cauchySchurKernel (schurCayley x) y).prod *
                  cauchyPairProductList (xs.map schurCayley)
              rw [List.map_map]
              change
                (xs.map fun y => cauchySchurKernel (schurCayley x) (schurCayley y)).prod *
                    cauchyPairProductList (xs.map schurCayley) =
                  (xs.map fun y => cauchySchurKernel (schurCayley x) (schurCayley y)).prod *
                    cauchyPairProductList (xs.map schurCayley)
              rfl

lemma schurPairProductFin_eq_cauchyPairProductList_cayley
    {m : Nat} (a : Fin m → Complex)
    (hinj : Function.Injective a)
    (hunit : ∀ i, 1 - a i ≠ 0)
    (hden : schurPairwiseDenomNonzero a) :
    schurPairProductFin a =
      cauchyPairProductList (List.ofFn (fun i : Fin m => schurCayley (a i))) := by
  unfold schurPairProductFin
  simpa [List.map_ofFn] using
    (schurPairProductList_eq_cauchyPairProductList_map_cayley
      (List.ofFn a)
      (List.nodup_ofFn_ofInjective hinj)
      (by
        intro x hx
        rcases List.mem_ofFn.mp hx with ⟨i, rfl⟩
        exact hunit i)
      (by
        intro x hx y hy hxy
        rcases List.mem_ofFn.mp hx with ⟨i, rfl⟩
        rcases List.mem_ofFn.mp hy with ⟨j, rfl⟩
        apply hden i j
        intro hij
        exact hxy (by simp [hij])))

lemma schurPfaffianList_eq_cauchyKernelPfaffian_cayley
    (xs : List Complex)
    (hunit : ∀ x ∈ xs, 1 - x ≠ 0)
    (hden : ∀ x ∈ xs, ∀ y ∈ xs, x ≠ y → 1 - x * y ≠ 0) :
    schurPfaffianList xs =
      listPfaffian
        (fun x y => cauchySchurKernel (schurCayley x) (schurCayley y)) xs := by
  unfold schurPfaffianList
  apply listPfaffian_congr
  intro x hx y hy
  by_cases hxy : x = y
  · subst y
    simp [schurScalarKernel, cauchySchurKernel]
  · exact schurScalarKernel_eq_cauchySchurKernel_cayley x y
      (hunit x hx) (hunit y hy) (hden x hx y hy hxy)

lemma schurPfaffianList_eq_cauchyPfaffianList_map_cayley
    (xs : List Complex)
    (hunit : ∀ x ∈ xs, 1 - x ≠ 0)
    (hden : ∀ x ∈ xs, ∀ y ∈ xs, x ≠ y → 1 - x * y ≠ 0) :
    schurPfaffianList xs = cauchyPfaffianList (xs.map schurCayley) := by
  rw [schurPfaffianList_eq_cauchyKernelPfaffian_cayley xs hunit hden]
  unfold cauchyPfaffianList
  rw [listPfaffian_map]

lemma schurPfaffianList_ofFn_eq_cauchyPfaffianList_cayley
    {m : Nat} (a : Fin m → Complex)
    (hunit : ∀ i, 1 - a i ≠ 0)
    (hden : schurPairwiseDenomNonzero a) :
    schurPfaffianList (List.ofFn a) =
      cauchyPfaffianList (List.ofFn (fun i : Fin m => schurCayley (a i))) := by
  simpa [List.map_ofFn] using
    schurPfaffianList_eq_cauchyPfaffianList_map_cayley
      (List.ofFn a)
      (by
        intro x hx
        rcases List.mem_ofFn.mp hx with ⟨i, rfl⟩
        exact hunit i)
      (by
        intro x hx y hy hxy
        rcases List.mem_ofFn.mp hx with ⟨i, rfl⟩
        rcases List.mem_ofFn.mp hy with ⟨j, rfl⟩
        exact hden i j (fun hij => hxy (by simp [hij])))

lemma schurPfaffianProductFormula_ofFn_of_cauchy_cayley
    {m : Nat} (a : Fin m → Complex)
    (hinj : Function.Injective a)
    (hunit : ∀ i, 1 - a i ≠ 0)
    (hden : schurPairwiseDenomNonzero a)
    (hcauchy :
      cauchyPfaffianProductFormula
        (List.ofFn (fun i : Fin m => schurCayley (a i)))) :
    schurPfaffianProductFormula (List.ofFn a) := by
  unfold schurPfaffianProductFormula cauchyPfaffianProductFormula at *
  rw [schurPfaffianList_ofFn_eq_cauchyPfaffianList_cayley a hunit hden]
  have hpair :
      schurPairProductList (List.ofFn a) =
        cauchyPairProductList
          (List.ofFn (fun i : Fin m => schurCayley (a i))) := by
    simpa [schurPairProductFin] using
      schurPairProductFin_eq_cauchyPairProductList_cayley a hinj hunit hden
  rw [hpair]
  exact hcauchy

lemma schurPfaffianList_eq_negCauchyKernelPfaffian_neg_cayley
    (xs : List Complex)
    (hunit : ∀ x ∈ xs, x + 1 ≠ 0)
    (hden : ∀ x ∈ xs, ∀ y ∈ xs, x ≠ y → 1 - x * y ≠ 0) :
    schurPfaffianList xs =
      listPfaffian
        (fun x y => -cauchySchurKernel (schurNegCayley x) (schurNegCayley y)) xs := by
  unfold schurPfaffianList
  apply listPfaffian_congr
  intro x hx y hy
  by_cases hxy : x = y
  · subst y
    simp [schurScalarKernel, cauchySchurKernel]
  · exact schurScalarKernel_eq_neg_cauchySchurKernel_neg_cayley x y
      (hunit x hx) (hunit y hy) (hden x hx y hy hxy)

lemma schurPfaffianList_eq_negCauchyKernelPfaffianList_map_neg_cayley
    (xs : List Complex)
    (hunit : ∀ x ∈ xs, x + 1 ≠ 0)
    (hden : ∀ x ∈ xs, ∀ y ∈ xs, x ≠ y → 1 - x * y ≠ 0) :
    schurPfaffianList xs =
      listPfaffian (fun x y => -cauchySchurKernel x y) (xs.map schurNegCayley) := by
  rw [schurPfaffianList_eq_negCauchyKernelPfaffian_neg_cayley xs hunit hden]
  rw [listPfaffian_map]

lemma schurPfaffianList_ofFn_eq_negCauchyKernelPfaffianList_neg_cayley
    {m : Nat} (a : Fin m → Complex)
    (hunit : ∀ i, a i + 1 ≠ 0)
    (hden : schurPairwiseDenomNonzero a) :
    schurPfaffianList (List.ofFn a) =
      listPfaffian (fun x y => -cauchySchurKernel x y)
        (List.ofFn (fun i : Fin m => schurNegCayley (a i))) := by
  simpa [List.map_ofFn] using
    schurPfaffianList_eq_negCauchyKernelPfaffianList_map_neg_cayley
      (List.ofFn a)
      (by
        intro x hx
        rcases List.mem_ofFn.mp hx with ⟨i, rfl⟩
        exact hunit i)
      (by
        intro x hx y hy hxy
        rcases List.mem_ofFn.mp hx with ⟨i, rfl⟩
        rcases List.mem_ofFn.mp hy with ⟨j, rfl⟩
        exact hden i j (fun hij => hxy (by simp [hij])))

lemma schurPfaffianList_eq_signed_cauchyPfaffianList_map_neg_cayley
    (xs : List Complex)
    (hunit : ∀ x ∈ xs, x + 1 ≠ 0)
    (hden : ∀ x ∈ xs, ∀ y ∈ xs, x ≠ y → 1 - x * y ≠ 0) :
    schurPfaffianList xs =
      (-1 : Complex) ^ (xs.length / 2) *
        cauchyPfaffianList (xs.map schurNegCayley) := by
  rw [schurPfaffianList_eq_negCauchyKernelPfaffianList_map_neg_cayley xs hunit hden]
  simpa [cauchyPfaffianList] using
    (listPfaffian_neg_kernel cauchySchurKernel (xs.map schurNegCayley))

lemma schurPfaffianList_ofFn_eq_signed_cauchyPfaffianList_neg_cayley
    {m : Nat} (a : Fin m → Complex)
    (hunit : ∀ i, a i + 1 ≠ 0)
    (hden : schurPairwiseDenomNonzero a) :
    schurPfaffianList (List.ofFn a) =
      (-1 : Complex) ^ (m / 2) *
        cauchyPfaffianList
          (List.ofFn (fun i : Fin m => schurNegCayley (a i))) := by
  simpa [List.map_ofFn] using
    schurPfaffianList_eq_signed_cauchyPfaffianList_map_neg_cayley
      (List.ofFn a)
      (by
        intro x hx
        rcases List.mem_ofFn.mp hx with ⟨i, rfl⟩
        exact hunit i)
      (by
        intro x hx y hy hxy
        rcases List.mem_ofFn.mp hx with ⟨i, rfl⟩
        rcases List.mem_ofFn.mp hy with ⟨j, rfl⟩
        exact hden i j (fun hij => hxy (by simp [hij])))

lemma pairCount_succ (n : Nat) :
    n + n * (n - 1) / 2 = (n + 1) * n / 2 := by
  rw [← Nat.choose_two_right n]
  have hrhs : (n + 1).choose 2 = (n + 1) * n / 2 := by
    rw [Nat.choose_two_right]
    simp
  rw [← hrhs]
  rw [Nat.choose_succ_succ]
  simp [Nat.choose_one_right]

lemma neg_one_pow_mul_two_sub_one (k : Nat) :
    (-1 : Complex) ^ (k * (2 * k - 1)) = (-1 : Complex) ^ k := by
  have hpar : k * (2 * k - 1) = k + 2 * (k * (k - 1)) := by
    cases k with
    | zero =>
        simp
    | succ k =>
        change (k + 1) * (2 * (k + 1) - 1) =
          k + 1 + 2 * ((k + 1) * k)
        have htwo : 2 * (k + 1) - 1 = 2 * k + 1 := by
          omega
        rw [htwo]
        ring
  rw [hpar, pow_add]
  simp [pow_mul]

lemma neg_one_pow_half_eq_pair_count_of_even {m : Nat} (heven : Even m) :
    (-1 : Complex) ^ (m / 2) =
      (-1 : Complex) ^ (m * (m - 1) / 2) := by
  rcases heven with ⟨k, hk⟩
  rw [hk]
  have hleft : (k + k) / 2 = k := by
    omega
  have hright : (k + k) * (k + k - 1) / 2 = k * (2 * k - 1) := by
    rw [show k + k = 2 * k by ring]
    have hmul : (2 * k) * (2 * k - 1) = 2 * (k * (2 * k - 1)) := by
      ring
    rw [hmul, Nat.mul_div_right _ (by decide : 0 < 2)]
  rw [hleft, hright]
  exact (neg_one_pow_mul_two_sub_one k).symm

lemma schurPairProductList_eq_signed_cauchyPairProductList_map_neg_cayley
    (xs : List Complex)
    (hnodup : xs.Nodup)
    (hunit : ∀ x ∈ xs, x + 1 ≠ 0)
    (hden : ∀ x ∈ xs, ∀ y ∈ xs, x ≠ y → 1 - x * y ≠ 0) :
    schurPairProductList xs =
      (-1 : Complex) ^ (xs.length * (xs.length - 1) / 2) *
        cauchyPairProductList (xs.map schurNegCayley) := by
  induction xs with
  | nil =>
      simp [schurPairProductList, cauchyPairProductList]
  | cons x xs ih =>
      rw [schurPairProductList]
      have hxnot : x ∉ xs := (List.nodup_cons.mp hnodup).1
      have hnodup_tail : xs.Nodup := (List.nodup_cons.mp hnodup).2
      have hunit_tail : ∀ y ∈ xs, y + 1 ≠ 0 := by
        intro y hy
        exact hunit y (by simp [hy])
      have hden_tail : ∀ y ∈ xs, ∀ z ∈ xs, y ≠ z → 1 - y * z ≠ 0 := by
        intro y hy z hz hyz
        exact hden y (by simp [hy]) z (by simp [hz]) hyz
      have htail := ih hnodup_tail hunit_tail hden_tail
      have hhead :
          (xs.map fun y => schurScalarKernel x y).prod =
            (-1 : Complex) ^ xs.length *
              (xs.map fun y =>
                cauchySchurKernel (schurNegCayley x) (schurNegCayley y)).prod := by
        trans (xs.map fun y =>
          -cauchySchurKernel (schurNegCayley x) (schurNegCayley y)).prod
        · apply congrArg List.prod
          apply List.map_congr_left
          intro y hy
          exact schurScalarKernel_eq_neg_cauchySchurKernel_neg_cayley x y
            (hunit x (by simp)) (hunit y (by simp [hy]))
            (hden x (by simp) y (by simp [hy])
              (by
                intro hxy
                exact hxnot (by simpa [hxy] using hy)))
        · rw [show (xs.map fun y =>
              -cauchySchurKernel (schurNegCayley x) (schurNegCayley y)) =
            (xs.map fun y =>
              cauchySchurKernel (schurNegCayley x) (schurNegCayley y)).map Neg.neg by
              simp [List.map_map]]
          rw [List.prod_map_neg]
          simp
      have hsign :
          (-1 : Complex) ^ xs.length *
              (-1 : Complex) ^ (xs.length * (xs.length - 1) / 2) =
            (-1 : Complex) ^ ((xs.length + 1) * xs.length / 2) := by
        rw [← pow_add]
        rw [pairCount_succ]
      have hmap :
          (xs.map fun y =>
            cauchySchurKernel (schurNegCayley x) (schurNegCayley y)).prod =
          ((xs.map schurNegCayley).map fun y =>
            cauchySchurKernel (schurNegCayley x) y).prod := by
        simp [List.map_map, Function.comp_def]
      calc
        (xs.map fun y => schurScalarKernel x y).prod * schurPairProductList xs =
            ((-1 : Complex) ^ xs.length *
              (xs.map fun y =>
                cauchySchurKernel (schurNegCayley x) (schurNegCayley y)).prod) *
              ((-1 : Complex) ^ (xs.length * (xs.length - 1) / 2) *
                cauchyPairProductList (xs.map schurNegCayley)) := by
              rw [hhead, htail]
        _ = ((-1 : Complex) ^ xs.length *
              (-1 : Complex) ^ (xs.length * (xs.length - 1) / 2)) *
              ((xs.map fun y =>
                cauchySchurKernel (schurNegCayley x) (schurNegCayley y)).prod *
                cauchyPairProductList (xs.map schurNegCayley)) := by
              ring
        _ = (-1 : Complex) ^ ((xs.length + 1) * xs.length / 2) *
              ((xs.map fun y =>
                cauchySchurKernel (schurNegCayley x) (schurNegCayley y)).prod *
                cauchyPairProductList (xs.map schurNegCayley)) := by
              rw [hsign]
        _ = (-1 : Complex) ^ ((xs.length + 1) * xs.length / 2) *
              (((xs.map schurNegCayley).map fun y =>
                cauchySchurKernel (schurNegCayley x) y).prod *
                cauchyPairProductList (xs.map schurNegCayley)) := by
              rw [hmap]
        _ = (-1 : Complex) ^ ((x :: xs).length * ((x :: xs).length - 1) / 2) *
              cauchyPairProductList ((x :: xs).map schurNegCayley) := by
              change (-1 : Complex) ^ ((xs.length + 1) * xs.length / 2) *
                  (((xs.map schurNegCayley).map fun y =>
                    cauchySchurKernel (schurNegCayley x) y).prod *
                    cauchyPairProductList (xs.map schurNegCayley)) =
                (-1 : Complex) ^ ((xs.length + 1) * xs.length / 2) *
                  cauchyPairProductList (schurNegCayley x :: xs.map schurNegCayley)
              conv_rhs => rw [cauchyPairProductList.eq_def]

lemma schurPairProductList_ofFn_eq_signed_cauchyPairProductList_neg_cayley
    {m : Nat} (a : Fin m → Complex)
    (hinj : Function.Injective a)
    (hunit : ∀ i, a i + 1 ≠ 0)
    (hden : schurPairwiseDenomNonzero a) :
    schurPairProductList (List.ofFn a) =
      (-1 : Complex) ^ (m * (m - 1) / 2) *
        cauchyPairProductList
          (List.ofFn (fun i : Fin m => schurNegCayley (a i))) := by
  simpa [List.map_ofFn] using
    schurPairProductList_eq_signed_cauchyPairProductList_map_neg_cayley
      (List.ofFn a)
      (List.nodup_ofFn_ofInjective hinj)
      (by
        intro x hx
        rcases List.mem_ofFn.mp hx with ⟨i, rfl⟩
        exact hunit i)
      (by
        intro x hx y hy hxy
        rcases List.mem_ofFn.mp hx with ⟨i, rfl⟩
        rcases List.mem_ofFn.mp hy with ⟨j, rfl⟩
        apply hden i j
        intro hij
        exact hxy (by simp [hij]))

lemma schurPairProductFin_eq_signed_cauchyPairProductList_neg_cayley
    {m : Nat} (a : Fin m → Complex)
    (hinj : Function.Injective a)
    (hunit : ∀ i, a i + 1 ≠ 0)
    (hden : schurPairwiseDenomNonzero a) :
    schurPairProductFin a =
      (-1 : Complex) ^ (m * (m - 1) / 2) *
        cauchyPairProductList
          (List.ofFn (fun i : Fin m => schurNegCayley (a i))) := by
  unfold schurPairProductFin
  exact schurPairProductList_ofFn_eq_signed_cauchyPairProductList_neg_cayley
    a hinj hunit hden

lemma schurPfaffianProductFormula_ofFn_of_cauchy_neg_cayley
    {m : Nat} (a : Fin m → Complex)
    (hinj : Function.Injective a)
    (hunit : ∀ i, a i + 1 ≠ 0)
    (hden : schurPairwiseDenomNonzero a)
    (heven : Even m)
    (hcauchy :
      cauchyPfaffianProductFormula
        (List.ofFn (fun i : Fin m => schurNegCayley (a i)))) :
    schurPfaffianProductFormula (List.ofFn a) := by
  unfold schurPfaffianProductFormula cauchyPfaffianProductFormula at *
  rw [schurPfaffianList_ofFn_eq_signed_cauchyPfaffianList_neg_cayley a hunit hden]
  rw [schurPairProductList_ofFn_eq_signed_cauchyPairProductList_neg_cayley
    a hinj hunit hden]
  rw [hcauchy]
  rw [neg_one_pow_half_eq_pair_count_of_even heven]

lemma schurPairProductList_ne_zero_of_nodup
    (xs : List Complex)
    (hnodup : xs.Nodup)
    (hden : ∀ x ∈ xs, ∀ y ∈ xs, x ≠ y → 1 - x * y ≠ 0) :
    schurPairProductList xs ≠ 0 := by
  induction xs with
  | nil =>
      simp [schurPairProductList]
  | cons x xs ih =>
      rw [schurPairProductList]
      have hxnot : x ∉ xs := by
        exact (List.nodup_cons.mp hnodup).1
      have hnodup_tail : xs.Nodup := by
        exact (List.nodup_cons.mp hnodup).2
      have hhead :
          (xs.map fun y => schurScalarKernel x y).prod ≠ 0 := by
        apply List.prod_ne_zero
        intro hzero
        rcases List.mem_map.mp hzero with ⟨y, hy, hyzero⟩
        have hxy : x ≠ y := by
          intro h
          exact hxnot (by simpa [h] using hy)
        have hkernel : schurScalarKernel x y ≠ 0 := by
          unfold schurScalarKernel
          exact div_ne_zero (sub_ne_zero.mpr (Ne.symm hxy))
            (hden x (by simp) y (by simp [hy]) hxy)
        exact hkernel hyzero
      have htail : schurPairProductList xs ≠ 0 := by
        apply ih hnodup_tail
        intro y hy z hz hyz
        exact hden y (by simp [hy]) z (by simp [hz]) hyz
      exact mul_ne_zero hhead htail

lemma schurPairProductFin_ne_zero_of_injective_pairwise
    {m : Nat} (a : Fin m → Complex)
    (hinj : Function.Injective a)
    (hden : schurPairwiseDenomNonzero a) :
    schurPairProductFin a ≠ 0 := by
  unfold schurPairProductFin
  apply schurPairProductList_ne_zero_of_nodup
  · exact List.nodup_ofFn_ofInjective hinj
  · intro x hx y hy hxy
    rcases List.mem_ofFn.mp hx with ⟨i, rfl⟩
    rcases List.mem_ofFn.mp hy with ⟨j, rfl⟩
    exact hden i j (fun hij => hxy (by simp [hij]))

lemma cauchyPairProductList_ne_zero_of_nodup
    (xs : List Complex)
    (hnodup : xs.Nodup)
    (hden : ∀ x ∈ xs, ∀ y ∈ xs, x ≠ y → y + x ≠ 0) :
    cauchyPairProductList xs ≠ 0 := by
  induction xs with
  | nil =>
      simp [cauchyPairProductList]
  | cons x xs ih =>
      rw [cauchyPairProductList]
      have hxnot : x ∉ xs := by
        exact (List.nodup_cons.mp hnodup).1
      have hnodup_tail : xs.Nodup := by
        exact (List.nodup_cons.mp hnodup).2
      have hhead :
          (xs.map fun y => cauchySchurKernel x y).prod ≠ 0 := by
        apply List.prod_ne_zero
        intro hzero
        rcases List.mem_map.mp hzero with ⟨y, hy, hyzero⟩
        have hxy : x ≠ y := by
          intro h
          exact hxnot (by simpa [h] using hy)
        have hkernel : cauchySchurKernel x y ≠ 0 :=
          cauchySchurKernel_ne_zero hxy
            (hden x (by simp) y (by simp [hy]) hxy)
        exact hkernel hyzero
      have htail : cauchyPairProductList xs ≠ 0 := by
        apply ih hnodup_tail
        intro y hy z hz hyz
        exact hden y (by simp [hy]) z (by simp [hz]) hyz
      exact mul_ne_zero hhead htail

lemma cauchyPairProductFin_ne_zero_of_injective_pairwise
    {m : Nat} (a : Fin m → Complex)
    (hinj : Function.Injective a)
    (hden : cauchyPairwiseDenomNonzero a) :
    cauchyPairProductFin a ≠ 0 := by
  unfold cauchyPairProductFin
  apply cauchyPairProductList_ne_zero_of_nodup
  · exact List.nodup_ofFn_ofInjective hinj
  · intro x hx y hy hxy
    rcases List.mem_ofFn.mp hx with ⟨i, rfl⟩
    rcases List.mem_ofFn.mp hy with ⟨j, rfl⟩
    exact hden i j (fun hij => hxy (by simp [hij]))

lemma cauchyPfaffianProductFormula_of_even_nodup
    (xs : List Complex)
    (heven : Even xs.length)
    (hnodup : xs.Nodup)
    (hnonzero : ∀ x ∈ xs, x ≠ 0)
    (hden : ∀ x ∈ xs, ∀ y ∈ xs, x ≠ y → y + x ≠ 0) :
    cauchyPfaffianProductFormula xs := by
  let P : Nat → Prop := fun n =>
    ∀ ys : List Complex,
      ys.length = n →
      Even ys.length →
      ys.Nodup →
      (∀ x ∈ ys, x ≠ 0) →
      (∀ x ∈ ys, ∀ y ∈ ys, x ≠ y → y + x ≠ 0) →
      cauchyPfaffianProductFormula ys
  have hP : ∀ n, P n := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
        intro ys hlen heven hnodup hnonzero hden
        cases ys with
        | nil =>
            simp [cauchyPfaffianProductFormula, cauchyPfaffianList, cauchyPairProductList]
        | cons x tail =>
            have htail_odd : Odd tail.length := by
              have heven_succ : Even (tail.length + 1) := by
                simpa [List.length_cons] using heven
              exact Nat.not_even_iff_odd.mp (Nat.even_add_one.mp heven_succ)
            have htail_nodup : tail.Nodup := (List.nodup_cons.mp hnodup).2
            have hxnot : x ∉ tail := (List.nodup_cons.mp hnodup).1
            have htail_nonzero : ∀ i : Fin tail.length, tail.get i ≠ 0 := by
              intro i
              exact hnonzero (tail.get i)
                (List.mem_cons_of_mem x (List.get_mem tail i))
            have hx_nonzero : x ≠ 0 := hnonzero x (by simp)
            have htail_den :
                ∀ y ∈ tail, ∀ z ∈ tail, y ≠ z → z + y ≠ 0 := by
              intro y hy z hz hyz
              exact hden y (by simp [hy]) z (by simp [hz]) hyz
            have htail_pair_ne : cauchyPairProductList tail ≠ 0 :=
              cauchyPairProductList_ne_zero_of_nodup tail htail_nodup htail_den
            have htail_inj :
                Set.InjOn tail.get (Finset.univ : Finset (Fin tail.length)) := by
              intro i hi j hj hij
              exact htail_nodup.injective_get hij
            have hxden : ∀ i : Fin tail.length, x + tail.get i ≠ 0 := by
              intro i
              have hne : x ≠ tail.get i := by
                intro h
                exact hxnot (by simpa [h] using List.get_mem tail i)
              have hsum : tail.get i + x ≠ 0 :=
                hden x (by simp) (tail.get i)
                  (List.mem_cons_of_mem x (List.get_mem tail i)) hne
              simpa [add_comm] using hsum
            have hnorm : cauchyPfaffianNormalizedRecurrence x tail :=
              cauchyPfaffianNormalizedRecurrence_of_get x tail htail_odd htail_inj
                htail_nonzero hx_nonzero hxden htail_pair_ne
            have htails :
                ∀ yi ∈ tail.zipIdx,
                  cauchyPfaffianProductFormula (tail.eraseIdx yi.2) := by
              intro yi hyi
              have hlt : yi.2 < tail.length := by
                simpa using (List.snd_lt_of_mem_zipIdx hyi)
              have hlen_erase : (tail.eraseIdx yi.2).length = tail.length - 1 :=
                List.length_eraseIdx_of_lt hlt
              have hlt_n : (tail.eraseIdx yi.2).length < n := by
                rw [hlen_erase]
                have hyslen : tail.length + 1 = n := by
                  simpa [List.length_cons] using hlen
                omega
              have heven_erase : Even (tail.eraseIdx yi.2).length := by
                rw [hlen_erase]
                exact Nat.Odd.sub_odd htail_odd odd_one
              have hnodup_erase : (tail.eraseIdx yi.2).Nodup :=
                htail_nodup.eraseIdx yi.2
              have hnonzero_erase : ∀ y ∈ tail.eraseIdx yi.2, y ≠ 0 := by
                intro y hy
                exact hnonzero y (List.mem_cons_of_mem x (List.eraseIdx_subset hy))
              have hden_erase :
                  ∀ y ∈ tail.eraseIdx yi.2, ∀ z ∈ tail.eraseIdx yi.2,
                    y ≠ z → z + y ≠ 0 := by
                intro y hy z hz hyz
                exact hden y (List.mem_cons_of_mem x (List.eraseIdx_subset hy))
                  z (List.mem_cons_of_mem x (List.eraseIdx_subset hz)) hyz
              exact ih (tail.eraseIdx yi.2).length hlt_n
                (tail.eraseIdx yi.2) rfl heven_erase hnodup_erase
                hnonzero_erase hden_erase
            exact cauchyPfaffianProductFormula_cons_of_normalized x tail htails
              htail_pair_ne hnorm
  exact hP xs.length xs rfl heven hnodup hnonzero hden

lemma cauchyPfaffianProductFormula_ofFn_even
    {m : Nat} (u : Fin m → Complex)
    (heven : Even m)
    (hinj : Function.Injective u)
    (hnonzero : ∀ i, u i ≠ 0)
    (hden : cauchyPairwiseDenomNonzero u) :
    cauchyPfaffianProductFormula (List.ofFn u) := by
  apply cauchyPfaffianProductFormula_of_even_nodup
  · simpa using heven
  · exact List.nodup_ofFn_ofInjective hinj
  · intro x hx
    rcases List.mem_ofFn.mp hx with ⟨i, rfl⟩
    exact hnonzero i
  · intro x hx y hy hxy
    rcases List.mem_ofFn.mp hx with ⟨i, rfl⟩
    rcases List.mem_ofFn.mp hy with ⟨j, rfl⟩
    exact hden i j (fun hij => hxy (by simp [hij]))

lemma cauchyPfaffianProductFormula_cons_zero_of_odd_nodup
    (xs : List Complex)
    (hodd : Odd xs.length)
    (hnodup : xs.Nodup)
    (hnonzero : ∀ x ∈ xs, x ≠ 0)
    (hden : ∀ x ∈ xs, ∀ y ∈ xs, x ≠ y → y + x ≠ 0) :
    cauchyPfaffianProductFormula (0 :: xs) := by
  have hprod : cauchyPairProductList xs ≠ 0 :=
    cauchyPairProductList_ne_zero_of_nodup xs hnodup hden
  have hinj : Set.InjOn xs.get (Finset.univ : Finset (Fin xs.length)) := by
    intro i hi j hj hij
    exact hnodup.injective_get hij
  have hnorm : cauchyPfaffianNormalizedRecurrence 0 xs :=
    cauchyPfaffianNormalizedRecurrence_zero_of_get xs hodd hinj
      (by
        intro i
        exact hnonzero (xs.get i) (List.get_mem xs i))
      hprod
  have htails :
      ∀ yi ∈ xs.zipIdx,
        cauchyPfaffianProductFormula (xs.eraseIdx yi.2) := by
    intro yi hyi
    have hlt : yi.2 < xs.length := by
      simpa using (List.snd_lt_of_mem_zipIdx hyi)
    have hlen_erase : (xs.eraseIdx yi.2).length = xs.length - 1 :=
      List.length_eraseIdx_of_lt hlt
    have heven_erase : Even (xs.eraseIdx yi.2).length := by
      rw [hlen_erase]
      exact Nat.Odd.sub_odd hodd odd_one
    apply cauchyPfaffianProductFormula_of_even_nodup
    · exact heven_erase
    · exact hnodup.eraseIdx yi.2
    · intro y hy
      exact hnonzero y (List.eraseIdx_subset hy)
    · intro y hy z hz hyz
      exact hden y (List.eraseIdx_subset hy) z (List.eraseIdx_subset hz) hyz
  exact cauchyPfaffianProductFormula_cons_of_normalized 0 xs htails hprod hnorm

lemma cauchyPfaffianProductFormula_of_even_nodup_mem_zero
    (xs : List Complex)
    (heven : Even xs.length)
    (hnodup : xs.Nodup)
    (hzero : (0 : Complex) ∈ xs)
    (hden : ∀ x ∈ xs, ∀ y ∈ xs, x ≠ y → y + x ≠ 0) :
    cauchyPfaffianProductFormula xs := by
  let P : Nat → Prop := fun n =>
    ∀ ys : List Complex,
      ys.length = n →
      Even ys.length →
      ys.Nodup →
      (0 : Complex) ∈ ys →
      (∀ x ∈ ys, ∀ y ∈ ys, x ≠ y → y + x ≠ 0) →
      cauchyPfaffianProductFormula ys
  have hP : ∀ n, P n := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
        intro ys hlen heven hnodup hzero hden
        cases ys with
        | nil =>
            simp at hzero
        | cons x tail =>
            have htail_odd : Odd tail.length := by
              have heven_succ : Even (tail.length + 1) := by
                simpa [List.length_cons] using heven
              exact Nat.not_even_iff_odd.mp (Nat.even_add_one.mp heven_succ)
            have hxnot : x ∉ tail := (List.nodup_cons.mp hnodup).1
            have htail_nodup : tail.Nodup := (List.nodup_cons.mp hnodup).2
            have htail_den :
                ∀ y ∈ tail, ∀ z ∈ tail, y ≠ z → z + y ≠ 0 := by
              intro y hy z hz hyz
              exact hden y (by simp [hy]) z (by simp [hz]) hyz
            by_cases hxzero : x = 0
            · subst x
              apply cauchyPfaffianProductFormula_cons_zero_of_odd_nodup
              · exact htail_odd
              · exact htail_nodup
              · intro y hy hyzero
                apply hxnot
                simpa [hyzero] using hy
              · exact htail_den
            · have hzero_tail : (0 : Complex) ∈ tail := by
                rcases List.mem_cons.mp hzero with hhead | htail
                · exfalso
                  exact hxzero hhead.symm
                · exact htail
              have htail_pair_ne : cauchyPairProductList tail ≠ 0 :=
                cauchyPairProductList_ne_zero_of_nodup tail htail_nodup htail_den
              have hxden : ∀ i : Fin tail.length, x + tail.get i ≠ 0 := by
                intro i
                have hne : x ≠ tail.get i := by
                  intro h
                  exact hxnot (by simpa [h] using List.get_mem tail i)
                have hsum : tail.get i + x ≠ 0 :=
                  hden x (by simp) (tail.get i)
                    (List.mem_cons_of_mem x (List.get_mem tail i)) hne
                simpa [add_comm] using hsum
              have htails :
                  ∀ yi ∈ tail.zipIdx,
                    cauchyPfaffianProductFormula (tail.eraseIdx yi.2) := by
                intro yi hyi
                have hlt : yi.2 < tail.length := by
                  simpa using (List.snd_lt_of_mem_zipIdx hyi)
                have hlen_erase : (tail.eraseIdx yi.2).length = tail.length - 1 :=
                  List.length_eraseIdx_of_lt hlt
                have hlt_n : (tail.eraseIdx yi.2).length < n := by
                  rw [hlen_erase]
                  have hyslen : tail.length + 1 = n := by
                    simpa [List.length_cons] using hlen
                  omega
                have heven_erase : Even (tail.eraseIdx yi.2).length := by
                  rw [hlen_erase]
                  exact Nat.Odd.sub_odd htail_odd odd_one
                have hnodup_erase : (tail.eraseIdx yi.2).Nodup :=
                  htail_nodup.eraseIdx yi.2
                have hden_erase :
                    ∀ y ∈ tail.eraseIdx yi.2, ∀ z ∈ tail.eraseIdx yi.2,
                      y ≠ z → z + y ≠ 0 := by
                  intro y hy z hz hyz
                  exact htail_den y (List.eraseIdx_subset hy)
                    z (List.eraseIdx_subset hz) hyz
                by_cases hzero_erase : (0 : Complex) ∈ tail.eraseIdx yi.2
                · exact ih (tail.eraseIdx yi.2).length hlt_n
                    (tail.eraseIdx yi.2) rfl heven_erase hnodup_erase
                    hzero_erase hden_erase
                · apply cauchyPfaffianProductFormula_of_even_nodup
                  · exact heven_erase
                  · exact hnodup_erase
                  · intro y hy hyzero
                    exact hzero_erase (by simpa [hyzero] using hy)
                  · exact hden_erase
              exact cauchyPfaffianProductFormula_cons_of_mem_zero_tail
                x tail htails htail_odd htail_nodup hzero_tail
                    hxzero hxden htail_pair_ne
  exact hP xs.length xs rfl heven hnodup hzero hden

lemma schurPfaffianProductFormula_of_even_nodup_mem_neg_one
    (xs : List Complex)
    (heven : Even xs.length)
    (hnodup : xs.Nodup)
    (hneg : (-1 : Complex) ∈ xs)
    (hunit : ∀ x ∈ xs, 1 - x ≠ 0)
    (hden : ∀ x ∈ xs, ∀ y ∈ xs, x ≠ y → 1 - x * y ≠ 0) :
    schurPfaffianProductFormula xs := by
  have hmap_nodup : (xs.map schurCayley).Nodup := by
    apply hnodup.map_on
    intro a ha b hb hab
    by_contra hne
    have hsub :
        schurCayley b - schurCayley a ≠ 0 :=
      schurCayley_sub_ne_zero (hunit a ha) (hunit b hb) hne
    apply hsub
    exact sub_eq_zero.mpr hab.symm
  have hmap_zero : (0 : Complex) ∈ xs.map schurCayley := by
    exact List.mem_map.mpr ⟨(-1 : Complex), hneg, schurCayley_neg_one⟩
  have hmap_den :
      ∀ u ∈ xs.map schurCayley, ∀ v ∈ xs.map schurCayley,
        u ≠ v → v + u ≠ 0 := by
    intro u hu v hv huv
    rcases List.mem_map.mp hu with ⟨a, ha, rfl⟩
    rcases List.mem_map.mp hv with ⟨b, hb, rfl⟩
    have hab : a ≠ b := by
      intro h
      apply huv
      simp [h]
    exact schurCayley_add_ne_zero (hunit a ha) (hunit b hb)
      (hden a ha b hb hab)
  have hcauchy :
      cauchyPfaffianProductFormula (xs.map schurCayley) := by
    apply cauchyPfaffianProductFormula_of_even_nodup_mem_zero
    · simpa using heven
    · exact hmap_nodup
    · exact hmap_zero
    · exact hmap_den
  unfold schurPfaffianProductFormula cauchyPfaffianProductFormula at *
  rw [schurPfaffianList_eq_cauchyPfaffianList_map_cayley xs hunit hden]
  rw [schurPairProductList_eq_cauchyPairProductList_map_cayley
    xs hnodup hunit hden]
  exact hcauchy

lemma schurPfaffianProductFormula_of_even_nodup_no_one_no_neg_one
    (xs : List Complex)
    (heven : Even xs.length)
    (hnodup : xs.Nodup)
    (hnotone : ∀ x ∈ xs, x ≠ 1)
    (hnotneg : ∀ x ∈ xs, x ≠ -1)
    (hden : ∀ x ∈ xs, ∀ y ∈ xs, x ≠ y → 1 - x * y ≠ 0) :
    schurPfaffianProductFormula xs := by
  have hunit : ∀ x ∈ xs, 1 - x ≠ 0 := by
    intro x hx
    exact sub_ne_zero.mpr (Ne.symm (hnotone x hx))
  have hmap_nodup : (xs.map schurCayley).Nodup := by
    apply hnodup.map_on
    intro a ha b hb hab
    by_contra hne
    have hsub :
        schurCayley b - schurCayley a ≠ 0 :=
      schurCayley_sub_ne_zero (hunit a ha) (hunit b hb) hne
    apply hsub
    exact sub_eq_zero.mpr hab.symm
  have hmap_nonzero : ∀ u ∈ xs.map schurCayley, u ≠ 0 := by
    intro u hu
    rcases List.mem_map.mp hu with ⟨a, ha, rfl⟩
    exact schurCayley_ne_zero a (hunit a ha) (hnotneg a ha)
  have hmap_den :
      ∀ u ∈ xs.map schurCayley, ∀ v ∈ xs.map schurCayley,
        u ≠ v → v + u ≠ 0 := by
    intro u hu v hv huv
    rcases List.mem_map.mp hu with ⟨a, ha, rfl⟩
    rcases List.mem_map.mp hv with ⟨b, hb, rfl⟩
    have hab : a ≠ b := by
      intro h
      apply huv
      simp [h]
    exact schurCayley_add_ne_zero (hunit a ha) (hunit b hb)
      (hden a ha b hb hab)
  have hcauchy :
      cauchyPfaffianProductFormula (xs.map schurCayley) := by
    apply cauchyPfaffianProductFormula_of_even_nodup
    · simpa using heven
    · exact hmap_nodup
    · exact hmap_nonzero
    · exact hmap_den
  unfold schurPfaffianProductFormula cauchyPfaffianProductFormula at *
  rw [schurPfaffianList_eq_cauchyPfaffianList_map_cayley xs hunit hden]
  rw [schurPairProductList_eq_cauchyPairProductList_map_cayley
    xs hnodup hunit hden]
  exact hcauchy

lemma schurPfaffianProductFormula_cons_one_of_odd_tail_mem_neg_one
    (xs : List Complex)
    (hodd : Odd xs.length)
    (hnodup : xs.Nodup)
    (hneg : (-1 : Complex) ∈ xs)
    (hnotone : ∀ x ∈ xs, x ≠ 1)
    (hden : ∀ x ∈ xs, ∀ y ∈ xs, x ≠ y → 1 - x * y ≠ 0) :
    schurPfaffianProductFormula (1 :: xs) := by
  rcases List.mem_iff_get.mp hneg with ⟨z, hzneg⟩
  have hinj : Set.InjOn xs.get (Finset.univ : Finset (Fin xs.length)) := by
    intro i hi j hj hij
    exact hnodup.injective_get hij
  have hnotone_idx : ∀ i : Fin xs.length, xs.get i ≠ 1 := by
    intro i
    exact hnotone (xs.get i) (List.get_mem xs i)
  have hden_idx :
      ∀ i j : Fin xs.length, i ≠ j →
        1 - xs.get i * xs.get j ≠ 0 := by
    intro i j hij
    have hval : xs.get i ≠ xs.get j := by
      intro h
      exact hij (hnodup.injective_get h)
    exact hden (xs.get i) (List.get_mem xs i)
      (xs.get j) (List.get_mem xs j) hval
  have hprod : schurPairProductList xs ≠ 0 :=
    schurPairProductList_ne_zero_of_nodup xs hnodup hden
  have hnorm : schurPfaffianNormalizedRecurrence 1 xs :=
    schurPfaffianNormalizedRecurrence_one_of_single_neg_one
      xs hodd hinj hnotone_idx hden_idx hzneg hprod
  have htails :
      ∀ yi ∈ xs.zipIdx,
        schurPfaffianProductFormula (xs.eraseIdx yi.2) := by
    intro yi hyi
    have hlt : yi.2 < xs.length := by
      simpa using (List.snd_lt_of_mem_zipIdx hyi)
    have hlen_erase : (xs.eraseIdx yi.2).length = xs.length - 1 :=
      List.length_eraseIdx_of_lt hlt
    have heven_erase : Even (xs.eraseIdx yi.2).length := by
      rw [hlen_erase]
      exact Nat.Odd.sub_odd hodd odd_one
    have hnodup_erase : (xs.eraseIdx yi.2).Nodup :=
      hnodup.eraseIdx yi.2
    have hnotone_erase :
        ∀ x ∈ xs.eraseIdx yi.2, x ≠ 1 := by
      intro x hx
      exact hnotone x (List.eraseIdx_subset hx)
    have hden_erase :
        ∀ x ∈ xs.eraseIdx yi.2, ∀ y ∈ xs.eraseIdx yi.2,
          x ≠ y → 1 - x * y ≠ 0 := by
      intro x hx y hy hxy
      exact hden x (List.eraseIdx_subset hx) y (List.eraseIdx_subset hy) hxy
    by_cases hneg_erase : (-1 : Complex) ∈ xs.eraseIdx yi.2
    · apply schurPfaffianProductFormula_of_even_nodup_mem_neg_one
      · exact heven_erase
      · exact hnodup_erase
      · exact hneg_erase
      · intro x hx
        exact sub_ne_zero.mpr (Ne.symm (hnotone_erase x hx))
      · exact hden_erase
    · apply schurPfaffianProductFormula_of_even_nodup_no_one_no_neg_one
      · exact heven_erase
      · exact hnodup_erase
      · exact hnotone_erase
      · intro x hx hxneg
        exact hneg_erase (by simpa [hxneg] using hx)
      · exact hden_erase
  exact schurPfaffianProductFormula_cons_of_normalized
    1 xs htails hprod hnorm

lemma schurPfaffianProductFormula_ofFn_head_one_tail_mem_neg_one
    {m : Nat} (a : Fin (m + 1) → Complex)
    (hhead : a 0 = 1)
    (hodd : Odd m)
    (htail_nodup : (List.ofFn (fun i : Fin m => a i.succ)).Nodup)
    (htail_neg : (-1 : Complex) ∈ List.ofFn (fun i : Fin m => a i.succ))
    (htail_notone :
      ∀ x ∈ List.ofFn (fun i : Fin m => a i.succ), x ≠ 1)
    (htail_den :
      ∀ x ∈ List.ofFn (fun i : Fin m => a i.succ),
        ∀ y ∈ List.ofFn (fun i : Fin m => a i.succ),
          x ≠ y → 1 - x * y ≠ 0) :
    schurPfaffianProductFormula (List.ofFn a) := by
  have htail :
      schurPfaffianProductFormula
        (1 :: List.ofFn (fun i : Fin m => a i.succ)) :=
    schurPfaffianProductFormula_cons_one_of_odd_tail_mem_neg_one
      (List.ofFn (fun i : Fin m => a i.succ))
      (by simpa using hodd) htail_nodup htail_neg htail_notone htail_den
  simpa [List.ofFn_succ, hhead] using htail

lemma cauchyPfaffianProductFormula_ofFn_zero_cons
    {m : Nat} (u : Fin (m + 1) → Complex)
    (hzero : u 0 = 0)
    (hodd : Odd m)
    (hinj_tail : Function.Injective (fun i : Fin m => u i.succ))
    (hnonzero_tail : ∀ i : Fin m, u i.succ ≠ 0)
    (hden_tail : cauchyPairwiseDenomNonzero (fun i : Fin m => u i.succ)) :
    cauchyPfaffianProductFormula (List.ofFn u) := by
  have htail :
      cauchyPfaffianProductFormula
        (0 :: List.ofFn (fun i : Fin m => u i.succ)) := by
    apply cauchyPfaffianProductFormula_cons_zero_of_odd_nodup
    · simpa using hodd
    · exact List.nodup_ofFn_ofInjective hinj_tail
    · intro x hx
      rcases List.mem_ofFn.mp hx with ⟨i, rfl⟩
      exact hnonzero_tail i
    · intro x hx y hy hxy
      rcases List.mem_ofFn.mp hx with ⟨i, rfl⟩
      rcases List.mem_ofFn.mp hy with ⟨j, rfl⟩
      exact hden_tail i j (fun hij => hxy (by simp [hij]))
  simpa [List.ofFn_succ, hzero] using htail

lemma schurPairProductList_append_single (a : List Complex) (z : Complex) :
    schurPairProductList (a ++ [z]) =
      schurPairProductList a * schurResolventProductList a z := by
  induction a with
  | nil =>
      simp [schurPairProductList, schurResolventProductList]
  | cons x xs ih =>
      simp [schurPairProductList, schurResolventProductList, ih, List.map_append,
        List.prod_append]
      ring

lemma schurPairProductList_append_two (a : List Complex) (z w : Complex) :
    schurPairProductList (a ++ [z, w]) =
      schurPairProductList a *
        schurResolventProductList a z *
        schurResolventProductList a w *
        schurScalarKernel z w := by
  rw [show a ++ [z, w] = (a ++ [z]) ++ [w] by simp]
  rw [schurPairProductList_append_single, schurPairProductList_append_single]
  simp [schurResolventProductList, schurScalarKernel, List.map_append, List.prod_append]
  ring

lemma cauchyPairProductList_append_single (a : List Complex) (z : Complex) :
    cauchyPairProductList (a ++ [z]) =
      cauchyPairProductList a *
        (a.map fun x => cauchySchurKernel x z).prod := by
  induction a with
  | nil =>
      simp [cauchyPairProductList]
  | cons x xs ih =>
      simp [cauchyPairProductList, ih, List.map_append, List.prod_append]
      ring

lemma cauchyPairProductList_append_two (a : List Complex) (z w : Complex) :
    cauchyPairProductList (a ++ [z, w]) =
      cauchyPairProductList a *
        (a.map fun x => cauchySchurKernel x z).prod *
        (a.map fun x => cauchySchurKernel x w).prod *
        cauchySchurKernel z w := by
  rw [show a ++ [z, w] = (a ++ [z]) ++ [w] by simp]
  rw [cauchyPairProductList_append_single, cauchyPairProductList_append_single]
  simp [List.map_append, List.prod_append]
  ring

lemma schurResolventProductList_ofFn {m : Nat} (a : Fin m → Complex)
    (z : Complex) :
    schurResolventProductList (List.ofFn a) z =
      schurResolventProduct (Finset.univ : Finset (Fin m)) a z := by
  simp [schurResolventProductList, schurResolventProduct, schurResolventVector,
    schurScalarKernel, List.map_ofFn, List.prod_ofFn]

lemma schurPairProductList_ofFn_append_two {m : Nat} (a : Fin m → Complex)
    (z w : Complex) :
    schurPairProductList (List.ofFn a ++ [z, w]) =
      schurPairProductList (List.ofFn a) *
        schurResolventProduct (Finset.univ : Finset (Fin m)) a z *
        schurResolventProduct (Finset.univ : Finset (Fin m)) a w *
        schurScalarKernel z w := by
  rw [schurPairProductList_append_two]
  rw [schurResolventProductList_ofFn, schurResolventProductList_ofFn]

lemma schurPairProductFin_append_two {m : Nat} (a : Fin m → Complex)
    (z w : Complex) :
    schurPairProductFin (Fin.append a ![z, w]) =
      schurPairProductFin a *
        schurResolventProduct (Finset.univ : Finset (Fin m)) a z *
        schurResolventProduct (Finset.univ : Finset (Fin m)) a w *
        schurScalarKernel z w := by
  unfold schurPairProductFin
  rw [List.ofFn_fin_append]
  simp [schurPairProductList_ofFn_append_two]

lemma schurPairProductFin_augmentedNodeFin {m : Nat} (a : Fin m → Complex)
    (z w : Complex) :
    schurPairProductFin (schurAugmentedNodeFin a z w) =
      schurPairProductFin a *
        schurResolventProduct (Finset.univ : Finset (Fin m)) a z *
        schurResolventProduct (Finset.univ : Finset (Fin m)) a w *
        schurScalarKernel z w :=
  schurPairProductFin_append_two a z w

lemma schurResolventProduct_ne_zero {ι : Type*} (s : Finset ι)
    (a : ι → Complex) (z : Complex)
    (hnode : ∀ i ∈ s, a i ≠ z)
    (hden : ∀ i ∈ s, 1 - a i * z ≠ 0) :
    schurResolventProduct s a z ≠ 0 := by
  unfold schurResolventProduct
  rw [Finset.prod_ne_zero_iff]
  intro i hi
  unfold schurResolventVector
  exact div_ne_zero (sub_ne_zero.mpr (Ne.symm (hnode i hi))) (hden i hi)

lemma schurScalarKernel_ne_zero
    {z w : Complex} (hzw : z ≠ w) (hden : 1 - z * w ≠ 0) :
    schurScalarKernel z w ≠ 0 := by
  unfold schurScalarKernel
  exact div_ne_zero (sub_ne_zero.mpr (Ne.symm hzw)) hden

lemma schurPairProductFin_augmentedNodeFin_ne_zero
    {m : Nat} (a : Fin m → Complex) (z w : Complex)
    (hbase : schurPairProductFin a ≠ 0)
    (hznode : ∀ i : Fin m, a i ≠ z)
    (hwnode : ∀ i : Fin m, a i ≠ w)
    (hzden : ∀ i : Fin m, 1 - a i * z ≠ 0)
    (hwden : ∀ i : Fin m, 1 - a i * w ≠ 0)
    (hzw : z ≠ w) (hzwden : 1 - z * w ≠ 0) :
    schurPairProductFin (schurAugmentedNodeFin a z w) ≠ 0 := by
  rw [schurPairProductFin_augmentedNodeFin]
  exact mul_ne_zero
    (mul_ne_zero
      (mul_ne_zero hbase
        (schurResolventProduct_ne_zero (Finset.univ : Finset (Fin m)) a z
          (fun i _ => hznode i) (fun i _ => hzden i)))
      (schurResolventProduct_ne_zero (Finset.univ : Finset (Fin m)) a w
        (fun i _ => hwnode i) (fun i _ => hwden i)))
    (schurScalarKernel_ne_zero hzw hzwden)

lemma schurAugmentedNodeFin_pairwiseDenomNonzero
    {m : Nat} (a : Fin m → Complex) (z w : Complex)
    (hbase : schurPairwiseDenomNonzero a)
    (hzden : ∀ i : Fin m, 1 - a i * z ≠ 0)
    (hwden : ∀ i : Fin m, 1 - a i * w ≠ 0)
    (hzwden : 1 - z * w ≠ 0) :
    schurPairwiseDenomNonzero (schurAugmentedNodeFin a z w) := by
  intro i j hij
  refine Fin.addCases (motive := fun i => i ≠ j →
      1 - schurAugmentedNodeFin a z w i *
          schurAugmentedNodeFin a z w j ≠ 0) ?_ ?_ i hij
  · intro ii hij'
    refine Fin.addCases (motive := fun j => Fin.castAdd 2 ii ≠ j →
        1 - schurAugmentedNodeFin a z w (Fin.castAdd 2 ii) *
            schurAugmentedNodeFin a z w j ≠ 0) ?_ ?_ j hij'
    · intro jj hij''
      rw [schurAugmentedNodeFin, Fin.append_left, Fin.append_left]
      exact hbase ii jj (fun h => hij'' (by simp [h]))
    · intro jj _hij''
      fin_cases jj
      · rw [schurAugmentedNodeFin, Fin.append_left, Fin.append_right]
        exact hzden ii
      · rw [schurAugmentedNodeFin, Fin.append_left, Fin.append_right]
        exact hwden ii
  · intro ii hij'
    refine Fin.addCases (motive := fun j => Fin.natAdd m ii ≠ j →
        1 - schurAugmentedNodeFin a z w (Fin.natAdd m ii) *
            schurAugmentedNodeFin a z w j ≠ 0) ?_ ?_ j hij'
    · intro jj _hij''
      fin_cases ii
      · rw [schurAugmentedNodeFin, Fin.append_right, Fin.append_left]
        convert hzden jj using 1
        simp
        ring
      · rw [schurAugmentedNodeFin, Fin.append_right, Fin.append_left]
        convert hwden jj using 1
        simp
        ring
    · intro jj hij''
      fin_cases ii <;> fin_cases jj
      · exact (hij'' rfl).elim
      · rw [schurAugmentedNodeFin, Fin.append_right, Fin.append_right]
        exact hzwden
      · rw [schurAugmentedNodeFin, Fin.append_right, Fin.append_right]
        convert hzwden using 1
        simp
        ring
      · exact (hij'' rfl).elim

lemma schurAugmentedNodeFin_injective
    {m : Nat} (a : Fin m → Complex) (z w : Complex)
    (hinj : Function.Injective a)
    (hznode : ∀ i : Fin m, a i ≠ z)
    (hwnode : ∀ i : Fin m, a i ≠ w)
    (hzw : z ≠ w) :
    Function.Injective (schurAugmentedNodeFin a z w) := by
  intro i j hval
  refine Fin.addCases (motive := fun i =>
      schurAugmentedNodeFin a z w i = schurAugmentedNodeFin a z w j → i = j)
    ?_ ?_ i hval
  · intro ii hval'
    refine Fin.addCases (motive := fun j =>
        schurAugmentedNodeFin a z w (Fin.castAdd 2 ii) =
          schurAugmentedNodeFin a z w j → Fin.castAdd 2 ii = j) ?_ ?_ j hval'
    · intro jj hval''
      rw [schurAugmentedNodeFin, Fin.append_left, Fin.append_left] at hval''
      exact congrArg (Fin.castAdd 2) (hinj hval'')
    · intro jj hval''
      fin_cases jj
      · rw [schurAugmentedNodeFin, Fin.append_left, Fin.append_right] at hval''
        exact (hznode ii hval'').elim
      · rw [schurAugmentedNodeFin, Fin.append_left, Fin.append_right] at hval''
        exact (hwnode ii hval'').elim
  · intro ii hval'
    refine Fin.addCases (motive := fun j =>
        schurAugmentedNodeFin a z w (Fin.natAdd m ii) =
          schurAugmentedNodeFin a z w j → Fin.natAdd m ii = j) ?_ ?_ j hval'
    · intro jj hval''
      fin_cases ii
      · rw [schurAugmentedNodeFin, Fin.append_right, Fin.append_left] at hval''
        exact ((hznode jj) hval''.symm).elim
      · rw [schurAugmentedNodeFin, Fin.append_right, Fin.append_left] at hval''
        exact ((hwnode jj) hval''.symm).elim
    · intro jj hval''
      fin_cases ii <;> fin_cases jj
      · rfl
      · rw [schurAugmentedNodeFin, Fin.append_right, Fin.append_right] at hval''
        exact (hzw hval'').elim
      · rw [schurAugmentedNodeFin, Fin.append_right, Fin.append_right] at hval''
        exact (hzw hval''.symm).elim
      · rfl

lemma schurPairProductFin_augmentedNodeFin_ne_zero_of_injective_pairwise
    {m : Nat} (a : Fin m → Complex) (z w : Complex)
    (hinj : Function.Injective a)
    (hbase : schurPairwiseDenomNonzero a)
    (hznode : ∀ i : Fin m, a i ≠ z)
    (hwnode : ∀ i : Fin m, a i ≠ w)
    (hzden : ∀ i : Fin m, 1 - a i * z ≠ 0)
    (hwden : ∀ i : Fin m, 1 - a i * w ≠ 0)
    (hzw : z ≠ w) (hzwden : 1 - z * w ≠ 0) :
    schurPairProductFin (schurAugmentedNodeFin a z w) ≠ 0 :=
  schurPairProductFin_ne_zero_of_injective_pairwise
    (schurAugmentedNodeFin a z w)
    (schurAugmentedNodeFin_injective a z w hinj hznode hwnode hzw)
    (schurAugmentedNodeFin_pairwiseDenomNonzero a z w hbase hzden hwden hzwden)

lemma schurPfaffianProductFormula_augmented_zero_neg_one_of_even_base
    {m : Nat} (a : Fin (m + 1) → Complex)
    (hhead : a 0 = 1)
    (heven : Even (m + 1))
    (hinj : Function.Injective a)
    (hzero : ∀ i, a i ≠ 0)
    (hneg : ∀ i, a i ≠ -1)
    (hden : schurPairwiseDenomNonzero a) :
    schurPfaffianProductFormula
      (List.ofFn (schurAugmentedNodeFin a 0 (-1))) := by
  let aug : Fin ((m + 1) + 2) → Complex := schurAugmentedNodeFin a 0 (-1)
  have haug_inj : Function.Injective aug := by
    exact schurAugmentedNodeFin_injective a 0 (-1) hinj hzero hneg (by norm_num)
  have haug_den : schurPairwiseDenomNonzero aug := by
    apply schurAugmentedNodeFin_pairwiseDenomNonzero
    · exact hden
    · intro i
      norm_num
    · intro i
      intro h
      apply hneg i
      linear_combination h
    · norm_num
  apply schurPfaffianProductFormula_ofFn_head_one_tail_mem_neg_one (a := aug)
  · simpa [aug, schurAugmentedNodeFin, hhead]
  · rcases heven with ⟨r, hr⟩
    refine ⟨r, ?_⟩
    omega
  · exact List.nodup_ofFn_ofInjective (by
      intro i j hij
      exact Fin.succ_injective (m + 2) (haug_inj hij))
  · refine List.mem_ofFn.mpr ⟨⟨m + 1, by omega⟩, ?_⟩
    change
      schurAugmentedNodeFin a 0 (-1)
        ((⟨m + 1, by omega⟩ : Fin (m + 2)).succ) = -1
    have hs :
        (⟨m + 1, by omega⟩ : Fin (m + 2)).succ =
          Fin.natAdd (m + 1) (1 : Fin 2) := by
      apply Fin.ext
      simp
    rw [hs, schurAugmentedNodeFin, Fin.append_right]
    simp
  · intro x hx hxone
    rcases List.mem_ofFn.mp hx with ⟨i, rfl⟩
    have hzero_aug : aug (0 : Fin ((m + 1) + 2)) = 1 := by
      simpa [aug, schurAugmentedNodeFin, hhead]
    have hidx : i.succ = (0 : Fin ((m + 1) + 2)) := by
      apply haug_inj
      simpa [hzero_aug] using hxone
    exact Fin.succ_ne_zero i hidx
  · intro x hx y hy hxy
    rcases List.mem_ofFn.mp hx with ⟨i, rfl⟩
    rcases List.mem_ofFn.mp hy with ⟨j, rfl⟩
    apply haug_den
    intro hij
    exact hxy (by simp [hij])

@[simp] lemma schurPfaffianList_nil :
    schurPfaffianList [] = 1 := by
  simp [schurPfaffianList]

@[simp] lemma cauchyPfaffianList_nil :
    cauchyPfaffianList [] = 1 := by
  simp [cauchyPfaffianList]

lemma schurPfaffianProductFormula_nil :
    schurPfaffianProductFormula [] := by
  simp [schurPfaffianProductFormula, schurPairProductList]

lemma cauchyPfaffianProductFormula_nil :
    cauchyPfaffianProductFormula [] := by
  simp [cauchyPfaffianProductFormula, cauchyPairProductList]

@[simp] lemma schurPfaffianList_singleton (x : Complex) :
    schurPfaffianList [x] = 0 := by
  simp [schurPfaffianList]

@[simp] lemma cauchyPfaffianList_singleton (x : Complex) :
    cauchyPfaffianList [x] = 0 := by
  simp [cauchyPfaffianList]

@[simp] lemma schurPfaffianList_pair (x y : Complex) :
    schurPfaffianList [x, y] = schurPairProductList [x, y] := by
  simp [schurPfaffianList, schurPairProductList]

@[simp] lemma cauchyPfaffianList_pair (x y : Complex) :
    cauchyPfaffianList [x, y] = cauchyPairProductList [x, y] := by
  simp [cauchyPfaffianList, cauchyPairProductList]

lemma schurPfaffianProductFormula_pair (x y : Complex) :
    schurPfaffianProductFormula [x, y] := by
  simp [schurPfaffianProductFormula]

lemma cauchyPfaffianProductFormula_pair (x y : Complex) :
    cauchyPfaffianProductFormula [x, y] := by
  simp [cauchyPfaffianProductFormula]

lemma schurPfaffianList_ofFn_fin_two (a : Fin 2 → Complex) :
    schurPfaffianList (List.ofFn a) = schurPairProductFin a := by
  simp [schurPfaffianList, schurPairProductFin, schurPairProductList]

lemma cauchyPfaffianList_ofFn_fin_two (a : Fin 2 → Complex) :
    cauchyPfaffianList (List.ofFn a) =
      cauchyPairProductList (List.ofFn a) := by
  simp [cauchyPfaffianList, cauchyPairProductList]

set_option linter.flexible false in
lemma schurPfaffianList_four_eq_pairProductList
    (a b c d : Complex)
    (hab : 1 - a * b ≠ 0) (hac : 1 - a * c ≠ 0)
    (had : 1 - a * d ≠ 0) (hbc : 1 - b * c ≠ 0)
    (hbd : 1 - b * d ≠ 0) (hcd : 1 - c * d ≠ 0) :
    schurPfaffianList [a, b, c, d] =
      schurPairProductList [a, b, c, d] := by
  simp [schurPfaffianList, schurPairProductList, schurScalarKernel, listPfaffian_four]
  have hab_cd : 1 - b * a + b * a * d * c - d * c ≠ 0 := by
    have hprod : (1 - a * b) * (1 - c * d) ≠ 0 := mul_ne_zero hab hcd
    convert hprod using 1
    ring
  field_simp [hab, hac, had, hbc, hbd, hcd, hab_cd]
  have hba : 1 - b * a ≠ 0 := by
    convert hab using 1
    ring
  have hdc : 1 - d * c ≠ 0 := by
    convert hcd using 1
    ring
  field_simp [hba, hdc]
  ring_nf

lemma cauchyPfaffianList_four_eq_pairProductList
    (a b c d : Complex)
    (hab : b + a ≠ 0) (hac : c + a ≠ 0)
    (had : d + a ≠ 0) (hbc : c + b ≠ 0)
    (hbd : d + b ≠ 0) (hcd : d + c ≠ 0) :
    cauchyPfaffianList [a, b, c, d] =
      cauchyPairProductList [a, b, c, d] := by
  simp [cauchyPfaffianList, cauchyPairProductList, cauchySchurKernel,
    listPfaffian_four]
  field_simp [hab, hac, had, hbc, hbd, hcd]
  ring_nf

lemma cauchyPfaffianProductFormula_four
    (a b c d : Complex)
    (hab : b + a ≠ 0) (hac : c + a ≠ 0)
    (had : d + a ≠ 0) (hbc : c + b ≠ 0)
    (hbd : d + b ≠ 0) (hcd : d + c ≠ 0) :
    cauchyPfaffianProductFormula [a, b, c, d] := by
  simpa [cauchyPfaffianProductFormula] using
    cauchyPfaffianList_four_eq_pairProductList a b c d
      hab hac had hbc hbd hcd

lemma cauchyPfaffianProductFormula_ofFn_fin_four
    (a : Fin 4 → Complex)
    (hden : cauchyPairwiseDenomNonzero a) :
    cauchyPfaffianProductFormula (List.ofFn a) := by
  simpa only [List.ofFn_succ, List.ofFn_zero] using
    cauchyPfaffianProductFormula_four (a 0) (a 1) (a 2) (a 3)
      (hden 0 1 (by decide)) (hden 0 2 (by decide))
      (hden 0 3 (by decide)) (hden 1 2 (by decide))
      (hden 1 3 (by decide)) (hden 2 3 (by decide))

lemma cauchyPfaffianProductRecurrence_three
    (a b c d : Complex)
    (hab : b + a ≠ 0) (hac : c + a ≠ 0)
    (had : d + a ≠ 0) (hbc : c + b ≠ 0)
    (hbd : d + b ≠ 0) (hcd : d + c ≠ 0) :
    cauchyPfaffianProductRecurrence a [b, c, d] := by
  unfold cauchyPfaffianProductRecurrence
  simp [cauchyPairProductList, cauchySchurKernel]
  field_simp [hab, hac, had, hbc, hbd, hcd]
  ring_nf

lemma cauchyPfaffianNormalizedRecurrence_three
    (a b c d : Complex)
    (hab : b + a ≠ 0) (hac : c + a ≠ 0)
    (had : d + a ≠ 0) (hbc : c + b ≠ 0)
    (hbd : d + b ≠ 0) (hcd : d + c ≠ 0)
    (hprod : cauchyPairProductList [b, c, d] ≠ 0) :
    cauchyPfaffianNormalizedRecurrence a [b, c, d] :=
  (cauchyPfaffianProductRecurrence_iff_normalized a [b, c, d] hprod).mp
    (cauchyPfaffianProductRecurrence_three a b c d
      hab hac had hbc hbd hcd)

lemma cauchyPairProductList_four
    (a b c d : Complex) :
    cauchyPairProductList [a, b, c, d] =
      cauchySchurKernel a b * cauchySchurKernel a c *
        cauchySchurKernel a d * cauchySchurKernel b c *
        cauchySchurKernel b d * cauchySchurKernel c d := by
  simp [cauchyPairProductList]
  ring

lemma cauchyPfaffianList_six_explicit
    (a b c d e g : Complex) :
    cauchyPfaffianList [a, b, c, d, e, g] =
      cauchySchurKernel a b * cauchySchurKernel c d * cauchySchurKernel e g -
        cauchySchurKernel a b * cauchySchurKernel c e * cauchySchurKernel d g +
        cauchySchurKernel a b * cauchySchurKernel c g * cauchySchurKernel d e -
        cauchySchurKernel a c * cauchySchurKernel b d * cauchySchurKernel e g +
        cauchySchurKernel a c * cauchySchurKernel b e * cauchySchurKernel d g -
        cauchySchurKernel a c * cauchySchurKernel b g * cauchySchurKernel d e +
        cauchySchurKernel a d * cauchySchurKernel b c * cauchySchurKernel e g -
        cauchySchurKernel a d * cauchySchurKernel b e * cauchySchurKernel c g +
        cauchySchurKernel a d * cauchySchurKernel b g * cauchySchurKernel c e -
        cauchySchurKernel a e * cauchySchurKernel b c * cauchySchurKernel d g +
        cauchySchurKernel a e * cauchySchurKernel b d * cauchySchurKernel c g -
        cauchySchurKernel a e * cauchySchurKernel b g * cauchySchurKernel c d +
        cauchySchurKernel a g * cauchySchurKernel b c * cauchySchurKernel d e -
        cauchySchurKernel a g * cauchySchurKernel b d * cauchySchurKernel c e +
        cauchySchurKernel a g * cauchySchurKernel b e * cauchySchurKernel c d := by
  simpa [cauchyPfaffianList] using
    listPfaffian_six_explicit cauchySchurKernel a b c d e g

lemma cauchyPairProductList_six
    (a b c d e g : Complex) :
    cauchyPairProductList [a, b, c, d, e, g] =
      cauchySchurKernel a b * cauchySchurKernel a c * cauchySchurKernel a d *
        cauchySchurKernel a e * cauchySchurKernel a g *
        cauchySchurKernel b c * cauchySchurKernel b d * cauchySchurKernel b e *
        cauchySchurKernel b g *
        cauchySchurKernel c d * cauchySchurKernel c e * cauchySchurKernel c g *
        cauchySchurKernel d e * cauchySchurKernel d g *
        cauchySchurKernel e g := by
  simp [cauchyPairProductList]
  ring

lemma cauchyPfaffianProductFormula_six_iff_explicit
    (a b c d e g : Complex) :
    cauchyPfaffianProductFormula [a, b, c, d, e, g] ↔
      cauchySchurKernel a b * cauchySchurKernel c d * cauchySchurKernel e g -
          cauchySchurKernel a b * cauchySchurKernel c e * cauchySchurKernel d g +
          cauchySchurKernel a b * cauchySchurKernel c g * cauchySchurKernel d e -
          cauchySchurKernel a c * cauchySchurKernel b d * cauchySchurKernel e g +
          cauchySchurKernel a c * cauchySchurKernel b e * cauchySchurKernel d g -
          cauchySchurKernel a c * cauchySchurKernel b g * cauchySchurKernel d e +
          cauchySchurKernel a d * cauchySchurKernel b c * cauchySchurKernel e g -
          cauchySchurKernel a d * cauchySchurKernel b e * cauchySchurKernel c g +
          cauchySchurKernel a d * cauchySchurKernel b g * cauchySchurKernel c e -
          cauchySchurKernel a e * cauchySchurKernel b c * cauchySchurKernel d g +
          cauchySchurKernel a e * cauchySchurKernel b d * cauchySchurKernel c g -
          cauchySchurKernel a e * cauchySchurKernel b g * cauchySchurKernel c d +
          cauchySchurKernel a g * cauchySchurKernel b c * cauchySchurKernel d e -
          cauchySchurKernel a g * cauchySchurKernel b d * cauchySchurKernel c e +
          cauchySchurKernel a g * cauchySchurKernel b e * cauchySchurKernel c d =
        cauchySchurKernel a b * cauchySchurKernel a c * cauchySchurKernel a d *
          cauchySchurKernel a e * cauchySchurKernel a g *
          cauchySchurKernel b c * cauchySchurKernel b d * cauchySchurKernel b e *
          cauchySchurKernel b g *
          cauchySchurKernel c d * cauchySchurKernel c e * cauchySchurKernel c g *
          cauchySchurKernel d e * cauchySchurKernel d g *
          cauchySchurKernel e g := by
  rw [cauchyPfaffianProductFormula, cauchyPfaffianList_six_explicit,
    cauchyPairProductList_six]

lemma cauchyPfaffianList_six_eq_inductive_pairProducts
    (a b c d e g : Complex)
    (hbc : c + b ≠ 0) (hbd : d + b ≠ 0)
    (hbe : e + b ≠ 0) (hbg : g + b ≠ 0)
    (hcd : d + c ≠ 0) (hce : e + c ≠ 0)
    (hcg : g + c ≠ 0) (hde : e + d ≠ 0)
    (hdg : g + d ≠ 0) (heg : g + e ≠ 0) :
    cauchyPfaffianList [a, b, c, d, e, g] =
      cauchySchurKernel a b * cauchyPairProductList [c, d, e, g] -
        cauchySchurKernel a c * cauchyPairProductList [b, d, e, g] +
        cauchySchurKernel a d * cauchyPairProductList [b, c, e, g] -
        cauchySchurKernel a e * cauchyPairProductList [b, c, d, g] +
        cauchySchurKernel a g * cauchyPairProductList [b, c, d, e] := by
  rw [cauchyPfaffianList]
  rw [listPfaffian_six]
  have h_cdeg :
      listPfaffian cauchySchurKernel [c, d, e, g] =
        cauchyPairProductList [c, d, e, g] := by
    simpa [cauchyPfaffianList] using
      cauchyPfaffianList_four_eq_pairProductList c d e g
        hcd hce hcg hde hdg heg
  have h_bdeg :
      listPfaffian cauchySchurKernel [b, d, e, g] =
        cauchyPairProductList [b, d, e, g] := by
    simpa [cauchyPfaffianList] using
      cauchyPfaffianList_four_eq_pairProductList b d e g
        hbd hbe hbg hde hdg heg
  have h_bceg :
      listPfaffian cauchySchurKernel [b, c, e, g] =
        cauchyPairProductList [b, c, e, g] := by
    simpa [cauchyPfaffianList] using
      cauchyPfaffianList_four_eq_pairProductList b c e g
        hbc hbe hbg hce hcg heg
  have h_bcdg :
      listPfaffian cauchySchurKernel [b, c, d, g] =
        cauchyPairProductList [b, c, d, g] := by
    simpa [cauchyPfaffianList] using
      cauchyPfaffianList_four_eq_pairProductList b c d g
        hbc hbd hbg hcd hcg hdg
  have h_bcde :
      listPfaffian cauchySchurKernel [b, c, d, e] =
        cauchyPairProductList [b, c, d, e] := by
    simpa [cauchyPfaffianList] using
      cauchyPfaffianList_four_eq_pairProductList b c d e
        hbc hbd hbe hcd hce hde
  rw [h_cdeg, h_bdeg, h_bceg, h_bcdg, h_bcde]

lemma cauchyPfaffianProductFormula_six_iff_inductive_pairProducts
    (a b c d e g : Complex)
    (hbc : c + b ≠ 0) (hbd : d + b ≠ 0)
    (hbe : e + b ≠ 0) (hbg : g + b ≠ 0)
    (hcd : d + c ≠ 0) (hce : e + c ≠ 0)
    (hcg : g + c ≠ 0) (hde : e + d ≠ 0)
    (hdg : g + d ≠ 0) (heg : g + e ≠ 0) :
    cauchyPfaffianProductFormula [a, b, c, d, e, g] ↔
      cauchySchurKernel a b * cauchyPairProductList [c, d, e, g] -
        cauchySchurKernel a c * cauchyPairProductList [b, d, e, g] +
        cauchySchurKernel a d * cauchyPairProductList [b, c, e, g] -
        cauchySchurKernel a e * cauchyPairProductList [b, c, d, g] +
        cauchySchurKernel a g * cauchyPairProductList [b, c, d, e] =
        cauchyPairProductList [a, b, c, d, e, g] := by
  rw [cauchyPfaffianProductFormula]
  rw [cauchyPfaffianList_six_eq_inductive_pairProducts a b c d e g
    hbc hbd hbe hbg hcd hce hcg hde hdg heg]

set_option maxHeartbeats 1200000 in
-- The six-node Cauchy product identity clears fifteen linear denominators at once.
set_option maxRecDepth 4096 in
lemma cauchyPfaffianProductFormula_six
    (a b c d e g : Complex)
    (hab : b + a ≠ 0) (hac : c + a ≠ 0)
    (had : d + a ≠ 0) (hae : e + a ≠ 0)
    (hag : g + a ≠ 0) (hbc : c + b ≠ 0)
    (hbd : d + b ≠ 0) (hbe : e + b ≠ 0)
    (hbg : g + b ≠ 0) (hcd : d + c ≠ 0)
    (hce : e + c ≠ 0) (hcg : g + c ≠ 0)
    (hde : e + d ≠ 0) (hdg : g + d ≠ 0)
    (heg : g + e ≠ 0) :
    cauchyPfaffianProductFormula [a, b, c, d, e, g] := by
  apply (cauchyPfaffianProductFormula_six_iff_inductive_pairProducts
    a b c d e g hbc hbd hbe hbg hcd hce hcg hde hdg heg).mpr
  rw [cauchyPairProductList_four c d e g,
    cauchyPairProductList_four b d e g,
    cauchyPairProductList_four b c e g,
    cauchyPairProductList_four b c d g,
    cauchyPairProductList_four b c d e,
    cauchyPairProductList_six a b c d e g]
  unfold cauchySchurKernel
  field_simp [hab, hac, had, hae, hag, hbc, hbd, hbe, hbg,
    hcd, hce, hcg, hde, hdg, heg]
  ring_nf

lemma cauchyPfaffianProductRecurrence_five
    (a b c d e g : Complex)
    (hab : b + a ≠ 0) (hac : c + a ≠ 0)
    (had : d + a ≠ 0) (hae : e + a ≠ 0)
    (hag : g + a ≠ 0) (hbc : c + b ≠ 0)
    (hbd : d + b ≠ 0) (hbe : e + b ≠ 0)
    (hbg : g + b ≠ 0) (hcd : d + c ≠ 0)
    (hce : e + c ≠ 0) (hcg : g + c ≠ 0)
    (hde : e + d ≠ 0) (hdg : g + d ≠ 0)
    (heg : g + e ≠ 0) :
    cauchyPfaffianProductRecurrence a [b, c, d, e, g] := by
  have hpf :
      cauchyPfaffianProductFormula [a, b, c, d, e, g] :=
    cauchyPfaffianProductFormula_six a b c d e g
      hab hac had hae hag hbc hbd hbe hbg hcd hce hcg hde hdg heg
  have hrec :=
    (cauchyPfaffianProductFormula_six_iff_inductive_pairProducts
      a b c d e g hbc hbd hbe hbg hcd hce hcg hde hdg heg).mp hpf
  unfold cauchyPfaffianProductRecurrence
  simp
  linear_combination hrec

lemma cauchyPfaffianNormalizedRecurrence_five
    (a b c d e g : Complex)
    (hab : b + a ≠ 0) (hac : c + a ≠ 0)
    (had : d + a ≠ 0) (hae : e + a ≠ 0)
    (hag : g + a ≠ 0) (hbc : c + b ≠ 0)
    (hbd : d + b ≠ 0) (hbe : e + b ≠ 0)
    (hbg : g + b ≠ 0) (hcd : d + c ≠ 0)
    (hce : e + c ≠ 0) (hcg : g + c ≠ 0)
    (hde : e + d ≠ 0) (hdg : g + d ≠ 0)
    (heg : g + e ≠ 0)
    (hprod : cauchyPairProductList [b, c, d, e, g] ≠ 0) :
    cauchyPfaffianNormalizedRecurrence a [b, c, d, e, g] :=
  (cauchyPfaffianProductRecurrence_iff_normalized
    a [b, c, d, e, g] hprod).mp
    (cauchyPfaffianProductRecurrence_five a b c d e g
      hab hac had hae hag hbc hbd hbe hbg hcd hce hcg hde hdg heg)

lemma cauchyPfaffianProductFormula_ofFn_fin_six
    (a : Fin 6 → Complex)
    (hden : cauchyPairwiseDenomNonzero a) :
    cauchyPfaffianProductFormula (List.ofFn a) := by
  simpa only [List.ofFn_succ, List.ofFn_zero] using
    cauchyPfaffianProductFormula_six (a 0) (a 1) (a 2) (a 3) (a 4) (a 5)
      (hden 0 1 (by decide)) (hden 0 2 (by decide))
      (hden 0 3 (by decide)) (hden 0 4 (by decide))
      (hden 0 5 (by decide)) (hden 1 2 (by decide))
      (hden 1 3 (by decide)) (hden 1 4 (by decide))
      (hden 1 5 (by decide)) (hden 2 3 (by decide))
      (hden 2 4 (by decide)) (hden 2 5 (by decide))
      (hden 3 4 (by decide)) (hden 3 5 (by decide))
      (hden 4 5 (by decide))

lemma cauchyPfaffianProductFormula_ofFn_fin_six_iff_inductive_pairProducts
    (a : Fin 6 → Complex)
    (hden : cauchyPairwiseDenomNonzero a) :
    cauchyPfaffianProductFormula (List.ofFn a) ↔
      cauchySchurKernel (a 0) (a 1) *
          cauchyPairProductList [a 2, a 3, a 4, a 5] -
        cauchySchurKernel (a 0) (a 2) *
          cauchyPairProductList [a 1, a 3, a 4, a 5] +
        cauchySchurKernel (a 0) (a 3) *
          cauchyPairProductList [a 1, a 2, a 4, a 5] -
        cauchySchurKernel (a 0) (a 4) *
          cauchyPairProductList [a 1, a 2, a 3, a 5] +
        cauchySchurKernel (a 0) (a 5) *
          cauchyPairProductList [a 1, a 2, a 3, a 4] =
        cauchyPairProductList [a 0, a 1, a 2, a 3, a 4, a 5] := by
  simpa only [List.ofFn_succ, List.ofFn_zero] using
    cauchyPfaffianProductFormula_six_iff_inductive_pairProducts
      (a 0) (a 1) (a 2) (a 3) (a 4) (a 5)
      (hden 1 2 (by decide)) (hden 1 3 (by decide))
      (hden 1 4 (by decide)) (hden 1 5 (by decide))
      (hden 2 3 (by decide)) (hden 2 4 (by decide))
      (hden 2 5 (by decide)) (hden 3 4 (by decide))
      (hden 3 5 (by decide)) (hden 4 5 (by decide))

lemma cauchyPfaffianProductFormula_ofFn_fin_six_of_inductive_pairProducts
    (a : Fin 6 → Complex)
    (hden : cauchyPairwiseDenomNonzero a)
    (hres :
      cauchySchurKernel (a 0) (a 1) *
          cauchyPairProductList [a 2, a 3, a 4, a 5] -
        cauchySchurKernel (a 0) (a 2) *
          cauchyPairProductList [a 1, a 3, a 4, a 5] +
        cauchySchurKernel (a 0) (a 3) *
          cauchyPairProductList [a 1, a 2, a 4, a 5] -
        cauchySchurKernel (a 0) (a 4) *
          cauchyPairProductList [a 1, a 2, a 3, a 5] +
        cauchySchurKernel (a 0) (a 5) *
          cauchyPairProductList [a 1, a 2, a 3, a 4] =
        cauchyPairProductList [a 0, a 1, a 2, a 3, a 4, a 5]) :
    cauchyPfaffianProductFormula (List.ofFn a) :=
  (cauchyPfaffianProductFormula_ofFn_fin_six_iff_inductive_pairProducts
    a hden).mpr hres

lemma schurPfaffianList_six_explicit
    (a b c d e g : Complex) :
    schurPfaffianList [a, b, c, d, e, g] =
      schurScalarKernel a b * schurScalarKernel c d * schurScalarKernel e g -
        schurScalarKernel a b * schurScalarKernel c e * schurScalarKernel d g +
        schurScalarKernel a b * schurScalarKernel c g * schurScalarKernel d e -
        schurScalarKernel a c * schurScalarKernel b d * schurScalarKernel e g +
        schurScalarKernel a c * schurScalarKernel b e * schurScalarKernel d g -
        schurScalarKernel a c * schurScalarKernel b g * schurScalarKernel d e +
        schurScalarKernel a d * schurScalarKernel b c * schurScalarKernel e g -
        schurScalarKernel a d * schurScalarKernel b e * schurScalarKernel c g +
        schurScalarKernel a d * schurScalarKernel b g * schurScalarKernel c e -
        schurScalarKernel a e * schurScalarKernel b c * schurScalarKernel d g +
        schurScalarKernel a e * schurScalarKernel b d * schurScalarKernel c g -
        schurScalarKernel a e * schurScalarKernel b g * schurScalarKernel c d +
        schurScalarKernel a g * schurScalarKernel b c * schurScalarKernel d e -
        schurScalarKernel a g * schurScalarKernel b d * schurScalarKernel c e +
        schurScalarKernel a g * schurScalarKernel b e * schurScalarKernel c d := by
  simpa [schurPfaffianList] using
    listPfaffian_six_explicit schurScalarKernel a b c d e g

lemma schurPairProductList_four
    (a b c d : Complex) :
    schurPairProductList [a, b, c, d] =
      schurScalarKernel a b * schurScalarKernel a c *
        schurScalarKernel a d * schurScalarKernel b c *
        schurScalarKernel b d * schurScalarKernel c d := by
  simp [schurPairProductList]
  ring

lemma schurPairProductList_six
    (a b c d e g : Complex) :
    schurPairProductList [a, b, c, d, e, g] =
      schurScalarKernel a b * schurScalarKernel a c * schurScalarKernel a d *
        schurScalarKernel a e * schurScalarKernel a g *
        schurScalarKernel b c * schurScalarKernel b d * schurScalarKernel b e *
        schurScalarKernel b g *
        schurScalarKernel c d * schurScalarKernel c e * schurScalarKernel c g *
        schurScalarKernel d e * schurScalarKernel d g *
        schurScalarKernel e g := by
  simp [schurPairProductList]
  ring

lemma schurPfaffianList_six_eq_cauchyPfaffianList_cayley
    (a b c d e g : Complex)
    (ha : 1 - a ≠ 0) (hb : 1 - b ≠ 0)
    (hc : 1 - c ≠ 0) (hd : 1 - d ≠ 0)
    (he : 1 - e ≠ 0) (hg : 1 - g ≠ 0)
    (hab : 1 - a * b ≠ 0) (hac : 1 - a * c ≠ 0)
    (had : 1 - a * d ≠ 0) (hae : 1 - a * e ≠ 0)
    (hag : 1 - a * g ≠ 0) (hbc : 1 - b * c ≠ 0)
    (hbd : 1 - b * d ≠ 0) (hbe : 1 - b * e ≠ 0)
    (hbg : 1 - b * g ≠ 0) (hcd : 1 - c * d ≠ 0)
    (hce : 1 - c * e ≠ 0) (hcg : 1 - c * g ≠ 0)
    (hde : 1 - d * e ≠ 0) (hdg : 1 - d * g ≠ 0)
    (heg : 1 - e * g ≠ 0) :
    schurPfaffianList [a, b, c, d, e, g] =
      cauchyPfaffianList
        [schurCayley a, schurCayley b, schurCayley c,
          schurCayley d, schurCayley e, schurCayley g] := by
  rw [schurPfaffianList_six_explicit, cauchyPfaffianList_six_explicit]
  have hab' := schurScalarKernel_eq_cauchySchurKernel_cayley a b ha hb hab
  have hac' := schurScalarKernel_eq_cauchySchurKernel_cayley a c ha hc hac
  have had' := schurScalarKernel_eq_cauchySchurKernel_cayley a d ha hd had
  have hae' := schurScalarKernel_eq_cauchySchurKernel_cayley a e ha he hae
  have hag' := schurScalarKernel_eq_cauchySchurKernel_cayley a g ha hg hag
  have hbc' := schurScalarKernel_eq_cauchySchurKernel_cayley b c hb hc hbc
  have hbd' := schurScalarKernel_eq_cauchySchurKernel_cayley b d hb hd hbd
  have hbe' := schurScalarKernel_eq_cauchySchurKernel_cayley b e hb he hbe
  have hbg' := schurScalarKernel_eq_cauchySchurKernel_cayley b g hb hg hbg
  have hcd' := schurScalarKernel_eq_cauchySchurKernel_cayley c d hc hd hcd
  have hce' := schurScalarKernel_eq_cauchySchurKernel_cayley c e hc he hce
  have hcg' := schurScalarKernel_eq_cauchySchurKernel_cayley c g hc hg hcg
  have hde' := schurScalarKernel_eq_cauchySchurKernel_cayley d e hd he hde
  have hdg' := schurScalarKernel_eq_cauchySchurKernel_cayley d g hd hg hdg
  have heg' := schurScalarKernel_eq_cauchySchurKernel_cayley e g he hg heg
  simp_rw [hab', hac', had', hae', hag', hbc', hbd', hbe', hbg',
    hcd', hce', hcg', hde', hdg', heg']

lemma schurPairProductList_six_eq_cauchyPairProductList_cayley
    (a b c d e g : Complex)
    (ha : 1 - a ≠ 0) (hb : 1 - b ≠ 0)
    (hc : 1 - c ≠ 0) (hd : 1 - d ≠ 0)
    (he : 1 - e ≠ 0) (hg : 1 - g ≠ 0)
    (hab : 1 - a * b ≠ 0) (hac : 1 - a * c ≠ 0)
    (had : 1 - a * d ≠ 0) (hae : 1 - a * e ≠ 0)
    (hag : 1 - a * g ≠ 0) (hbc : 1 - b * c ≠ 0)
    (hbd : 1 - b * d ≠ 0) (hbe : 1 - b * e ≠ 0)
    (hbg : 1 - b * g ≠ 0) (hcd : 1 - c * d ≠ 0)
    (hce : 1 - c * e ≠ 0) (hcg : 1 - c * g ≠ 0)
    (hde : 1 - d * e ≠ 0) (hdg : 1 - d * g ≠ 0)
    (heg : 1 - e * g ≠ 0) :
    schurPairProductList [a, b, c, d, e, g] =
      cauchyPairProductList
        [schurCayley a, schurCayley b, schurCayley c,
          schurCayley d, schurCayley e, schurCayley g] := by
  rw [schurPairProductList_six, cauchyPairProductList_six]
  have hab' := schurScalarKernel_eq_cauchySchurKernel_cayley a b ha hb hab
  have hac' := schurScalarKernel_eq_cauchySchurKernel_cayley a c ha hc hac
  have had' := schurScalarKernel_eq_cauchySchurKernel_cayley a d ha hd had
  have hae' := schurScalarKernel_eq_cauchySchurKernel_cayley a e ha he hae
  have hag' := schurScalarKernel_eq_cauchySchurKernel_cayley a g ha hg hag
  have hbc' := schurScalarKernel_eq_cauchySchurKernel_cayley b c hb hc hbc
  have hbd' := schurScalarKernel_eq_cauchySchurKernel_cayley b d hb hd hbd
  have hbe' := schurScalarKernel_eq_cauchySchurKernel_cayley b e hb he hbe
  have hbg' := schurScalarKernel_eq_cauchySchurKernel_cayley b g hb hg hbg
  have hcd' := schurScalarKernel_eq_cauchySchurKernel_cayley c d hc hd hcd
  have hce' := schurScalarKernel_eq_cauchySchurKernel_cayley c e hc he hce
  have hcg' := schurScalarKernel_eq_cauchySchurKernel_cayley c g hc hg hcg
  have hde' := schurScalarKernel_eq_cauchySchurKernel_cayley d e hd he hde
  have hdg' := schurScalarKernel_eq_cauchySchurKernel_cayley d g hd hg hdg
  have heg' := schurScalarKernel_eq_cauchySchurKernel_cayley e g he hg heg
  simp_rw [hab', hac', had', hae', hag', hbc', hbd', hbe', hbg',
    hcd', hce', hcg', hde', hdg', heg']

lemma schurPfaffianProductFormula_six_of_cauchy_cayley
    (a b c d e g : Complex)
    (ha : 1 - a ≠ 0) (hb : 1 - b ≠ 0)
    (hc : 1 - c ≠ 0) (hd : 1 - d ≠ 0)
    (he : 1 - e ≠ 0) (hg : 1 - g ≠ 0)
    (hab : 1 - a * b ≠ 0) (hac : 1 - a * c ≠ 0)
    (had : 1 - a * d ≠ 0) (hae : 1 - a * e ≠ 0)
    (hag : 1 - a * g ≠ 0) (hbc : 1 - b * c ≠ 0)
    (hbd : 1 - b * d ≠ 0) (hbe : 1 - b * e ≠ 0)
    (hbg : 1 - b * g ≠ 0) (hcd : 1 - c * d ≠ 0)
    (hce : 1 - c * e ≠ 0) (hcg : 1 - c * g ≠ 0)
    (hde : 1 - d * e ≠ 0) (hdg : 1 - d * g ≠ 0)
    (heg : 1 - e * g ≠ 0)
    (hcauchy :
      cauchyPfaffianProductFormula
        [schurCayley a, schurCayley b, schurCayley c,
          schurCayley d, schurCayley e, schurCayley g]) :
    schurPfaffianProductFormula [a, b, c, d, e, g] := by
  unfold schurPfaffianProductFormula cauchyPfaffianProductFormula at *
  rw [schurPfaffianList_six_eq_cauchyPfaffianList_cayley
    a b c d e g ha hb hc hd he hg hab hac had hae hag hbc hbd hbe hbg
    hcd hce hcg hde hdg heg]
  rw [schurPairProductList_six_eq_cauchyPairProductList_cayley
    a b c d e g ha hb hc hd he hg hab hac had hae hag hbc hbd hbe hbg
    hcd hce hcg hde hdg heg]
  exact hcauchy

lemma schurPfaffianProductFormula_ofFn_fin_six_of_cauchy_cayley
    (a : Fin 6 → Complex)
    (hunit : ∀ i, 1 - a i ≠ 0)
    (hden : schurPairwiseDenomNonzero a)
    (hcauchy :
      cauchyPfaffianProductFormula
        (List.ofFn (fun i : Fin 6 => schurCayley (a i)))) :
    schurPfaffianProductFormula (List.ofFn a) := by
  have hcauchy_list :
      cauchyPfaffianProductFormula
        [schurCayley (a 0), schurCayley (a 1), schurCayley (a 2),
          schurCayley (a 3), schurCayley (a 4), schurCayley (a 5)] := by
    simpa only [List.ofFn_succ, List.ofFn_zero] using hcauchy
  simpa only [List.ofFn_succ, List.ofFn_zero] using
    schurPfaffianProductFormula_six_of_cauchy_cayley
      (a 0) (a 1) (a 2) (a 3) (a 4) (a 5)
      (hunit 0) (hunit 1) (hunit 2) (hunit 3) (hunit 4) (hunit 5)
      (hden 0 1 (by decide)) (hden 0 2 (by decide))
      (hden 0 3 (by decide)) (hden 0 4 (by decide))
      (hden 0 5 (by decide)) (hden 1 2 (by decide))
      (hden 1 3 (by decide)) (hden 1 4 (by decide))
      (hden 1 5 (by decide)) (hden 2 3 (by decide))
      (hden 2 4 (by decide)) (hden 2 5 (by decide))
      (hden 3 4 (by decide)) (hden 3 5 (by decide))
      (hden 4 5 (by decide)) hcauchy_list

lemma schurPfaffianProductFormula_ofFn_fin_six
    (a : Fin 6 → Complex)
    (hunit : ∀ i, 1 - a i ≠ 0)
    (hden : schurPairwiseDenomNonzero a) :
    schurPfaffianProductFormula (List.ofFn a) :=
  schurPfaffianProductFormula_ofFn_fin_six_of_cauchy_cayley a hunit hden
    (cauchyPfaffianProductFormula_ofFn_fin_six
      (fun i : Fin 6 => schurCayley (a i))
      (schurCayley_pairwiseDenomNonzero a hunit hden))

lemma schurPfaffianList_six_eq_neg_cauchyPfaffianList_neg_cayley
    (a b c d e g : Complex)
    (ha : a + 1 ≠ 0) (hb : b + 1 ≠ 0)
    (hc : c + 1 ≠ 0) (hd : d + 1 ≠ 0)
    (he : e + 1 ≠ 0) (hg : g + 1 ≠ 0)
    (hab : 1 - a * b ≠ 0) (hac : 1 - a * c ≠ 0)
    (had : 1 - a * d ≠ 0) (hae : 1 - a * e ≠ 0)
    (hag : 1 - a * g ≠ 0) (hbc : 1 - b * c ≠ 0)
    (hbd : 1 - b * d ≠ 0) (hbe : 1 - b * e ≠ 0)
    (hbg : 1 - b * g ≠ 0) (hcd : 1 - c * d ≠ 0)
    (hce : 1 - c * e ≠ 0) (hcg : 1 - c * g ≠ 0)
    (hde : 1 - d * e ≠ 0) (hdg : 1 - d * g ≠ 0)
    (heg : 1 - e * g ≠ 0) :
    schurPfaffianList [a, b, c, d, e, g] =
      -cauchyPfaffianList
        [schurNegCayley a, schurNegCayley b, schurNegCayley c,
          schurNegCayley d, schurNegCayley e, schurNegCayley g] := by
  rw [schurPfaffianList_six_explicit, cauchyPfaffianList_six_explicit]
  have hab' := schurScalarKernel_eq_neg_cauchySchurKernel_neg_cayley a b ha hb hab
  have hac' := schurScalarKernel_eq_neg_cauchySchurKernel_neg_cayley a c ha hc hac
  have had' := schurScalarKernel_eq_neg_cauchySchurKernel_neg_cayley a d ha hd had
  have hae' := schurScalarKernel_eq_neg_cauchySchurKernel_neg_cayley a e ha he hae
  have hag' := schurScalarKernel_eq_neg_cauchySchurKernel_neg_cayley a g ha hg hag
  have hbc' := schurScalarKernel_eq_neg_cauchySchurKernel_neg_cayley b c hb hc hbc
  have hbd' := schurScalarKernel_eq_neg_cauchySchurKernel_neg_cayley b d hb hd hbd
  have hbe' := schurScalarKernel_eq_neg_cauchySchurKernel_neg_cayley b e hb he hbe
  have hbg' := schurScalarKernel_eq_neg_cauchySchurKernel_neg_cayley b g hb hg hbg
  have hcd' := schurScalarKernel_eq_neg_cauchySchurKernel_neg_cayley c d hc hd hcd
  have hce' := schurScalarKernel_eq_neg_cauchySchurKernel_neg_cayley c e hc he hce
  have hcg' := schurScalarKernel_eq_neg_cauchySchurKernel_neg_cayley c g hc hg hcg
  have hde' := schurScalarKernel_eq_neg_cauchySchurKernel_neg_cayley d e hd he hde
  have hdg' := schurScalarKernel_eq_neg_cauchySchurKernel_neg_cayley d g hd hg hdg
  have heg' := schurScalarKernel_eq_neg_cauchySchurKernel_neg_cayley e g he hg heg
  simp_rw [hab', hac', had', hae', hag', hbc', hbd', hbe', hbg',
    hcd', hce', hcg', hde', hdg', heg']
  ring

lemma schurPairProductList_six_eq_neg_cauchyPairProductList_neg_cayley
    (a b c d e g : Complex)
    (ha : a + 1 ≠ 0) (hb : b + 1 ≠ 0)
    (hc : c + 1 ≠ 0) (hd : d + 1 ≠ 0)
    (he : e + 1 ≠ 0) (hg : g + 1 ≠ 0)
    (hab : 1 - a * b ≠ 0) (hac : 1 - a * c ≠ 0)
    (had : 1 - a * d ≠ 0) (hae : 1 - a * e ≠ 0)
    (hag : 1 - a * g ≠ 0) (hbc : 1 - b * c ≠ 0)
    (hbd : 1 - b * d ≠ 0) (hbe : 1 - b * e ≠ 0)
    (hbg : 1 - b * g ≠ 0) (hcd : 1 - c * d ≠ 0)
    (hce : 1 - c * e ≠ 0) (hcg : 1 - c * g ≠ 0)
    (hde : 1 - d * e ≠ 0) (hdg : 1 - d * g ≠ 0)
    (heg : 1 - e * g ≠ 0) :
    schurPairProductList [a, b, c, d, e, g] =
      -cauchyPairProductList
        [schurNegCayley a, schurNegCayley b, schurNegCayley c,
          schurNegCayley d, schurNegCayley e, schurNegCayley g] := by
  rw [schurPairProductList_six, cauchyPairProductList_six]
  have hab' := schurScalarKernel_eq_neg_cauchySchurKernel_neg_cayley a b ha hb hab
  have hac' := schurScalarKernel_eq_neg_cauchySchurKernel_neg_cayley a c ha hc hac
  have had' := schurScalarKernel_eq_neg_cauchySchurKernel_neg_cayley a d ha hd had
  have hae' := schurScalarKernel_eq_neg_cauchySchurKernel_neg_cayley a e ha he hae
  have hag' := schurScalarKernel_eq_neg_cauchySchurKernel_neg_cayley a g ha hg hag
  have hbc' := schurScalarKernel_eq_neg_cauchySchurKernel_neg_cayley b c hb hc hbc
  have hbd' := schurScalarKernel_eq_neg_cauchySchurKernel_neg_cayley b d hb hd hbd
  have hbe' := schurScalarKernel_eq_neg_cauchySchurKernel_neg_cayley b e hb he hbe
  have hbg' := schurScalarKernel_eq_neg_cauchySchurKernel_neg_cayley b g hb hg hbg
  have hcd' := schurScalarKernel_eq_neg_cauchySchurKernel_neg_cayley c d hc hd hcd
  have hce' := schurScalarKernel_eq_neg_cauchySchurKernel_neg_cayley c e hc he hce
  have hcg' := schurScalarKernel_eq_neg_cauchySchurKernel_neg_cayley c g hc hg hcg
  have hde' := schurScalarKernel_eq_neg_cauchySchurKernel_neg_cayley d e hd he hde
  have hdg' := schurScalarKernel_eq_neg_cauchySchurKernel_neg_cayley d g hd hg hdg
  have heg' := schurScalarKernel_eq_neg_cauchySchurKernel_neg_cayley e g he hg heg
  simp_rw [hab', hac', had', hae', hag', hbc', hbd', hbe', hbg',
    hcd', hce', hcg', hde', hdg', heg']
  ring

lemma schurPfaffianProductFormula_six_of_neg_cayley
    (a b c d e g : Complex)
    (ha : a + 1 ≠ 0) (hb : b + 1 ≠ 0)
    (hc : c + 1 ≠ 0) (hd : d + 1 ≠ 0)
    (he : e + 1 ≠ 0) (hg : g + 1 ≠ 0)
    (hab : 1 - a * b ≠ 0) (hac : 1 - a * c ≠ 0)
    (had : 1 - a * d ≠ 0) (hae : 1 - a * e ≠ 0)
    (hag : 1 - a * g ≠ 0) (hbc : 1 - b * c ≠ 0)
    (hbd : 1 - b * d ≠ 0) (hbe : 1 - b * e ≠ 0)
    (hbg : 1 - b * g ≠ 0) (hcd : 1 - c * d ≠ 0)
    (hce : 1 - c * e ≠ 0) (hcg : 1 - c * g ≠ 0)
    (hde : 1 - d * e ≠ 0) (hdg : 1 - d * g ≠ 0)
    (heg : 1 - e * g ≠ 0)
    (hcauchy :
      cauchyPfaffianProductFormula
        [schurNegCayley a, schurNegCayley b, schurNegCayley c,
          schurNegCayley d, schurNegCayley e, schurNegCayley g]) :
    schurPfaffianProductFormula [a, b, c, d, e, g] := by
  unfold schurPfaffianProductFormula cauchyPfaffianProductFormula at *
  rw [schurPfaffianList_six_eq_neg_cauchyPfaffianList_neg_cayley
    a b c d e g ha hb hc hd he hg hab hac had hae hag hbc hbd hbe hbg
    hcd hce hcg hde hdg heg]
  rw [schurPairProductList_six_eq_neg_cauchyPairProductList_neg_cayley
    a b c d e g ha hb hc hd he hg hab hac had hae hag hbc hbd hbe hbg
    hcd hce hcg hde hdg heg]
  exact congrArg Neg.neg hcauchy

lemma schurPfaffianProductFormula_ofFn_fin_six_of_neg_cayley
    (a : Fin 6 → Complex)
    (hunit : ∀ i, a i + 1 ≠ 0)
    (hden : schurPairwiseDenomNonzero a)
    (hcauchy :
      cauchyPfaffianProductFormula
        (List.ofFn (fun i : Fin 6 => schurNegCayley (a i)))) :
    schurPfaffianProductFormula (List.ofFn a) := by
  have hcauchy_list :
      cauchyPfaffianProductFormula
        [schurNegCayley (a 0), schurNegCayley (a 1), schurNegCayley (a 2),
          schurNegCayley (a 3), schurNegCayley (a 4), schurNegCayley (a 5)] := by
    simpa only [List.ofFn_succ, List.ofFn_zero] using hcauchy
  simpa only [List.ofFn_succ, List.ofFn_zero] using
    schurPfaffianProductFormula_six_of_neg_cayley
      (a 0) (a 1) (a 2) (a 3) (a 4) (a 5)
      (hunit 0) (hunit 1) (hunit 2) (hunit 3) (hunit 4) (hunit 5)
      (hden 0 1 (by decide)) (hden 0 2 (by decide))
      (hden 0 3 (by decide)) (hden 0 4 (by decide))
      (hden 0 5 (by decide)) (hden 1 2 (by decide))
      (hden 1 3 (by decide)) (hden 1 4 (by decide))
      (hden 1 5 (by decide)) (hden 2 3 (by decide))
      (hden 2 4 (by decide)) (hden 2 5 (by decide))
      (hden 3 4 (by decide)) (hden 3 5 (by decide))
      (hden 4 5 (by decide)) hcauchy_list

lemma schurPfaffianProductFormula_ofFn_fin_six_of_one_add_ne_zero
    (a : Fin 6 → Complex)
    (hunit : ∀ i, a i + 1 ≠ 0)
    (hden : schurPairwiseDenomNonzero a) :
    schurPfaffianProductFormula (List.ofFn a) :=
  schurPfaffianProductFormula_ofFn_fin_six_of_neg_cayley a hunit hden
    (cauchyPfaffianProductFormula_ofFn_fin_six
      (fun i : Fin 6 => schurNegCayley (a i))
      (schurNegCayley_pairwiseDenomNonzero a hunit hden))

lemma schurPfaffianProductFormula_six_iff_explicit
    (a b c d e g : Complex) :
    schurPfaffianProductFormula [a, b, c, d, e, g] ↔
      schurScalarKernel a b * schurScalarKernel c d * schurScalarKernel e g -
          schurScalarKernel a b * schurScalarKernel c e * schurScalarKernel d g +
          schurScalarKernel a b * schurScalarKernel c g * schurScalarKernel d e -
          schurScalarKernel a c * schurScalarKernel b d * schurScalarKernel e g +
          schurScalarKernel a c * schurScalarKernel b e * schurScalarKernel d g -
          schurScalarKernel a c * schurScalarKernel b g * schurScalarKernel d e +
          schurScalarKernel a d * schurScalarKernel b c * schurScalarKernel e g -
          schurScalarKernel a d * schurScalarKernel b e * schurScalarKernel c g +
          schurScalarKernel a d * schurScalarKernel b g * schurScalarKernel c e -
          schurScalarKernel a e * schurScalarKernel b c * schurScalarKernel d g +
          schurScalarKernel a e * schurScalarKernel b d * schurScalarKernel c g -
          schurScalarKernel a e * schurScalarKernel b g * schurScalarKernel c d +
          schurScalarKernel a g * schurScalarKernel b c * schurScalarKernel d e -
          schurScalarKernel a g * schurScalarKernel b d * schurScalarKernel c e +
          schurScalarKernel a g * schurScalarKernel b e * schurScalarKernel c d =
        schurScalarKernel a b * schurScalarKernel a c * schurScalarKernel a d *
          schurScalarKernel a e * schurScalarKernel a g *
          schurScalarKernel b c * schurScalarKernel b d * schurScalarKernel b e *
          schurScalarKernel b g *
          schurScalarKernel c d * schurScalarKernel c e * schurScalarKernel c g *
          schurScalarKernel d e * schurScalarKernel d g *
          schurScalarKernel e g := by
  rw [schurPfaffianProductFormula, schurPfaffianList_six_explicit,
    schurPairProductList_six]

lemma schurPfaffianProductFormula_six_of_explicit
    (a b c d e g : Complex)
    (h :
      schurScalarKernel a b * schurScalarKernel c d * schurScalarKernel e g -
          schurScalarKernel a b * schurScalarKernel c e * schurScalarKernel d g +
          schurScalarKernel a b * schurScalarKernel c g * schurScalarKernel d e -
          schurScalarKernel a c * schurScalarKernel b d * schurScalarKernel e g +
          schurScalarKernel a c * schurScalarKernel b e * schurScalarKernel d g -
          schurScalarKernel a c * schurScalarKernel b g * schurScalarKernel d e +
          schurScalarKernel a d * schurScalarKernel b c * schurScalarKernel e g -
          schurScalarKernel a d * schurScalarKernel b e * schurScalarKernel c g +
          schurScalarKernel a d * schurScalarKernel b g * schurScalarKernel c e -
          schurScalarKernel a e * schurScalarKernel b c * schurScalarKernel d g +
          schurScalarKernel a e * schurScalarKernel b d * schurScalarKernel c g -
          schurScalarKernel a e * schurScalarKernel b g * schurScalarKernel c d +
          schurScalarKernel a g * schurScalarKernel b c * schurScalarKernel d e -
          schurScalarKernel a g * schurScalarKernel b d * schurScalarKernel c e +
          schurScalarKernel a g * schurScalarKernel b e * schurScalarKernel c d =
        schurScalarKernel a b * schurScalarKernel a c * schurScalarKernel a d *
          schurScalarKernel a e * schurScalarKernel a g *
          schurScalarKernel b c * schurScalarKernel b d * schurScalarKernel b e *
          schurScalarKernel b g *
          schurScalarKernel c d * schurScalarKernel c e * schurScalarKernel c g *
        schurScalarKernel d e * schurScalarKernel d g *
        schurScalarKernel e g) :
    schurPfaffianProductFormula [a, b, c, d, e, g] :=
  (schurPfaffianProductFormula_six_iff_explicit a b c d e g).mpr h

lemma schurPfaffianList_six_eq_inductive_pairProducts
    (a b c d e g : Complex)
    (hbc : 1 - b * c ≠ 0) (hbd : 1 - b * d ≠ 0)
    (hbe : 1 - b * e ≠ 0) (hbg : 1 - b * g ≠ 0)
    (hcd : 1 - c * d ≠ 0) (hce : 1 - c * e ≠ 0)
    (hcg : 1 - c * g ≠ 0) (hde : 1 - d * e ≠ 0)
    (hdg : 1 - d * g ≠ 0) (heg : 1 - e * g ≠ 0) :
    schurPfaffianList [a, b, c, d, e, g] =
      schurScalarKernel a b * schurPairProductList [c, d, e, g] -
        schurScalarKernel a c * schurPairProductList [b, d, e, g] +
        schurScalarKernel a d * schurPairProductList [b, c, e, g] -
        schurScalarKernel a e * schurPairProductList [b, c, d, g] +
        schurScalarKernel a g * schurPairProductList [b, c, d, e] := by
  rw [schurPfaffianList]
  rw [listPfaffian_six]
  have h_cdeg :
      listPfaffian schurScalarKernel [c, d, e, g] =
        schurPairProductList [c, d, e, g] := by
    simpa [schurPfaffianList] using
      schurPfaffianList_four_eq_pairProductList c d e g
        hcd hce hcg hde hdg heg
  have h_bdeg :
      listPfaffian schurScalarKernel [b, d, e, g] =
        schurPairProductList [b, d, e, g] := by
    simpa [schurPfaffianList] using
      schurPfaffianList_four_eq_pairProductList b d e g
        hbd hbe hbg hde hdg heg
  have h_bceg :
      listPfaffian schurScalarKernel [b, c, e, g] =
        schurPairProductList [b, c, e, g] := by
    simpa [schurPfaffianList] using
      schurPfaffianList_four_eq_pairProductList b c e g
        hbc hbe hbg hce hcg heg
  have h_bcdg :
      listPfaffian schurScalarKernel [b, c, d, g] =
        schurPairProductList [b, c, d, g] := by
    simpa [schurPfaffianList] using
      schurPfaffianList_four_eq_pairProductList b c d g
        hbc hbd hbg hcd hcg hdg
  have h_bcde :
      listPfaffian schurScalarKernel [b, c, d, e] =
        schurPairProductList [b, c, d, e] := by
    simpa [schurPfaffianList] using
      schurPfaffianList_four_eq_pairProductList b c d e
        hbc hbd hbe hcd hce hde
  rw [h_cdeg, h_bdeg, h_bceg, h_bcdg, h_bcde]

lemma schurPfaffianProductFormula_six_iff_inductive_pairProducts
    (a b c d e g : Complex)
    (hbc : 1 - b * c ≠ 0) (hbd : 1 - b * d ≠ 0)
    (hbe : 1 - b * e ≠ 0) (hbg : 1 - b * g ≠ 0)
    (hcd : 1 - c * d ≠ 0) (hce : 1 - c * e ≠ 0)
    (hcg : 1 - c * g ≠ 0) (hde : 1 - d * e ≠ 0)
    (hdg : 1 - d * g ≠ 0) (heg : 1 - e * g ≠ 0) :
    schurPfaffianProductFormula [a, b, c, d, e, g] ↔
      schurScalarKernel a b * schurPairProductList [c, d, e, g] -
        schurScalarKernel a c * schurPairProductList [b, d, e, g] +
        schurScalarKernel a d * schurPairProductList [b, c, e, g] -
        schurScalarKernel a e * schurPairProductList [b, c, d, g] +
        schurScalarKernel a g * schurPairProductList [b, c, d, e] =
        schurPairProductList [a, b, c, d, e, g] := by
  rw [schurPfaffianProductFormula]
  rw [schurPfaffianList_six_eq_inductive_pairProducts a b c d e g
    hbc hbd hbe hbg hcd hce hcg hde hdg heg]

lemma schurPfaffianList_ofFn_fin_six_explicit
    (a : Fin 6 → Complex) :
    schurPfaffianList (List.ofFn a) =
      schurScalarKernel (a 0) (a 1) * schurScalarKernel (a 2) (a 3) *
          schurScalarKernel (a 4) (a 5) -
        schurScalarKernel (a 0) (a 1) * schurScalarKernel (a 2) (a 4) *
          schurScalarKernel (a 3) (a 5) +
        schurScalarKernel (a 0) (a 1) * schurScalarKernel (a 2) (a 5) *
          schurScalarKernel (a 3) (a 4) -
        schurScalarKernel (a 0) (a 2) * schurScalarKernel (a 1) (a 3) *
          schurScalarKernel (a 4) (a 5) +
        schurScalarKernel (a 0) (a 2) * schurScalarKernel (a 1) (a 4) *
          schurScalarKernel (a 3) (a 5) -
        schurScalarKernel (a 0) (a 2) * schurScalarKernel (a 1) (a 5) *
          schurScalarKernel (a 3) (a 4) +
        schurScalarKernel (a 0) (a 3) * schurScalarKernel (a 1) (a 2) *
          schurScalarKernel (a 4) (a 5) -
        schurScalarKernel (a 0) (a 3) * schurScalarKernel (a 1) (a 4) *
          schurScalarKernel (a 2) (a 5) +
        schurScalarKernel (a 0) (a 3) * schurScalarKernel (a 1) (a 5) *
          schurScalarKernel (a 2) (a 4) -
        schurScalarKernel (a 0) (a 4) * schurScalarKernel (a 1) (a 2) *
          schurScalarKernel (a 3) (a 5) +
        schurScalarKernel (a 0) (a 4) * schurScalarKernel (a 1) (a 3) *
          schurScalarKernel (a 2) (a 5) -
        schurScalarKernel (a 0) (a 4) * schurScalarKernel (a 1) (a 5) *
          schurScalarKernel (a 2) (a 3) +
        schurScalarKernel (a 0) (a 5) * schurScalarKernel (a 1) (a 2) *
          schurScalarKernel (a 3) (a 4) -
        schurScalarKernel (a 0) (a 5) * schurScalarKernel (a 1) (a 3) *
          schurScalarKernel (a 2) (a 4) +
        schurScalarKernel (a 0) (a 5) * schurScalarKernel (a 1) (a 4) *
          schurScalarKernel (a 2) (a 3) := by
  simpa only [List.ofFn_succ, List.ofFn_zero] using
    schurPfaffianList_six_explicit (a 0) (a 1) (a 2) (a 3) (a 4) (a 5)

lemma schurPairProductFin_six
    (a : Fin 6 → Complex) :
    schurPairProductFin a =
      schurScalarKernel (a 0) (a 1) * schurScalarKernel (a 0) (a 2) *
        schurScalarKernel (a 0) (a 3) * schurScalarKernel (a 0) (a 4) *
        schurScalarKernel (a 0) (a 5) * schurScalarKernel (a 1) (a 2) *
        schurScalarKernel (a 1) (a 3) * schurScalarKernel (a 1) (a 4) *
        schurScalarKernel (a 1) (a 5) * schurScalarKernel (a 2) (a 3) *
        schurScalarKernel (a 2) (a 4) * schurScalarKernel (a 2) (a 5) *
        schurScalarKernel (a 3) (a 4) * schurScalarKernel (a 3) (a 5) *
        schurScalarKernel (a 4) (a 5) := by
  unfold schurPairProductFin
  simpa only [List.ofFn_succ, List.ofFn_zero] using
    schurPairProductList_six (a 0) (a 1) (a 2) (a 3) (a 4) (a 5)

lemma schurPfaffianProductFormula_ofFn_fin_six_iff_explicit
    (a : Fin 6 → Complex) :
    schurPfaffianProductFormula (List.ofFn a) ↔
      schurScalarKernel (a 0) (a 1) * schurScalarKernel (a 2) (a 3) *
          schurScalarKernel (a 4) (a 5) -
        schurScalarKernel (a 0) (a 1) * schurScalarKernel (a 2) (a 4) *
          schurScalarKernel (a 3) (a 5) +
        schurScalarKernel (a 0) (a 1) * schurScalarKernel (a 2) (a 5) *
          schurScalarKernel (a 3) (a 4) -
        schurScalarKernel (a 0) (a 2) * schurScalarKernel (a 1) (a 3) *
          schurScalarKernel (a 4) (a 5) +
        schurScalarKernel (a 0) (a 2) * schurScalarKernel (a 1) (a 4) *
          schurScalarKernel (a 3) (a 5) -
        schurScalarKernel (a 0) (a 2) * schurScalarKernel (a 1) (a 5) *
          schurScalarKernel (a 3) (a 4) +
        schurScalarKernel (a 0) (a 3) * schurScalarKernel (a 1) (a 2) *
          schurScalarKernel (a 4) (a 5) -
        schurScalarKernel (a 0) (a 3) * schurScalarKernel (a 1) (a 4) *
          schurScalarKernel (a 2) (a 5) +
        schurScalarKernel (a 0) (a 3) * schurScalarKernel (a 1) (a 5) *
          schurScalarKernel (a 2) (a 4) -
        schurScalarKernel (a 0) (a 4) * schurScalarKernel (a 1) (a 2) *
          schurScalarKernel (a 3) (a 5) +
        schurScalarKernel (a 0) (a 4) * schurScalarKernel (a 1) (a 3) *
          schurScalarKernel (a 2) (a 5) -
        schurScalarKernel (a 0) (a 4) * schurScalarKernel (a 1) (a 5) *
          schurScalarKernel (a 2) (a 3) +
        schurScalarKernel (a 0) (a 5) * schurScalarKernel (a 1) (a 2) *
          schurScalarKernel (a 3) (a 4) -
        schurScalarKernel (a 0) (a 5) * schurScalarKernel (a 1) (a 3) *
          schurScalarKernel (a 2) (a 4) +
        schurScalarKernel (a 0) (a 5) * schurScalarKernel (a 1) (a 4) *
          schurScalarKernel (a 2) (a 3) =
      schurScalarKernel (a 0) (a 1) * schurScalarKernel (a 0) (a 2) *
        schurScalarKernel (a 0) (a 3) * schurScalarKernel (a 0) (a 4) *
        schurScalarKernel (a 0) (a 5) * schurScalarKernel (a 1) (a 2) *
        schurScalarKernel (a 1) (a 3) * schurScalarKernel (a 1) (a 4) *
        schurScalarKernel (a 1) (a 5) * schurScalarKernel (a 2) (a 3) *
        schurScalarKernel (a 2) (a 4) * schurScalarKernel (a 2) (a 5) *
        schurScalarKernel (a 3) (a 4) * schurScalarKernel (a 3) (a 5) *
        schurScalarKernel (a 4) (a 5) := by
  simpa only [List.ofFn_succ, List.ofFn_zero] using
    schurPfaffianProductFormula_six_iff_explicit
      (a 0) (a 1) (a 2) (a 3) (a 4) (a 5)

lemma schurPfaffianProductFormula_ofFn_fin_six_iff_inductive_pairProducts
    (a : Fin 6 → Complex)
    (hden : schurPairwiseDenomNonzero a) :
    schurPfaffianProductFormula (List.ofFn a) ↔
      schurScalarKernel (a 0) (a 1) *
          schurPairProductList [a 2, a 3, a 4, a 5] -
        schurScalarKernel (a 0) (a 2) *
          schurPairProductList [a 1, a 3, a 4, a 5] +
        schurScalarKernel (a 0) (a 3) *
          schurPairProductList [a 1, a 2, a 4, a 5] -
        schurScalarKernel (a 0) (a 4) *
          schurPairProductList [a 1, a 2, a 3, a 5] +
        schurScalarKernel (a 0) (a 5) *
          schurPairProductList [a 1, a 2, a 3, a 4] =
        schurPairProductList [a 0, a 1, a 2, a 3, a 4, a 5] := by
  simpa only [List.ofFn_succ, List.ofFn_zero] using
    schurPfaffianProductFormula_six_iff_inductive_pairProducts
      (a 0) (a 1) (a 2) (a 3) (a 4) (a 5)
      (hden 1 2 (by decide)) (hden 1 3 (by decide))
      (hden 1 4 (by decide)) (hden 1 5 (by decide))
      (hden 2 3 (by decide)) (hden 2 4 (by decide))
      (hden 2 5 (by decide)) (hden 3 4 (by decide))
      (hden 3 5 (by decide)) (hden 4 5 (by decide))

lemma schurPfaffianProductFormula_ofFn_fin_six_of_inductive_pairProducts
    (a : Fin 6 → Complex)
    (hden : schurPairwiseDenomNonzero a)
    (hres :
      schurScalarKernel (a 0) (a 1) *
          schurPairProductList [a 2, a 3, a 4, a 5] -
        schurScalarKernel (a 0) (a 2) *
          schurPairProductList [a 1, a 3, a 4, a 5] +
        schurScalarKernel (a 0) (a 3) *
          schurPairProductList [a 1, a 2, a 4, a 5] -
        schurScalarKernel (a 0) (a 4) *
          schurPairProductList [a 1, a 2, a 3, a 5] +
        schurScalarKernel (a 0) (a 5) *
          schurPairProductList [a 1, a 2, a 3, a 4] =
        schurPairProductList [a 0, a 1, a 2, a 3, a 4, a 5]) :
    schurPfaffianProductFormula (List.ofFn a) :=
  (schurPfaffianProductFormula_ofFn_fin_six_iff_inductive_pairProducts
    a hden).mpr hres

lemma schurPfaffianProductFormula_four
    (a b c d : Complex)
    (hab : 1 - a * b ≠ 0) (hac : 1 - a * c ≠ 0)
    (had : 1 - a * d ≠ 0) (hbc : 1 - b * c ≠ 0)
    (hbd : 1 - b * d ≠ 0) (hcd : 1 - c * d ≠ 0) :
    schurPfaffianProductFormula [a, b, c, d] := by
  simpa [schurPfaffianProductFormula] using
    schurPfaffianList_four_eq_pairProductList a b c d
      hab hac had hbc hbd hcd

lemma schurPfaffianList_ofFn_fin_four_eq_pairProductFin
    (a : Fin 4 → Complex)
    (h01 : 1 - a 0 * a 1 ≠ 0) (h02 : 1 - a 0 * a 2 ≠ 0)
    (h03 : 1 - a 0 * a 3 ≠ 0) (h12 : 1 - a 1 * a 2 ≠ 0)
    (h13 : 1 - a 1 * a 3 ≠ 0) (h23 : 1 - a 2 * a 3 ≠ 0) :
    schurPfaffianList (List.ofFn a) = schurPairProductFin a := by
  unfold schurPairProductFin
  simp only [List.ofFn]
  exact schurPfaffianList_four_eq_pairProductList (a 0) (a 1) (a 2) (a 3)
    h01 h02 h03 h12 h13 h23

lemma schurPfaffianProductFormula_ofFn_fin_four
    (a : Fin 4 → Complex)
    (h01 : 1 - a 0 * a 1 ≠ 0) (h02 : 1 - a 0 * a 2 ≠ 0)
    (h03 : 1 - a 0 * a 3 ≠ 0) (h12 : 1 - a 1 * a 2 ≠ 0)
    (h13 : 1 - a 1 * a 3 ≠ 0) (h23 : 1 - a 2 * a 3 ≠ 0) :
    schurPfaffianProductFormula (List.ofFn a) := by
  simpa [schurPfaffianProductFormula, schurPairProductFin] using
    schurPfaffianList_ofFn_fin_four_eq_pairProductFin a
      h01 h02 h03 h12 h13 h23

def schurProductDetFormula {m : Nat} (a : Fin m → Complex) : Prop :=
  Matrix.det
      ((fun i j => schurKernel a i j) :
        Matrix (Fin m) (Fin m) Complex) =
    schurPairProductFin a ^ 2

def cauchyProductDetFormula {m : Nat} (u : Fin m → Complex) : Prop :=
  Matrix.det
      ((fun i j => cauchySchurKernel (u i) (u j)) :
        Matrix (Fin m) (Fin m) Complex) =
    cauchyPairProductFin u ^ 2

def schurPfaffianSquareDetFormula {m : Nat} (a : Fin m → Complex) : Prop :=
  Matrix.det
      ((fun i j => schurKernel a i j) :
        Matrix (Fin m) (Fin m) Complex) =
    schurPfaffianList (List.ofFn a) ^ 2

def cauchyPfaffianSquareDetFormula {m : Nat} (u : Fin m → Complex) : Prop :=
  Matrix.det
      ((fun i j => cauchySchurKernel (u i) (u j)) :
        Matrix (Fin m) (Fin m) Complex) =
    cauchyPfaffianList (List.ofFn u) ^ 2

lemma schurProductDetFormula_of_pfaffianSquare
    {m : Nat} (a : Fin m → Complex)
    (hdet : schurPfaffianSquareDetFormula a)
    (hpf : schurPfaffianProductFormula (List.ofFn a)) :
    schurProductDetFormula a := by
  unfold schurProductDetFormula schurPfaffianSquareDetFormula
    schurPfaffianProductFormula schurPairProductFin at *
  rw [hdet, hpf]

lemma cauchyProductDetFormula_of_pfaffianSquare
    {m : Nat} (u : Fin m → Complex)
    (hdet : cauchyPfaffianSquareDetFormula u)
    (hpf : cauchyPfaffianProductFormula (List.ofFn u)) :
    cauchyProductDetFormula u := by
  unfold cauchyProductDetFormula cauchyPfaffianSquareDetFormula
    cauchyPfaffianProductFormula cauchyPairProductFin at *
  rw [hdet, hpf]

lemma schurPfaffianSquareDetFormula_of_productDet
    {m : Nat} (a : Fin m → Complex)
    (hdet : schurProductDetFormula a)
    (hpf : schurPfaffianProductFormula (List.ofFn a)) :
    schurPfaffianSquareDetFormula a := by
  unfold schurProductDetFormula schurPfaffianSquareDetFormula
    schurPfaffianProductFormula schurPairProductFin at *
  rw [hdet, hpf]

lemma cauchyPfaffianSquareDetFormula_of_productDet
    {m : Nat} (u : Fin m → Complex)
    (hdet : cauchyProductDetFormula u)
    (hpf : cauchyPfaffianProductFormula (List.ofFn u)) :
    cauchyPfaffianSquareDetFormula u := by
  unfold cauchyProductDetFormula cauchyPfaffianSquareDetFormula
    cauchyPfaffianProductFormula cauchyPairProductFin at *
  rw [hdet, hpf]

lemma cauchyProductDetFormula_fin_zero (u : Fin 0 → Complex) :
    cauchyProductDetFormula u := by
  simp [cauchyProductDetFormula, cauchyPairProductFin, cauchyPairProductList]

lemma cauchyProductDetFormula_fin_two (u : Fin 2 → Complex) :
    cauchyProductDetFormula u := by
  simp [cauchyProductDetFormula, cauchyPairProductFin, cauchyPairProductList,
    cauchySchurKernel, Matrix.det_fin_two]
  ring

lemma cauchyPfaffianSquareDetFormula_fin_zero (u : Fin 0 → Complex) :
    cauchyPfaffianSquareDetFormula u :=
  cauchyPfaffianSquareDetFormula_of_productDet u
    (cauchyProductDetFormula_fin_zero u)
    (by simpa using cauchyPfaffianProductFormula_nil)

lemma cauchyPfaffianSquareDetFormula_fin_two (u : Fin 2 → Complex) :
    cauchyPfaffianSquareDetFormula u :=
  cauchyPfaffianSquareDetFormula_of_productDet u
    (cauchyProductDetFormula_fin_two u)
    (by
      unfold cauchyPfaffianProductFormula
      exact cauchyPfaffianList_ofFn_fin_two u)

lemma cauchyKernel_fin_four_eq_skewFourByFour (u : Fin 4 → Complex) :
    ((fun i j => cauchySchurKernel (u i) (u j)) :
        Matrix (Fin 4) (Fin 4) Complex) =
      skewFourByFour
        (cauchySchurKernel (u 0) (u 1)) (cauchySchurKernel (u 0) (u 2))
        (cauchySchurKernel (u 0) (u 3)) (cauchySchurKernel (u 1) (u 2))
        (cauchySchurKernel (u 1) (u 3)) (cauchySchurKernel (u 2) (u 3)) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [skewFourByFour, cauchySchurKernel]
  all_goals ring_nf

lemma cauchyPfaffianList_ofFn_fin_four_eq_skewFourPfaffian
    (u : Fin 4 → Complex) :
    cauchyPfaffianList (List.ofFn u) =
      skewFourPfaffian
        (cauchySchurKernel (u 0) (u 1)) (cauchySchurKernel (u 0) (u 2))
        (cauchySchurKernel (u 0) (u 3)) (cauchySchurKernel (u 1) (u 2))
        (cauchySchurKernel (u 1) (u 3)) (cauchySchurKernel (u 2) (u 3)) := by
  simpa only [List.ofFn_succ, List.ofFn_zero, skewFourPfaffian] using
    (show
      cauchyPfaffianList [u 0, u 1, u 2, u 3] =
        cauchySchurKernel (u 0) (u 1) * cauchySchurKernel (u 2) (u 3) -
          cauchySchurKernel (u 0) (u 2) * cauchySchurKernel (u 1) (u 3) +
          cauchySchurKernel (u 0) (u 3) * cauchySchurKernel (u 1) (u 2) by
        simpa [cauchyPfaffianList] using
          listPfaffian_four cauchySchurKernel (u 0) (u 1) (u 2) (u 3))

lemma cauchyPfaffianSquareDetFormula_fin_four (u : Fin 4 → Complex) :
    cauchyPfaffianSquareDetFormula u := by
  unfold cauchyPfaffianSquareDetFormula
  rw [cauchyKernel_fin_four_eq_skewFourByFour u]
  rw [det_skewFourByFour]
  rw [← cauchyPfaffianList_ofFn_fin_four_eq_skewFourPfaffian u]

lemma cauchyProductDetFormula_fin_four
    (u : Fin 4 → Complex)
    (hden : cauchyPairwiseDenomNonzero u) :
    cauchyProductDetFormula u := by
  unfold cauchyProductDetFormula
  rw [cauchyKernel_fin_four_eq_skewFourByFour u]
  rw [det_skewFourByFour]
  rw [← cauchyPfaffianList_ofFn_fin_four_eq_skewFourPfaffian u]
  have hpf : cauchyPfaffianProductFormula (List.ofFn u) :=
    cauchyPfaffianProductFormula_ofFn_fin_four u hden
  have hpf_eq : cauchyPfaffianList (List.ofFn u) = cauchyPairProductFin u := by
    simpa [cauchyPfaffianProductFormula, cauchyPairProductFin] using hpf
  rw [hpf_eq]

lemma cauchyProductDetFormula_of_schur_cayley
    {m : Nat} (u : Fin m → Complex)
    (hinj : Function.Injective u)
    (hunit : ∀ i, 1 - u i ≠ 0)
    (hden : cauchyPairwiseDenomNonzero u)
    (heven : Even m)
    (hschur : schurProductDetFormula (fun i : Fin m => schurCayley (u i))) :
    cauchyProductDetFormula u := by
  unfold cauchyProductDetFormula schurProductDetFormula at *
  let A : Fin m → Complex := fun i => schurCayley (u i)
  let S : Matrix (Fin m) (Fin m) Complex := fun i j => schurKernel A i j
  have hAinj : Function.Injective A :=
    schurCayley_comp_injective_of_injective u hunit hinj
  have hAunit : ∀ i, A i + 1 ≠ 0 := by
    intro i
    exact schurCayley_add_one_ne_zero (u i) (hunit i)
  have hAden : schurPairwiseDenomNonzero A := by
    intro i j hij
    exact one_sub_schurCayley_mul_ne_zero_of_cauchy
      (hunit i) (hunit j) (hden i j hij)
  have hmatrix :
      ((fun i j => cauchySchurKernel (u i) (u j)) :
          Matrix (Fin m) (Fin m) Complex) = -S := by
    ext i j
    by_cases hij : i = j
    · subst j
      simp [S, A, schurKernel, cauchySchurKernel]
    · have hschur_entry :
          schurKernel A i j = -cauchySchurKernel (u i) (u j) := by
        have h := schurScalarKernel_eq_neg_cauchySchurKernel_neg_cayley
          (A i) (A j) (hAunit i) (hAunit j) (hAden i j hij)
        simpa [A, schurKernel_eq_schurScalarKernel,
          schurNegCayley_schurCayley (u i) (hunit i),
          schurNegCayley_schurCayley (u j) (hunit j)] using h
      change cauchySchurKernel (u i) (u j) = -S i j
      simp [S, hschur_entry]
  have hdet_sign : (-1 : Complex) ^ Fintype.card (Fin m) = 1 := by
    simpa [Fintype.card_fin] using Even.neg_one_pow heven
  have hschurA : S.det = schurPairProductFin A ^ 2 := by
    simpa [S, A] using hschur
  have hpair := schurPairProductFin_eq_signed_cauchyPairProductList_neg_cayley
    A hAinj hAunit hAden
  have hfun : (fun i : Fin m => schurNegCayley (schurCayley (u i))) = u := by
    funext i
    exact schurNegCayley_schurCayley (u i) (hunit i)
  have hpair' :
      schurPairProductFin A =
        (-1 : Complex) ^ (m * (m - 1) / 2) * cauchyPairProductFin u := by
    simpa [A, cauchyPairProductFin, List.map_ofFn, hfun] using hpair
  calc
    Matrix.det
        ((fun i j => cauchySchurKernel (u i) (u j)) :
          Matrix (Fin m) (Fin m) Complex) =
        Matrix.det (-S) := by
          rw [hmatrix]
    _ = (-1 : Complex) ^ Fintype.card (Fin m) * S.det :=
          Matrix.det_neg S
    _ = cauchyPairProductFin u ^ 2 := by
          rw [hdet_sign, one_mul, hschurA, hpair', mul_pow]
          have hsignsq : ((-1 : Complex) ^ (m * (m - 1) / 2)) ^ 2 = 1 := by
            rw [← pow_mul]
            exact Even.neg_one_pow ⟨m * (m - 1) / 2, by ring⟩
          rw [hsignsq]
          ring

lemma schurProductDetFormula_of_cauchy_cayley
    {m : Nat} (a : Fin m → Complex)
    (hinj : Function.Injective a)
    (hunit : ∀ i, 1 - a i ≠ 0)
    (hden : schurPairwiseDenomNonzero a)
    (hcauchy : cauchyProductDetFormula (fun i : Fin m => schurCayley (a i))) :
    schurProductDetFormula a := by
  unfold schurProductDetFormula cauchyProductDetFormula at *
  have hmatrix :
      ((fun i j => schurKernel a i j) : Matrix (Fin m) (Fin m) Complex) =
        ((fun i j => cauchySchurKernel (schurCayley (a i)) (schurCayley (a j))) :
          Matrix (Fin m) (Fin m) Complex) := by
    ext i j
    by_cases hij : i = j
    · subst j
      simp [schurKernel, cauchySchurKernel]
    · rw [schurKernel_eq_schurScalarKernel]
      exact schurScalarKernel_eq_cauchySchurKernel_cayley (a i) (a j)
        (hunit i) (hunit j) (hden i j hij)
  rw [hmatrix]
  rw [hcauchy]
  have hpair := schurPairProductFin_eq_cauchyPairProductList_cayley a hinj hunit hden
  unfold cauchyPairProductFin at hpair ⊢
  rw [← hpair]

lemma schurProductDetFormula_of_cauchy_neg_cayley
    {m : Nat} (a : Fin m → Complex)
    (hinj : Function.Injective a)
    (hunit : ∀ i, a i + 1 ≠ 0)
    (hden : schurPairwiseDenomNonzero a)
    (heven : Even m)
    (hcauchy : cauchyProductDetFormula (fun i : Fin m => schurNegCayley (a i))) :
    schurProductDetFormula a := by
  unfold schurProductDetFormula cauchyProductDetFormula at *
  let C : Matrix (Fin m) (Fin m) Complex :=
    fun i j => cauchySchurKernel (schurNegCayley (a i)) (schurNegCayley (a j))
  have hmatrix :
      ((fun i j => schurKernel a i j) : Matrix (Fin m) (Fin m) Complex) = -C := by
    ext i j
    by_cases hij : i = j
    · subst j
      simp [C, schurKernel, cauchySchurKernel]
    · rw [schurKernel_eq_schurScalarKernel]
      exact schurScalarKernel_eq_neg_cauchySchurKernel_neg_cayley (a i) (a j)
        (hunit i) (hunit j) (hden i j hij)
  rw [hmatrix]
  rw [Matrix.det_neg]
  have hdet_sign : (-1 : Complex) ^ Fintype.card (Fin m) = 1 := by
    simpa [Fintype.card_fin] using Even.neg_one_pow heven
  rw [hdet_sign]
  simp only [one_mul]
  have hCdet :
      C.det =
        cauchyPairProductFin (fun i : Fin m => schurNegCayley (a i)) ^ 2 := by
    simpa [C] using hcauchy
  rw [hCdet]
  have hpair := schurPairProductFin_eq_signed_cauchyPairProductList_neg_cayley
    a hinj hunit hden
  change
    cauchyPairProductList (List.ofFn (fun i : Fin m => schurNegCayley (a i))) ^ 2 =
      schurPairProductFin a ^ 2
  rw [hpair]
  rw [mul_pow]
  have hsignsq :
      ((-1 : Complex) ^ (m * (m - 1) / 2)) ^ 2 = 1 := by
    rw [← pow_mul]
    exact Even.neg_one_pow ⟨m * (m - 1) / 2, by ring⟩
  rw [hsignsq]
  ring

lemma schurProductDetFormula_fin_zero (a : Fin 0 → Complex) :
    schurProductDetFormula a := by
  simp [schurProductDetFormula, schurPairProductFin, schurPairProductList]

lemma schurProductDetFormula_fin_two (a : Fin 2 → Complex) :
    schurProductDetFormula a := by
  simp [schurProductDetFormula, schurPairProductFin, schurPairProductList,
    schurKernel, schurScalarKernel, Matrix.det_fin_two]
  ring

lemma schurPfaffianSquareDetFormula_fin_zero (a : Fin 0 → Complex) :
    schurPfaffianSquareDetFormula a :=
  schurPfaffianSquareDetFormula_of_productDet a
    (schurProductDetFormula_fin_zero a)
    (by simpa using schurPfaffianProductFormula_nil)

lemma schurPfaffianSquareDetFormula_fin_two (a : Fin 2 → Complex) :
    schurPfaffianSquareDetFormula a :=
  schurPfaffianSquareDetFormula_of_productDet a
    (schurProductDetFormula_fin_two a)
    (by
      unfold schurPfaffianProductFormula
      simpa [schurPairProductFin] using schurPfaffianList_ofFn_fin_two a)

def schurNormalizedResolventVector {ι : Type*} (a : ι → Complex)
    (z : Complex) (i : ι) : Complex :=
  (1 - (a i)⁻¹ * z) / (1 - a i * z)

def schurNormalizedResolventProduct {ι : Type*} (s : Finset ι)
    (a : ι → Complex) (z : Complex) : Complex :=
  ∏ i ∈ s, schurNormalizedResolventVector a z i

def schurNormalizedResolventFactorSeries {ι : Type*} (a : ι → Complex)
    (i : ι) : PowerSeries Complex :=
  PowerSeries.mk fun n =>
    if n = 0 then 1 else a i ^ n - (a i)⁻¹ * a i ^ (n - 1)

def schurNormalizedResolventProductSeries {ι : Type*} (s : Finset ι)
    (a : ι → Complex) : PowerSeries Complex :=
  ∏ i ∈ s, schurNormalizedResolventFactorSeries a i

def schurOneSubNormalizedResolventProductDivXSeries {ι : Type*}
    (s : Finset ι) (a : ι → Complex) : PowerSeries Complex :=
  PowerSeries.mk fun n =>
    -PowerSeries.coeff (n + 1) (schurNormalizedResolventProductSeries s a)

def schurDeltaPowerSum {ι : Type*} (s : Finset ι) (a : ι → Complex)
    (m : Nat) : Complex :=
  ∑ i ∈ s, (a i ^ m - (a i)⁻¹ ^ m)

def schurRho2 {ι : Type*} (s : Finset ι) (a : ι → Complex) : Complex :=
  (schurDeltaPowerSum s a 1 ^ 2 + schurDeltaPowerSum s a 2) / 2

def schurRho3 {ι : Type*} (s : Finset ι) (a : ι → Complex) : Complex :=
  (schurDeltaPowerSum s a 1 ^ 3 +
      3 * schurDeltaPowerSum s a 1 * schurDeltaPowerSum s a 2 +
      2 * schurDeltaPowerSum s a 3) / 6

def schurResolventVectorInfinity {ι : Type*} (a : ι → Complex) (i : ι) :
    Complex :=
  -(a i)⁻¹

def schurResolventProductInfinity {ι : Type*} (s : Finset ι) (a : ι → Complex) :
    Complex :=
  ∏ i ∈ s, schurResolventVectorInfinity a i

lemma schurResolventVector_inv_nodes_zero {ι : Type*}
    (a : ι → Complex) (i : ι) :
    schurResolventVector (fun k => (a k)⁻¹) 0 i =
      schurResolventVectorInfinity a i := by
  simp [schurResolventVector, schurResolventVectorInfinity]

lemma schurResolventProduct_inv_nodes_zero {ι : Type*}
    (s : Finset ι) (a : ι → Complex) :
    schurResolventProduct s (fun k => (a k)⁻¹) 0 =
      schurResolventProductInfinity s a := by
  unfold schurResolventProduct schurResolventProductInfinity
  refine prod_congr rfl ?_
  intro i _hi
  exact schurResolventVector_inv_nodes_zero a i

def schurPowerVector {ι : Type*} (a : ι → Complex) (m : Nat) : ι → Complex :=
  fun i => a i ^ m

def schurInvPowerVector {ι : Type*} (a : ι → Complex) : ι → Complex :=
  fun i => (a i)⁻¹

def schurResolventExpansionRemainder {ι : Type*} (a : ι → Complex)
    (z : Complex) : ι → Complex :=
  fun i => z ^ 3 * (a i ^ 2 - a i ^ 4) / (1 - a i * z)

def schurPowerScalar {ι : Type*} [Fintype ι] [DecidableEq ι]
    (K : Matrix ι ι Complex) (a : ι → Complex) (u : ι → Complex)
    (m : Nat) : Complex :=
  dotProduct (schurPowerVector a m) (K⁻¹.mulVec u)

def schurResolventScalar {ι : Type*} [Fintype ι] [DecidableEq ι]
    (K : Matrix ι ι Complex) (a : ι → Complex) (u : ι → Complex)
    (z : Complex) : Complex :=
  dotProduct (schurResolventVector a z) (K⁻¹.mulVec u)

def schurResolventScalarInfinity {ι : Type*} [Fintype ι] [DecidableEq ι]
    (K : Matrix ι ι Complex) (a : ι → Complex) (u : ι → Complex) :
    Complex :=
  dotProduct (schurResolventVectorInfinity a) (K⁻¹.mulVec u)

lemma schurResolventScalar_inv_nodes_zero
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (K : Matrix ι ι Complex) (a : ι → Complex) (u : ι → Complex) :
    schurResolventScalar K (fun k => (a k)⁻¹) u 0 =
      schurResolventScalarInfinity K a u := by
  unfold schurResolventScalar schurResolventScalarInfinity
  congr 1
  ext i
  exact schurResolventVector_inv_nodes_zero a i

lemma schurResolventScalarInfinity_eq_of_inv_nodes_zero
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (K : Matrix ι ι Complex) (a : ι → Complex) (u : ι → Complex)
    (s : Finset ι)
    (hzero :
      schurResolventScalar K (fun k => (a k)⁻¹) u 0 =
        schurResolventProduct s (fun k => (a k)⁻¹) 0) :
    schurResolventScalarInfinity K a u = schurResolventProductInfinity s a := by
  rw [← schurResolventScalar_inv_nodes_zero K a u]
  rw [← schurResolventProduct_inv_nodes_zero s a]
  exact hzero

def schurRemainderScalar {ι : Type*} [Fintype ι] [DecidableEq ι]
    (K : Matrix ι ι Complex) (a : ι → Complex) (u : ι → Complex)
    (z : Complex) : Complex :=
  dotProduct (schurResolventExpansionRemainder a z) (K⁻¹.mulVec u)

def schurResolventScalarSeries
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (K : Matrix ι ι Complex) (a : ι → Complex) (u : ι → Complex) :
    PowerSeries Complex :=
  PowerSeries.mk fun n =>
    if n = 0 then -schurPowerScalar K a u 1
    else schurPowerScalar K a u (n - 1) - schurPowerScalar K a u (n + 1)

lemma schurResolventScalarSeries_coeff_zero
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (K : Matrix ι ι Complex) (a : ι → Complex) (u : ι → Complex) :
    PowerSeries.coeff 0 (schurResolventScalarSeries K a u) =
      -schurPowerScalar K a u 1 := by
  simp [schurResolventScalarSeries]

lemma schurResolventScalarSeries_coeff_two
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (K : Matrix ι ι Complex) (a : ι → Complex) (u : ι → Complex) :
    PowerSeries.coeff 2 (schurResolventScalarSeries K a u) =
      schurPowerScalar K a u 1 - schurPowerScalar K a u 3 := by
  norm_num [schurResolventScalarSeries]

def schurAugmentedNode {m : Nat} (a : Fin m → Complex) (z w : Complex) :
    Fin m ⊕ Fin 2 → Complex
  | Sum.inl i => a i
  | Sum.inr 0 => z
  | Sum.inr 1 => w

lemma schurAugmentedNode_eq_augmentedNodeFin_comp {m : Nat}
    (a : Fin m → Complex) (z w : Complex) :
    schurAugmentedNode a z w = schurAugmentedNodeFin a z w ∘ finSumFinEquiv := by
  funext i
  rcases i with i | i
  · simp [schurAugmentedNode, schurAugmentedNodeFin]
  · fin_cases i <;> simp [schurAugmentedNode, schurAugmentedNodeFin]

/-- The two-node Schur augmentation used in the Pfaffian resolvent proof. -/
def schurAugmentedMatrix {m : Nat}
    (K : Matrix (Fin m) (Fin m) Complex) (a : Fin m → Complex)
    (z w : Complex) :
    Matrix (Fin m ⊕ Fin 2) (Fin m ⊕ Fin 2) Complex :=
  let B : Matrix (Fin m) (Fin 2) Complex :=
    twoColumnMatrix (schurResolventVector a z) (schurResolventVector a w)
  Matrix.fromBlocks K B (-B.transpose) (skewTwoByTwo ((w - z) / (1 - z * w)))

def schurAugmentedMatrixFin {m : Nat}
    (K : Matrix (Fin m) (Fin m) Complex) (a : Fin m → Complex)
    (z w : Complex) :
    Matrix (Fin (m + 2)) (Fin (m + 2)) Complex :=
  fun i j => schurAugmentedMatrix K a z w (finSumFinEquiv.symm i) (finSumFinEquiv.symm j)

lemma schurAugmentedMatrix_eq_schurKernel_sum {m : Nat}
    (a : Fin m → Complex) (z w : Complex) :
    schurAugmentedMatrix (fun i j => schurKernel a i j) a z w =
      fun i j => schurKernel (schurAugmentedNode a z w) i j := by
  ext i j
  rcases i with i | i <;> rcases j with j | j
  · rfl
  · fin_cases j
    · rfl
    · rfl
  · fin_cases i
    · simp [schurAugmentedMatrix, twoColumnMatrix, schurResolventVector,
        schurKernel, schurAugmentedNode, mul_comm]
      ring_nf
    · simp [schurAugmentedMatrix, twoColumnMatrix, schurResolventVector,
        schurKernel, schurAugmentedNode, mul_comm]
      ring_nf
  · fin_cases i <;> fin_cases j <;>
      (simp [schurAugmentedMatrix, schurKernel, schurAugmentedNode, skewTwoByTwo,
        mul_comm]; try ring_nf)

lemma schurAugmentedMatrixFin_eq_schurKernel {m : Nat}
    (a : Fin m → Complex) (z w : Complex) :
    schurAugmentedMatrixFin (fun i j => schurKernel a i j) a z w =
      fun i j => schurKernel (schurAugmentedNodeFin a z w) i j := by
  ext i j
  rw [schurAugmentedMatrixFin]
  have h :=
    congrFun (congrFun (schurAugmentedMatrix_eq_schurKernel_sum a z w)
      (finSumFinEquiv.symm i)) (finSumFinEquiv.symm j)
  rw [h]
  simp [schurKernel, schurAugmentedNode_eq_augmentedNodeFin_comp]

lemma schurAugmentedMatrixFin_det {m : Nat}
    (K : Matrix (Fin m) (Fin m) Complex) (a : Fin m → Complex)
    (z w : Complex) :
    (schurAugmentedMatrixFin K a z w).det =
      (schurAugmentedMatrix K a z w).det := by
  change
    (Matrix.reindex finSumFinEquiv finSumFinEquiv
      (schurAugmentedMatrix K a z w)).det =
        (schurAugmentedMatrix K a z w).det
  exact Matrix.det_reindex_self finSumFinEquiv
    (schurAugmentedMatrix K a z w)

lemma schurKernel_fin_two_eq_skewTwoByTwo (a : Fin 2 → Complex) :
    ((fun i j => schurKernel a i j) : Matrix (Fin 2) (Fin 2) Complex) =
      skewTwoByTwo (schurKernel a 0 1) := by
  ext i j
  fin_cases i <;> fin_cases j
  · simp [skewTwoByTwo, schurKernel]
  · simp [skewTwoByTwo]
  · simp [skewTwoByTwo, schurKernel]
    ring
  · simp [skewTwoByTwo, schurKernel]

lemma schurKernel_fin_four_eq_skewFourByFour (a : Fin 4 → Complex) :
    ((fun i j => schurKernel a i j) : Matrix (Fin 4) (Fin 4) Complex) =
      skewFourByFour
        (schurKernel a 0 1) (schurKernel a 0 2) (schurKernel a 0 3)
        (schurKernel a 1 2) (schurKernel a 1 3) (schurKernel a 2 3) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [skewFourByFour, schurKernel]
  all_goals ring

lemma schurPfaffianList_ofFn_fin_four_eq_skewFourPfaffian
    (a : Fin 4 → Complex) :
    schurPfaffianList (List.ofFn a) =
      skewFourPfaffian
        (schurKernel a 0 1) (schurKernel a 0 2) (schurKernel a 0 3)
        (schurKernel a 1 2) (schurKernel a 1 3) (schurKernel a 2 3) := by
  simpa only [List.ofFn_succ, List.ofFn_zero, schurKernel_eq_schurScalarKernel,
    skewFourPfaffian] using
    (show
      schurPfaffianList [a 0, a 1, a 2, a 3] =
        schurScalarKernel (a 0) (a 1) * schurScalarKernel (a 2) (a 3) -
          schurScalarKernel (a 0) (a 2) * schurScalarKernel (a 1) (a 3) +
          schurScalarKernel (a 0) (a 3) * schurScalarKernel (a 1) (a 2) by
        simpa [schurPfaffianList] using
          listPfaffian_four schurScalarKernel (a 0) (a 1) (a 2) (a 3))

lemma schurPfaffianSquareDetFormula_fin_four (a : Fin 4 → Complex) :
    schurPfaffianSquareDetFormula a := by
  unfold schurPfaffianSquareDetFormula
  rw [schurKernel_fin_four_eq_skewFourByFour a]
  rw [det_skewFourByFour]
  rw [← schurPfaffianList_ofFn_fin_four_eq_skewFourPfaffian a]

lemma schurResolventScalar_fin_four_explicit
    (a : Fin 4 → Complex) (z w : Complex)
    (hpf :
      skewFourPfaffian
        (schurKernel a 0 1) (schurKernel a 0 2) (schurKernel a 0 3)
        (schurKernel a 1 2) (schurKernel a 1 3) (schurKernel a 2 3) ≠ 0) :
    schurResolventScalar
        ((fun i j => schurKernel a i j) : Matrix (Fin 4) (Fin 4) Complex)
        a (schurResolventVector a w) z =
      (schurResolventVector a z 0 *
          (-(schurKernel a 2 3) * schurResolventVector a w 1 +
            schurKernel a 1 3 * schurResolventVector a w 2 -
            schurKernel a 1 2 * schurResolventVector a w 3) +
        schurResolventVector a z 1 *
          (schurKernel a 2 3 * schurResolventVector a w 0 -
            schurKernel a 0 3 * schurResolventVector a w 2 +
            schurKernel a 0 2 * schurResolventVector a w 3) +
        schurResolventVector a z 2 *
          (-(schurKernel a 1 3) * schurResolventVector a w 0 +
            schurKernel a 0 3 * schurResolventVector a w 1 -
            schurKernel a 0 1 * schurResolventVector a w 3) +
        schurResolventVector a z 3 *
          (schurKernel a 1 2 * schurResolventVector a w 0 -
            schurKernel a 0 2 * schurResolventVector a w 1 +
            schurKernel a 0 1 * schurResolventVector a w 2)) /
        skewFourPfaffian
          (schurKernel a 0 1) (schurKernel a 0 2) (schurKernel a 0 3)
          (schurKernel a 1 2) (schurKernel a 1 3) (schurKernel a 2 3) := by
  unfold schurResolventScalar
  rw [schurKernel_fin_four_eq_skewFourByFour a]
  exact dotProduct_skewFourByFour_inv_mulVec
    (schurKernel a 0 1) (schurKernel a 0 2) (schurKernel a 0 3)
    (schurKernel a 1 2) (schurKernel a 1 3) (schurKernel a 2 3)
    hpf (schurResolventVector a z) (schurResolventVector a w)

lemma schurPfaffianList_fin_four_append_two_eq_mul_resolvent
    (a : Fin 4 → Complex) (z w : Complex)
    (hpf :
      skewFourPfaffian
        (schurKernel a 0 1) (schurKernel a 0 2) (schurKernel a 0 3)
        (schurKernel a 1 2) (schurKernel a 1 3) (schurKernel a 2 3) ≠ 0) :
    schurPfaffianList [a 0, a 1, a 2, a 3, z, w] =
      schurPfaffianList (List.ofFn a) *
        (((w - z) / (1 - z * w)) +
          schurResolventScalar
            ((fun i j => schurKernel a i j) :
              Matrix (Fin 4) (Fin 4) Complex)
            a (schurResolventVector a w) z) := by
  rw [schurPfaffianList_six_explicit]
  rw [schurPfaffianList_ofFn_fin_four_eq_skewFourPfaffian a]
  rw [schurResolventScalar_fin_four_explicit a z w hpf]
  field_simp [hpf]
  simp [skewFourPfaffian, schurScalarKernel, schurKernel, schurResolventVector]
  ring_nf

lemma schurResolvent_identity_fin_four_append_two_of_pfaffianProduct
    (a : Fin 4 → Complex) (z w : Complex)
    (hinj : Function.Injective a)
    (hden : schurPairwiseDenomNonzero a)
    (hpf6 : schurPfaffianProductFormula (List.ofFn (schurAugmentedNodeFin a z w))) :
    ((w - z) / (1 - z * w)) +
        schurResolventScalar
          ((fun i j => schurKernel a i j) :
            Matrix (Fin 4) (Fin 4) Complex)
          a (schurResolventVector a w) z =
      schurResolventProduct (Finset.univ : Finset (Fin 4)) a z *
        schurResolventProduct (Finset.univ : Finset (Fin 4)) a w *
        schurScalarKernel z w := by
  have hpf4 :
      schurPfaffianProductFormula (List.ofFn a) := by
    apply schurPfaffianProductFormula_ofFn_fin_four
    · exact hden 0 1 (by decide)
    · exact hden 0 2 (by decide)
    · exact hden 0 3 (by decide)
    · exact hden 1 2 (by decide)
    · exact hden 1 3 (by decide)
    · exact hden 2 3 (by decide)
  have hpair_ne : schurPairProductFin a ≠ 0 :=
    schurPairProductFin_ne_zero_of_injective_pairwise a hinj hden
  have hpf_eq := schurPfaffianList_ofFn_fin_four_eq_skewFourPfaffian a
  have hpf_ne :
      skewFourPfaffian
        (schurKernel a 0 1) (schurKernel a 0 2) (schurKernel a 0 3)
        (schurKernel a 1 2) (schurKernel a 1 3) (schurKernel a 2 3) ≠ 0 := by
    rw [← hpf_eq]
    have hpf4' :
        schurPfaffianList (List.ofFn a) = schurPairProductFin a := by
      simpa [schurPfaffianProductFormula] using hpf4
    rw [hpf4']
    exact hpair_ne
  have hschur :=
    schurPfaffianList_fin_four_append_two_eq_mul_resolvent a z w hpf_ne
  have hpf6' :
      schurPfaffianList [a 0, a 1, a 2, a 3, z, w] =
        schurPairProductFin (schurAugmentedNodeFin a z w) := by
    simpa [schurPfaffianProductFormula, schurPairProductFin,
      List.ofFn_succ, List.ofFn_zero] using hpf6
  have hpf4' :
      schurPfaffianList (List.ofFn a) = schurPairProductFin a := by
    simpa [schurPfaffianProductFormula] using hpf4
  rw [hpf6', hpf4', schurPairProductFin_augmentedNodeFin a z w] at hschur
  have hschur' :
      schurPairProductFin a *
          (schurResolventProduct (Finset.univ : Finset (Fin 4)) a z *
            schurResolventProduct (Finset.univ : Finset (Fin 4)) a w *
            schurScalarKernel z w) =
        schurPairProductFin a *
          (((w - z) / (1 - z * w)) +
            schurResolventScalar
              ((fun i j => schurKernel a i j) :
                Matrix (Fin 4) (Fin 4) Complex)
              a (schurResolventVector a w) z) := by
    simpa [mul_assoc] using hschur
  have hcancel := mul_left_cancel₀ hpair_ne hschur'
  exact hcancel.symm

lemma schurAugmentedMatrix_det_fin_two_of_nonzero
    (a : Fin 2 → Complex) (z w : Complex)
    (h01 : schurKernel a 0 1 ≠ 0) :
    (schurAugmentedMatrix (fun i j => schurKernel a i j) a z w).det =
      (schurKernel a 0 1 * schurScalarKernel z w -
        schurResolventVector a z 0 * schurResolventVector a w 1 +
        schurResolventVector a w 0 * schurResolventVector a z 1) ^ 2 := by
  rw [schurAugmentedMatrix]
  rw [schurKernel_fin_two_eq_skewTwoByTwo a]
  exact det_fin_two_skew_block_of_nonzero (schurKernel a 0 1)
    (schurScalarKernel z w) (schurResolventVector a z)
    (schurResolventVector a w) h01

lemma schurPairProductFin_augmentedNodeFin_two (a : Fin 2 → Complex)
    (z w : Complex) :
    schurPairProductFin (schurAugmentedNodeFin a z w) =
      schurPairProductList [a 0, a 1, z, w] := by
  unfold schurPairProductFin schurAugmentedNodeFin
  rw [List.ofFn_fin_append]
  simp

lemma schurProductDetFormula_fin_two_append_two_of_nonzero
    (a : Fin 2 → Complex) (z w : Complex)
    (h01 : schurKernel a 0 1 ≠ 0)
    (h01den : 1 - a 0 * a 1 ≠ 0)
    (h0z : 1 - a 0 * z ≠ 0) (h0w : 1 - a 0 * w ≠ 0)
    (h1z : 1 - a 1 * z ≠ 0) (h1w : 1 - a 1 * w ≠ 0)
    (hzw : 1 - z * w ≠ 0) :
    schurProductDetFormula (schurAugmentedNodeFin a z w) := by
  unfold schurProductDetFormula
  rw [← schurAugmentedMatrixFin_eq_schurKernel a z w]
  rw [schurAugmentedMatrixFin_det]
  rw [schurAugmentedMatrix_det_fin_two_of_nonzero a z w h01]
  have hpf :
      schurPfaffianList [a 0, a 1, z, w] =
        schurPairProductList [a 0, a 1, z, w] :=
    schurPfaffianList_four_eq_pairProductList (a 0) (a 1) z w
      h01den h0z h0w h1z h1w hzw
  have hpfExp :
      schurKernel a 0 1 * schurScalarKernel z w -
          schurResolventVector a z 0 * schurResolventVector a w 1 +
        schurResolventVector a w 0 * schurResolventVector a z 1 =
    schurPfaffianList [a 0, a 1, z, w] := by
    simp [schurPfaffianList, schurKernel_eq_schurScalarKernel,
      schurResolventVector_eq_schurScalarKernel, listPfaffian_four]
  rw [hpfExp, hpf, schurPairProductFin_augmentedNodeFin_two]

lemma schurProductDetFormula_fin_four_of_first_pair_nonzero
    (a : Fin 4 → Complex)
    (h01 : schurKernel a 0 1 ≠ 0)
    (h01den : 1 - a 0 * a 1 ≠ 0)
    (h02 : 1 - a 0 * a 2 ≠ 0) (h03 : 1 - a 0 * a 3 ≠ 0)
    (h12 : 1 - a 1 * a 2 ≠ 0) (h13 : 1 - a 1 * a 3 ≠ 0)
    (h23 : 1 - a 2 * a 3 ≠ 0) :
    schurProductDetFormula a := by
  let b : Fin 2 → Complex := ![a 0, a 1]
  have hnode : schurAugmentedNodeFin b (a 2) (a 3) = a := by
    ext i
    fin_cases i <;> simp [schurAugmentedNodeFin, b, Fin.append, Fin.addCases]
  have hcore :
      schurProductDetFormula (schurAugmentedNodeFin b (a 2) (a 3)) := by
    apply schurProductDetFormula_fin_two_append_two_of_nonzero b (a 2) (a 3)
    · simpa [b, schurKernel] using h01
    · simpa [b] using h01den
    · simpa [b] using h02
    · simpa [b] using h03
    · simpa [b] using h12
    · simpa [b] using h13
    · exact h23
  simpa [hnode] using hcore

lemma schurProductDetFormula_fin_four_of_injective
    (a : Fin 4 → Complex)
    (hinj : Function.Injective a)
    (hden : ∀ i j : Fin 4, i ≠ j → 1 - a i * a j ≠ 0) :
    schurProductDetFormula a := by
  apply schurProductDetFormula_fin_four_of_first_pair_nonzero a
  · exact schurKernel_ne_zero_of_apply_ne a
      (fun h => (by decide : (0 : Fin 4) ≠ 1) (hinj h))
      (hden 0 1 (by decide))
  · exact hden 0 1 (by decide)
  · exact hden 0 2 (by decide)
  · exact hden 0 3 (by decide)
  · exact hden 1 2 (by decide)
  · exact hden 1 3 (by decide)
  · exact hden 2 3 (by decide)

lemma schurProductDetFormula_fin_four_of_injective_pairwise
    (a : Fin 4 → Complex)
    (hinj : Function.Injective a)
    (hden : schurPairwiseDenomNonzero a) :
    schurProductDetFormula a :=
  schurProductDetFormula_fin_four_of_injective a hinj hden

lemma schurPairProductFin_four_ne_zero_of_injective_pairwise
    (a : Fin 4 → Complex)
    (hinj : Function.Injective a)
    (hden : schurPairwiseDenomNonzero a) :
    schurPairProductFin a ≠ 0 :=
  schurPairProductFin_ne_zero_of_injective_pairwise a hinj hden

lemma schurKernelMatrix_det_ne_zero_of_product_formula
    {m : Nat} (a : Fin m → Complex)
    (hformula : schurProductDetFormula a)
    (hprod : schurPairProductFin a ≠ 0) :
    Matrix.det
        ((fun i j => schurKernel a i j) :
          Matrix (Fin m) (Fin m) Complex) ≠ 0 := by
  rw [show
      Matrix.det
          ((fun i j => schurKernel a i j) :
            Matrix (Fin m) (Fin m) Complex) =
        schurPairProductFin a ^ 2 by
    simpa [schurProductDetFormula] using hformula]
  exact pow_ne_zero 2 hprod

lemma schurKernelMatrix_det_ne_zero_of_product_formula_injective_pairwise
    {m : Nat} (a : Fin m → Complex)
    (hinj : Function.Injective a)
    (hden : schurPairwiseDenomNonzero a)
    (hformula : schurProductDetFormula a) :
    Matrix.det
        ((fun i j => schurKernel a i j) :
          Matrix (Fin m) (Fin m) Complex) ≠ 0 :=
  schurKernelMatrix_det_ne_zero_of_product_formula a hformula
    (schurPairProductFin_ne_zero_of_injective_pairwise a hinj hden)

lemma schurAugmentedMatrix_det
    {m : Nat} (K : Matrix (Fin m) (Fin m) Complex) [Invertible K]
    (hK : K.transpose = -K) (a : Fin m → Complex) (z w : Complex) :
    (schurAugmentedMatrix K a z w).det =
      K.det *
        (((w - z) / (1 - z * w)) +
          schurResolventScalar K a (schurResolventVector a w) z) ^ 2 := by
  rw [schurAugmentedMatrix]
  rw [det_two_column_skew_block K hK
    (schurResolventVector a z) (schurResolventVector a w)
    ((w - z) / (1 - z * w))]
  rfl

lemma schurAugmented_resolvent_square_of_det
    {m : Nat} (K : Matrix (Fin m) (Fin m) Complex) [Invertible K]
    (hK : K.transpose = -K) (a : Fin m → Complex) (z w target : Complex)
    (hdet :
      (schurAugmentedMatrix K a z w).det = K.det * target ^ 2)
    (hKdet : K.det ≠ 0) :
    (((w - z) / (1 - z * w)) +
        schurResolventScalar K a (schurResolventVector a w) z) ^ 2 =
      target ^ 2 := by
  have hschur := schurAugmentedMatrix_det K hK a z w
  rw [hschur] at hdet
  exact mul_left_cancel₀ hKdet hdet

lemma schurAugmentedFin_resolvent_square_of_det
    {m : Nat} (K : Matrix (Fin m) (Fin m) Complex) [Invertible K]
    (hK : K.transpose = -K) (a : Fin m → Complex) (z w target : Complex)
    (hdet :
      (schurAugmentedMatrixFin K a z w).det = K.det * target ^ 2)
    (hKdet : K.det ≠ 0) :
    (((w - z) / (1 - z * w)) +
        schurResolventScalar K a (schurResolventVector a w) z) ^ 2 =
      target ^ 2 := by
  apply schurAugmented_resolvent_square_of_det K hK a z w target
  · rw [← schurAugmentedMatrixFin_det K a z w]
    exact hdet
  · exact hKdet

lemma schurAugmented_resolvent_square_of_fin_kernel_product_det
    {m : Nat} (K : Matrix (Fin m) (Fin m) Complex) [Invertible K]
    (a : Fin m → Complex) (z w : Complex)
    (hKdef : K = fun i j => schurKernel a i j)
    (hbase : K.det = schurPairProductFin a ^ 2)
    (haug :
      Matrix.det
        ((fun i j => schurKernel (schurAugmentedNodeFin a z w) i j) :
          Matrix (Fin (m + 2)) (Fin (m + 2)) Complex) =
        schurPairProductFin (schurAugmentedNodeFin a z w) ^ 2)
    (hKdet : K.det ≠ 0) :
    (((w - z) / (1 - z * w)) +
        schurResolventScalar K a (schurResolventVector a w) z) ^ 2 =
      (schurResolventProduct (Finset.univ : Finset (Fin m)) a z *
        schurResolventProduct (Finset.univ : Finset (Fin m)) a w *
        schurScalarKernel z w) ^ 2 := by
  let target : Complex :=
    schurResolventProduct (Finset.univ : Finset (Fin m)) a z *
      schurResolventProduct (Finset.univ : Finset (Fin m)) a w *
      schurScalarKernel z w
  have hKskew : K.transpose = -K := by
    rw [hKdef]
    ext i j
    simp [schurKernel]
    ring
  have hdetAug :
      (schurAugmentedMatrixFin K a z w).det =
        schurPairProductFin (schurAugmentedNodeFin a z w) ^ 2 := by
    rw [hKdef]
    rw [schurAugmentedMatrixFin_eq_schurKernel]
    exact haug
  have hschurFin :
      (schurAugmentedMatrixFin K a z w).det =
        K.det *
          ((((w - z) / (1 - z * w)) +
            schurResolventScalar K a (schurResolventVector a w) z) ^ 2) := by
    rw [schurAugmentedMatrixFin_det]
    exact schurAugmentedMatrix_det K hKskew a z w
  have hpair :
      schurPairProductFin (schurAugmentedNodeFin a z w) =
        schurPairProductFin a * target := by
    simp [target, schurPairProductFin_augmentedNodeFin a z w]
    ring
  have hmul :
      K.det *
          ((((w - z) / (1 - z * w)) +
            schurResolventScalar K a (schurResolventVector a w) z) ^ 2) =
        K.det * target ^ 2 := by
    rw [← hschurFin, hdetAug, hpair]
    rw [hbase]
    ring
  have hsquare := mul_left_cancel₀ hKdet hmul
  simpa [target] using hsquare

lemma schurAugmented_resolvent_square_of_product_det_formula
    {m : Nat} (K : Matrix (Fin m) (Fin m) Complex) [Invertible K]
    (a : Fin m → Complex) (z w : Complex)
    (hKdef : K = fun i j => schurKernel a i j)
    (hbase : K.det = schurPairProductFin a ^ 2)
    (haug : schurProductDetFormula (schurAugmentedNodeFin a z w))
    (hKdet : K.det ≠ 0) :
    (((w - z) / (1 - z * w)) +
        schurResolventScalar K a (schurResolventVector a w) z) ^ 2 =
      (schurResolventProduct (Finset.univ : Finset (Fin m)) a z *
        schurResolventProduct (Finset.univ : Finset (Fin m)) a w *
        schurScalarKernel z w) ^ 2 := by
  exact
    schurAugmented_resolvent_square_of_fin_kernel_product_det
      K a z w hKdef hbase haug hKdet

lemma schurProductDetFormula_augmented_of_resolvent_identity
    {m : Nat} (K : Matrix (Fin m) (Fin m) Complex) [Invertible K]
    (a : Fin m → Complex) (z w : Complex)
    (hKdef : K = fun i j => schurKernel a i j)
    (hbase : K.det = schurPairProductFin a ^ 2)
    (hres :
      ((w - z) / (1 - z * w)) +
          schurResolventScalar K a (schurResolventVector a w) z =
        schurResolventProduct (Finset.univ : Finset (Fin m)) a z *
          schurResolventProduct (Finset.univ : Finset (Fin m)) a w *
          schurScalarKernel z w) :
    schurProductDetFormula (schurAugmentedNodeFin a z w) := by
  unfold schurProductDetFormula
  rw [← schurAugmentedMatrixFin_eq_schurKernel a z w]
  rw [← hKdef]
  rw [schurAugmentedMatrixFin_det]
  have hKskew : K.transpose = -K := by
    rw [hKdef]
    ext i j
    simp [schurKernel]
    ring
  rw [schurAugmentedMatrix_det K hKskew a z w]
  rw [hbase, hres]
  rw [schurPairProductFin_augmentedNodeFin a z w]
  ring

lemma eq_of_sq_eq_sq_of_add_ne_zero
    (x y : Complex) (hsq : x ^ 2 = y ^ 2) (hbranch : x + y ≠ 0) :
    x = y := by
  rcases eq_or_eq_neg_of_sq_eq_sq x y hsq with h | h
  · exact h
  · exfalso
    apply hbranch
    rw [h]
    ring

lemma schurProductDetFormula_augmented_of_base_formula_resolvent_identity
    {m : Nat} (K : Matrix (Fin m) (Fin m) Complex) [Invertible K]
    (a : Fin m → Complex) (z w : Complex)
    (hKdef : K = fun i j => schurKernel a i j)
    (hbase : schurProductDetFormula a)
    (hres :
      ((w - z) / (1 - z * w)) +
          schurResolventScalar K a (schurResolventVector a w) z =
        schurResolventProduct (Finset.univ : Finset (Fin m)) a z *
          schurResolventProduct (Finset.univ : Finset (Fin m)) a w *
          schurScalarKernel z w) :
    schurProductDetFormula (schurAugmentedNodeFin a z w) := by
  apply schurProductDetFormula_augmented_of_resolvent_identity
    (K := K) (a := a) (z := z) (w := w)
  · exact hKdef
  · rw [hKdef]
    simpa [schurProductDetFormula] using hbase
  · exact hres

lemma schurProductDetFormula_augmented_of_base_formula_resolvent_square'
    {m : Nat} (K : Matrix (Fin m) (Fin m) Complex) [Invertible K]
    (a : Fin m → Complex) (z w : Complex)
    (hKdef : K = fun i j => schurKernel a i j)
    (hbase : schurProductDetFormula a)
    (hsquare :
      (((w - z) / (1 - z * w)) +
          schurResolventScalar K a (schurResolventVector a w) z) ^ 2 =
        (schurResolventProduct (Finset.univ : Finset (Fin m)) a z *
          schurResolventProduct (Finset.univ : Finset (Fin m)) a w *
          schurScalarKernel z w) ^ 2) :
    schurProductDetFormula (schurAugmentedNodeFin a z w) := by
  unfold schurProductDetFormula
  rw [← schurAugmentedMatrixFin_eq_schurKernel a z w]
  rw [← hKdef]
  rw [schurAugmentedMatrixFin_det]
  have hKskew : K.transpose = -K := by
    rw [hKdef]
    ext i j
    simp [schurKernel]
    ring
  rw [schurAugmentedMatrix_det K hKskew a z w]
  rw [show K.det = schurPairProductFin a ^ 2 by
    rw [hKdef]
    simpa [schurProductDetFormula] using hbase]
  rw [hsquare]
  rw [schurPairProductFin_augmentedNodeFin a z w]
  ring

lemma schurProductDetFormula_augmented_of_base_formula_resolvent_square
    {m : Nat} (K : Matrix (Fin m) (Fin m) Complex) [Invertible K]
    (a : Fin m → Complex) (z w : Complex)
    (hKdef : K = fun i j => schurKernel a i j)
    (hbase : schurProductDetFormula a)
    (hsquare :
      (((w - z) / (1 - z * w)) +
          schurResolventScalar K a (schurResolventVector a w) z) ^ 2 =
        (schurResolventProduct (Finset.univ : Finset (Fin m)) a z *
          schurResolventProduct (Finset.univ : Finset (Fin m)) a w *
          schurScalarKernel z w) ^ 2)
    (_hbranch :
      ((w - z) / (1 - z * w)) +
          schurResolventScalar K a (schurResolventVector a w) z +
        schurResolventProduct (Finset.univ : Finset (Fin m)) a z *
          schurResolventProduct (Finset.univ : Finset (Fin m)) a w *
          schurScalarKernel z w ≠ 0) :
    schurProductDetFormula (schurAugmentedNodeFin a z w) := by
  exact schurProductDetFormula_augmented_of_base_formula_resolvent_square'
    K a z w hKdef hbase hsquare

lemma schurProductDetFormula_fin_four_append_two_of_resolvent_identity
    (a : Fin 4 → Complex) (z w : Complex)
    (hinj : Function.Injective a)
    (hden : schurPairwiseDenomNonzero a)
    (hres :
      ((w - z) / (1 - z * w)) +
          schurResolventScalar
            ((fun i j => schurKernel a i j) :
              Matrix (Fin 4) (Fin 4) Complex)
            a (schurResolventVector a w) z =
        schurResolventProduct (Finset.univ : Finset (Fin 4)) a z *
          schurResolventProduct (Finset.univ : Finset (Fin 4)) a w *
          schurScalarKernel z w) :
    schurProductDetFormula (schurAugmentedNodeFin a z w) := by
  let K : Matrix (Fin 4) (Fin 4) Complex := fun i j => schurKernel a i j
  have hbase : schurProductDetFormula a :=
    schurProductDetFormula_fin_four_of_injective_pairwise a hinj hden
  have hKdet : K.det ≠ 0 := by
    simpa [K] using
      schurKernelMatrix_det_ne_zero_of_product_formula_injective_pairwise
        a hinj hden hbase
  have hunit : IsUnit K.det := isUnit_iff_ne_zero.mpr hKdet
  letI : Invertible K.det := hunit.invertible
  letI : Invertible K := Matrix.invertibleOfDetInvertible K
  apply schurProductDetFormula_augmented_of_base_formula_resolvent_identity
    (K := K) (a := a) (z := z) (w := w)
  · rfl
  · exact hbase
  · simpa [K] using hres

lemma schurProductDetFormula_fin_four_append_two_of_pfaffianProduct
    (a : Fin 4 → Complex) (z w : Complex)
    (hinj : Function.Injective a)
    (hden : schurPairwiseDenomNonzero a)
    (hpf6 : schurPfaffianProductFormula (List.ofFn (schurAugmentedNodeFin a z w))) :
    schurProductDetFormula (schurAugmentedNodeFin a z w) := by
  apply schurProductDetFormula_fin_four_append_two_of_resolvent_identity
    a z w hinj hden
  exact schurResolvent_identity_fin_four_append_two_of_pfaffianProduct
    a z w hinj hden hpf6

lemma schurProductDetFormula_fin_four_append_two_of_resolvent_square'
    (a : Fin 4 → Complex) (z w : Complex)
    (hinj : Function.Injective a)
    (hden : schurPairwiseDenomNonzero a)
    (hsquare :
      (((w - z) / (1 - z * w)) +
          schurResolventScalar
            ((fun i j => schurKernel a i j) :
              Matrix (Fin 4) (Fin 4) Complex)
            a (schurResolventVector a w) z) ^ 2 =
        (schurResolventProduct (Finset.univ : Finset (Fin 4)) a z *
          schurResolventProduct (Finset.univ : Finset (Fin 4)) a w *
          schurScalarKernel z w) ^ 2) :
    schurProductDetFormula (schurAugmentedNodeFin a z w) := by
  let K : Matrix (Fin 4) (Fin 4) Complex := fun i j => schurKernel a i j
  have hbase : schurProductDetFormula a :=
    schurProductDetFormula_fin_four_of_injective_pairwise a hinj hden
  have hKdet : K.det ≠ 0 := by
    simpa [K] using
      schurKernelMatrix_det_ne_zero_of_product_formula_injective_pairwise
        a hinj hden hbase
  have hunit : IsUnit K.det := isUnit_iff_ne_zero.mpr hKdet
  letI : Invertible K.det := hunit.invertible
  letI : Invertible K := Matrix.invertibleOfDetInvertible K
  apply schurProductDetFormula_augmented_of_base_formula_resolvent_square'
    (K := K) (a := a) (z := z) (w := w)
  · rfl
  · exact hbase
  · simpa [K] using hsquare

lemma schurProductDetFormula_fin_four_append_two_of_resolvent_square
    (a : Fin 4 → Complex) (z w : Complex)
    (hinj : Function.Injective a)
    (hden : schurPairwiseDenomNonzero a)
    (hsquare :
      (((w - z) / (1 - z * w)) +
          schurResolventScalar
            ((fun i j => schurKernel a i j) :
              Matrix (Fin 4) (Fin 4) Complex)
            a (schurResolventVector a w) z) ^ 2 =
        (schurResolventProduct (Finset.univ : Finset (Fin 4)) a z *
          schurResolventProduct (Finset.univ : Finset (Fin 4)) a w *
          schurScalarKernel z w) ^ 2)
    (_hbranch :
      ((w - z) / (1 - z * w)) +
          schurResolventScalar
            ((fun i j => schurKernel a i j) :
              Matrix (Fin 4) (Fin 4) Complex)
            a (schurResolventVector a w) z +
          schurResolventProduct (Finset.univ : Finset (Fin 4)) a z *
          schurResolventProduct (Finset.univ : Finset (Fin 4)) a w *
          schurScalarKernel z w ≠ 0) :
    schurProductDetFormula (schurAugmentedNodeFin a z w) := by
  exact schurProductDetFormula_fin_four_append_two_of_resolvent_square'
    a z w hinj hden hsquare

lemma schurProductDetFormula_fin_six_of_first_four_resolvent_identity
    (a : Fin 6 → Complex)
    (hinj : Function.Injective a)
    (hden : schurPairwiseDenomNonzero a)
    (hres :
      let b : Fin 4 → Complex := fun i => a ⟨i.val, by omega⟩
      ((a 5 - a 4) / (1 - a 4 * a 5)) +
          schurResolventScalar
            ((fun i j => schurKernel b i j) :
              Matrix (Fin 4) (Fin 4) Complex)
            b (schurResolventVector b (a 5)) (a 4) =
        schurResolventProduct (Finset.univ : Finset (Fin 4)) b (a 4) *
          schurResolventProduct (Finset.univ : Finset (Fin 4)) b (a 5) *
          schurScalarKernel (a 4) (a 5)) :
    schurProductDetFormula a := by
  let b : Fin 4 → Complex := fun i => a ⟨i.val, by omega⟩
  have hb_inj : Function.Injective b := by
    intro i j hij
    exact Fin.ext (congrArg (fun x : Fin 6 => x.val) (hinj hij))
  have hb_den : schurPairwiseDenomNonzero b := by
    intro i j hij
    exact hden ⟨i.val, by omega⟩ ⟨j.val, by omega⟩
      (fun h => hij (Fin.ext (congrArg (fun x : Fin 6 => x.val) h)))
  have haug :
      schurProductDetFormula (schurAugmentedNodeFin b (a 4) (a 5)) := by
    apply schurProductDetFormula_fin_four_append_two_of_resolvent_identity
      b (a 4) (a 5) hb_inj hb_den
    simpa [b] using hres
  have hnode : schurAugmentedNodeFin b (a 4) (a 5) = a := by
    ext i
    fin_cases i <;> rfl
  simpa [hnode] using haug

lemma schurProductDetFormula_fin_six_of_first_four_resolvent_square'
    (a : Fin 6 → Complex)
    (hinj : Function.Injective a)
    (hden : schurPairwiseDenomNonzero a)
    (hsquare :
      let b : Fin 4 → Complex := fun i => a ⟨i.val, by omega⟩
      (((a 5 - a 4) / (1 - a 4 * a 5)) +
          schurResolventScalar
            ((fun i j => schurKernel b i j) :
              Matrix (Fin 4) (Fin 4) Complex)
            b (schurResolventVector b (a 5)) (a 4)) ^ 2 =
        (schurResolventProduct (Finset.univ : Finset (Fin 4)) b (a 4) *
          schurResolventProduct (Finset.univ : Finset (Fin 4)) b (a 5) *
          schurScalarKernel (a 4) (a 5)) ^ 2) :
    schurProductDetFormula a := by
  let b : Fin 4 → Complex := fun i => a ⟨i.val, by omega⟩
  have hb_inj : Function.Injective b := by
    intro i j hij
    exact Fin.ext (congrArg (fun x : Fin 6 => x.val) (hinj hij))
  have hb_den : schurPairwiseDenomNonzero b := by
    intro i j hij
    exact hden ⟨i.val, by omega⟩ ⟨j.val, by omega⟩
      (fun h => hij (Fin.ext (congrArg (fun x : Fin 6 => x.val) h)))
  have haug :
      schurProductDetFormula (schurAugmentedNodeFin b (a 4) (a 5)) := by
    apply schurProductDetFormula_fin_four_append_two_of_resolvent_square'
      b (a 4) (a 5) hb_inj hb_den
    simpa [b] using hsquare
  have hnode : schurAugmentedNodeFin b (a 4) (a 5) = a := by
    ext i
    fin_cases i <;> rfl
  simpa [hnode] using haug

lemma schurProductDetFormula_fin_six_of_first_four_resolvent_square
    (a : Fin 6 → Complex)
    (hinj : Function.Injective a)
    (hden : schurPairwiseDenomNonzero a)
    (hsquare :
      let b : Fin 4 → Complex := fun i => a ⟨i.val, by omega⟩
      (((a 5 - a 4) / (1 - a 4 * a 5)) +
          schurResolventScalar
            ((fun i j => schurKernel b i j) :
              Matrix (Fin 4) (Fin 4) Complex)
            b (schurResolventVector b (a 5)) (a 4)) ^ 2 =
        (schurResolventProduct (Finset.univ : Finset (Fin 4)) b (a 4) *
          schurResolventProduct (Finset.univ : Finset (Fin 4)) b (a 5) *
          schurScalarKernel (a 4) (a 5)) ^ 2)
    (_hbranch :
      let b : Fin 4 → Complex := fun i => a ⟨i.val, by omega⟩
      ((a 5 - a 4) / (1 - a 4 * a 5)) +
          schurResolventScalar
            ((fun i j => schurKernel b i j) :
              Matrix (Fin 4) (Fin 4) Complex)
            b (schurResolventVector b (a 5)) (a 4) +
          schurResolventProduct (Finset.univ : Finset (Fin 4)) b (a 4) *
          schurResolventProduct (Finset.univ : Finset (Fin 4)) b (a 5) *
          schurScalarKernel (a 4) (a 5) ≠ 0) :
    schurProductDetFormula a := by
  exact schurProductDetFormula_fin_six_of_first_four_resolvent_square'
    a hinj hden hsquare

lemma schurProductDetFormula_fin_six_of_one_add_ne_zero
    (a : Fin 6 → Complex)
    (hinj : Function.Injective a)
    (hden : schurPairwiseDenomNonzero a)
    (hunit : ∀ i, a i + 1 ≠ 0) :
    schurProductDetFormula a := by
  let b : Fin 4 → Complex := fun i => a ⟨i.val, by omega⟩
  have hb_inj : Function.Injective b := by
    intro i j hij
    exact Fin.ext (congrArg (fun x : Fin 6 => x.val) (hinj hij))
  have hb_den : schurPairwiseDenomNonzero b := by
    intro i j hij
    exact hden ⟨i.val, by omega⟩ ⟨j.val, by omega⟩
      (fun h => hij (Fin.ext (congrArg (fun x : Fin 6 => x.val) h)))
  have hnode : schurAugmentedNodeFin b (a 4) (a 5) = a := by
    ext i
    fin_cases i <;> rfl
  have hpf6 :
      schurPfaffianProductFormula
        (List.ofFn (schurAugmentedNodeFin b (a 4) (a 5))) := by
    rw [hnode]
    exact schurPfaffianProductFormula_ofFn_fin_six_of_one_add_ne_zero
      a hunit hden
  have haug :
      schurProductDetFormula (schurAugmentedNodeFin b (a 4) (a 5)) :=
    schurProductDetFormula_fin_four_append_two_of_pfaffianProduct
      b (a 4) (a 5) hb_inj hb_den hpf6
  simpa [hnode] using haug

lemma cauchyProductDetFormula_fin_six_of_injective
    (u : Fin 6 → Complex)
    (hinj : Function.Injective u)
    (hunit : ∀ i, 1 - u i ≠ 0)
    (hden : cauchyPairwiseDenomNonzero u) :
    cauchyProductDetFormula u := by
  apply cauchyProductDetFormula_of_schur_cayley
  · exact hinj
  · exact hunit
  · exact hden
  · norm_num
  · apply schurProductDetFormula_fin_six_of_one_add_ne_zero
    · exact schurCayley_comp_injective_of_injective u hunit hinj
    · intro i j hij
      exact one_sub_schurCayley_mul_ne_zero_of_cauchy
        (hunit i) (hunit j) (hden i j hij)
    · intro i
      exact schurCayley_add_one_ne_zero (u i) (hunit i)

def schurLScalar {ι : Type*} [Fintype ι] [DecidableEq ι]
    (K : Matrix ι ι Complex) (a : ι → Complex) (e : ι) (m : Nat) :
    Complex :=
  schurPowerScalar K a (Pi.single e (1 : Complex)) m

def schurInvPowerLScalar {ι : Type*} [Fintype ι] [DecidableEq ι]
    (K : Matrix ι ι Complex) (a : ι → Complex) (e : ι) : Complex :=
  dotProduct (schurInvPowerVector a) (K⁻¹.mulVec (Pi.single e (1 : Complex)))

def schurInvLeftPowerScalar {ι : Type*} [Fintype ι] [DecidableEq ι]
    (K : Matrix ι ι Complex) (a : ι → Complex) (m : Nat) : Complex :=
  dotProduct (schurInvPowerVector a) (K⁻¹.mulVec (schurPowerVector a m))

def schurInvLeftResolventScalar {ι : Type*} [Fintype ι] [DecidableEq ι]
    (K : Matrix ι ι Complex) (a : ι → Complex) (z : Complex) : Complex :=
  dotProduct (schurInvPowerVector a) (K⁻¹.mulVec (schurResolventVector a z))

def schurInvLeftRemainderScalar {ι : Type*} [Fintype ι] [DecidableEq ι]
    (K : Matrix ι ι Complex) (a : ι → Complex) (z : Complex) : Complex :=
  dotProduct (schurInvPowerVector a)
    (K⁻¹.mulVec (schurResolventExpansionRemainder a z))

def schurInvLeftResolventScalarSeries
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (K : Matrix ι ι Complex) (a : ι → Complex) : PowerSeries Complex :=
  PowerSeries.mk fun n =>
    if n = 0 then -schurInvLeftPowerScalar K a 1
    else schurInvLeftPowerScalar K a (n - 1) -
      schurInvLeftPowerScalar K a (n + 1)

lemma schurInvLeftResolventScalarSeries_coeff_zero
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (K : Matrix ι ι Complex) (a : ι → Complex) :
    PowerSeries.coeff 0 (schurInvLeftResolventScalarSeries K a) =
      -schurInvLeftPowerScalar K a 1 := by
  simp [schurInvLeftResolventScalarSeries]

lemma schurInvLeftResolventScalarSeries_coeff_two
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (K : Matrix ι ι Complex) (a : ι → Complex) :
    PowerSeries.coeff 2 (schurInvLeftResolventScalarSeries K a) =
      schurInvLeftPowerScalar K a 1 - schurInvLeftPowerScalar K a 3 := by
  norm_num [schurInvLeftResolventScalarSeries]

lemma schurLScalar_one_sub_three_eq_of_resolventScalarSeries_coeff_two
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (K : Matrix ι ι Complex) (a : ι → Complex) (e : ι)
    (F : PowerSeries Complex)
    (hseries :
      PowerSeries.coeff 2
          (schurResolventScalarSeries K a (Pi.single e (1 : Complex))) =
        PowerSeries.coeff 2 F) :
    schurLScalar K a e 1 - schurLScalar K a e 3 =
      PowerSeries.coeff 2 F := by
  rw [← hseries]
  simpa [schurLScalar] using
    (schurResolventScalarSeries_coeff_two K a (Pi.single e (1 : Complex))).symm

lemma schurInvLeftPowerScalar_one_eq_neg_coeff_of_series_coeff_zero
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (K : Matrix ι ι Complex) (a : ι → Complex) (F : PowerSeries Complex)
    (hseries :
      PowerSeries.coeff 0 (schurInvLeftResolventScalarSeries K a) =
        PowerSeries.coeff 0 F) :
    schurInvLeftPowerScalar K a 1 = -(PowerSeries.coeff 0 F) := by
  have hcoeff0 := schurInvLeftResolventScalarSeries_coeff_zero K a
  rw [hseries] at hcoeff0
  rw [hcoeff0]
  ring

lemma schurInvLeftPowerScalar_one_sub_three_eq_of_series_coeff_two
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (K : Matrix ι ι Complex) (a : ι → Complex) (F : PowerSeries Complex)
    (hseries :
      PowerSeries.coeff 2 (schurInvLeftResolventScalarSeries K a) =
        PowerSeries.coeff 2 F) :
    schurInvLeftPowerScalar K a 1 - schurInvLeftPowerScalar K a 3 =
      PowerSeries.coeff 2 F := by
  rw [← hseries]
  exact (schurInvLeftResolventScalarSeries_coeff_two K a).symm

lemma schurFactorizedDEntry_eq_invLeftScalar
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (K : Matrix ι ι Complex) (a : ι → Complex) (Delta : Complex) :
    dotProduct ((-(Delta ^ 2)) • schurInvPowerVector a)
        (K⁻¹.mulVec (schurPowerVector a 1)) =
      -(Delta ^ 2) * schurInvLeftPowerScalar K a 1 := by
  simp [schurInvLeftPowerScalar, smul_eq_mul]

lemma schurFactorizedPredEntry_eq_invLeftScalars
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (K : Matrix ι ι Complex) (a : ι → Complex) (Delta S : Complex) :
    dotProduct ((-(Delta ^ 2)) • schurInvPowerVector a)
        (K⁻¹.mulVec (schurPowerVector a 3 - S • schurPowerVector a 1)) =
      -(Delta ^ 2) *
        (schurInvLeftPowerScalar K a 3 - S * schurInvLeftPowerScalar K a 1) := by
  simp [schurInvLeftPowerScalar, Matrix.mulVec_sub, Matrix.mulVec_smul,
    dotProduct_sub, dotProduct_smul, smul_eq_mul]
  ring_nf

lemma d_formula_of_factorized_invLeftScalar
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (K : Matrix ι ι Complex) (a : ι → Complex)
    (Delta lambda tau d : Complex)
    (hd :
      d = lambda⁻¹ *
        dotProduct ((-(Delta ^ 2)) • schurInvPowerVector a)
          (K⁻¹.mulVec (schurPowerVector a 1)))
    (hM1 : schurInvLeftPowerScalar K a 1 = tau) :
    d = -(Delta ^ 2 * tau) / lambda := by
  rw [hd, schurFactorizedDEntry_eq_invLeftScalar K a Delta, hM1]
  ring_nf

lemma r_over_d_formula_of_factorized_invLeftScalars
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (K : Matrix ι ι Complex) (a : ι → Complex)
    (Delta lambda S d r : Complex)
    (hlambda : lambda ≠ 0) (hDelta : Delta ≠ 0)
    (hM1ne : schurInvLeftPowerScalar K a 1 ≠ 0)
    (hd :
      d = lambda⁻¹ *
        dotProduct ((-(Delta ^ 2)) • schurInvPowerVector a)
          (K⁻¹.mulVec (schurPowerVector a 1)))
    (hr :
      r = lambda⁻¹ *
        dotProduct ((-(Delta ^ 2)) • schurInvPowerVector a)
          (K⁻¹.mulVec (schurPowerVector a 3 - S • schurPowerVector a 1))) :
    r / d =
      1 - S +
        (schurInvLeftPowerScalar K a 3 - schurInvLeftPowerScalar K a 1) /
          schurInvLeftPowerScalar K a 1 := by
  rw [hd, hr]
  rw [schurFactorizedDEntry_eq_invLeftScalar K a Delta]
  rw [schurFactorizedPredEntry_eq_invLeftScalars K a Delta S]
  have hDeltaSq : Delta ^ 2 ≠ 0 := pow_ne_zero 2 hDelta
  field_simp [hlambda, hDeltaSq, hM1ne]
  ring_nf

def vsemirnovSchurMatrix (p n : Nat) [Fact p.Prime] (omega : Complex) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) Complex :=
  fun i j => schurKernel (fun k : Fin (n + 1) => vsemirnovA p omega k.val) i j

def vsemirnovSchurPairProduct
    (p n : Nat) [Fact p.Prime] (omega : Complex) : Complex :=
  schurPairProductFin (fun k : Fin (n + 1) => vsemirnovA p omega k.val)

def vsemirnovSchurProductDetFormula
    (p n : Nat) [Fact p.Prime] (omega : Complex) : Prop :=
  (vsemirnovSchurMatrix p n omega).det =
    vsemirnovSchurPairProduct p n omega ^ 2

lemma vsemirnovSchurScalarKernel_ne_zero_of_ne
    {p n i j : Nat} [Fact p.Prime] (omega : Complex)
    (hp : p = 2 * n + 1) (homega : IsPrimitiveRoot omega p)
    (hi : i ∈ range (n + 1)) (hj : j ∈ range (n + 1))
    (hij : i ≠ j) :
    schurScalarKernel (vsemirnovA p omega i) (vsemirnovA p omega j) ≠ 0 := by
  unfold schurScalarKernel
  have hnode : vsemirnovA p omega i ≠ vsemirnovA p omega j := by
    intro hA
    exact hij (vsemirnovA_inj_on_range omega hp homega hi hj hA)
  exact div_ne_zero (sub_ne_zero.mpr (Ne.symm hnode))
    (one_sub_vsemirnovA_mul_ne_zero_of_ne omega hp homega hi hj hij)

lemma vsemirnovSchurMatrix_eq_schurKernel_inv_nodes
    {p n : Nat} [Fact p.Prime] (omega : Complex)
    (hp : p = 2 * n + 1) (homega : IsPrimitiveRoot omega p) :
    vsemirnovSchurMatrix p n omega =
      fun i j =>
        schurKernel
          (fun k : Fin (n + 1) => (vsemirnovA p omega k.val)⁻¹) i j := by
  ext i j
  by_cases hij : i = j
  · subst j
    simp [vsemirnovSchurMatrix, schurKernel]
  · have hival : i.val ∈ range (n + 1) := mem_range.mpr i.isLt
    have hjval : j.val ∈ range (n + 1) := mem_range.mpr j.isLt
    have hival0 : vsemirnovA p omega i.val ≠ 0 :=
      vsemirnovA_ne_zero_of_mem_range omega hp homega hival
    have hjval0 : vsemirnovA p omega j.val ≠ 0 :=
      vsemirnovA_ne_zero_of_mem_range omega hp homega hjval
    have hval_ne : i.val ≠ j.val := by
      intro hval
      exact hij (Fin.ext hval)
    have hden :
        1 - vsemirnovA p omega i.val * vsemirnovA p omega j.val ≠ 0 :=
      one_sub_vsemirnovA_mul_ne_zero_of_ne omega hp homega hival hjval hval_ne
    simpa [vsemirnovSchurMatrix] using
      (schurKernel_inv_nodes
        (fun k : Fin (n + 1) => vsemirnovA p omega k.val)
        i j hival0 hjval0 hden).symm

lemma vsemirnovSchurPairwiseDenomNonzero_of_injective
    {p n m : Nat} [Fact p.Prime] (omega : Complex)
    (hp : p = 2 * n + 1) (homega : IsPrimitiveRoot omega p)
    (idx : Fin m → Nat)
    (hmem : ∀ k, idx k ∈ range (n + 1))
    (hinj : Function.Injective idx) :
    schurPairwiseDenomNonzero
      (fun k : Fin m => vsemirnovA p omega (idx k)) := by
  intro i j hij
  apply one_sub_vsemirnovA_mul_ne_zero_of_ne omega hp homega
  · exact hmem i
  · exact hmem j
  · intro hidx
    exact hij (hinj hidx)

lemma vsemirnovA_comp_one_add_ne_zero
    {p n m : Nat} [Fact p.Prime] (omega : Complex)
    (hp : p = 2 * n + 1) (homega : IsPrimitiveRoot omega p)
    (idx : Fin m → Nat)
    (hmem : ∀ k, idx k ∈ range (n + 1)) :
    ∀ k, vsemirnovA p omega (idx k) + 1 ≠ 0 := by
  intro k
  simpa [add_comm] using
    one_add_vsemirnovA_ne_zero_of_mem_range omega hp homega (hmem k)

lemma vsemirnovA_comp_injective_of_injective
    {p n m : Nat} [Fact p.Prime] (omega : Complex)
    (hp : p = 2 * n + 1) (homega : IsPrimitiveRoot omega p)
    (idx : Fin m → Nat)
    (hmem : ∀ k, idx k ∈ range (n + 1))
    (hinj : Function.Injective idx) :
    Function.Injective (fun k : Fin m => vsemirnovA p omega (idx k)) := by
  intro i j hA
  exact hinj (vsemirnovA_inj_on_range omega hp homega
    (hmem i) (hmem j) hA)

lemma vsemirnovSchurPairProduct_inv_nodes
    {p n : Nat} [Fact p.Prime] (omega : Complex)
    (hp : p = 2 * n + 1) (homega : IsPrimitiveRoot omega p) :
    schurPairProductFin
        (fun k : Fin (n + 1) => (vsemirnovA p omega k.val)⁻¹) =
      vsemirnovSchurPairProduct p n omega := by
  unfold vsemirnovSchurPairProduct
  apply schurPairProductFin_inv_nodes
  · intro i
    exact vsemirnovA_ne_zero_of_mem_range omega hp homega (mem_range.mpr i.isLt)
  · exact vsemirnovA_comp_injective_of_injective omega hp homega
      (fun k : Fin (n + 1) => k.val)
      (fun k => mem_range.mpr k.isLt)
      (by
        intro i j hval
        exact Fin.ext hval)
  · exact vsemirnovSchurPairwiseDenomNonzero_of_injective omega hp homega
      (fun k : Fin (n + 1) => k.val)
      (fun k => mem_range.mpr k.isLt)
      (by
        intro i j hval
        exact Fin.ext hval)

lemma vsemirnovCauchyPfaffianProductFormula_neg_cayley_initial
    {p n : Nat} [Fact p.Prime] (omega : Complex)
    (hp : p = 2 * n + 1) (homega : IsPrimitiveRoot omega p)
    (heven : Even (n + 1)) :
    cauchyPfaffianProductFormula
      (List.ofFn (fun k : Fin (n + 1) =>
        schurNegCayley (vsemirnovA p omega k.val))) := by
  let idx : Fin n → Nat := fun k => k.succ.val
  have hmem : ∀ k : Fin n, idx k ∈ range (n + 1) := by
    intro k
    exact mem_range.mpr k.succ.isLt
  have hidxinj : Function.Injective idx := by
    intro i j h
    exact Fin.succ_injective n (Fin.ext h)
  have hunit : ∀ k : Fin n, vsemirnovA p omega (idx k) + 1 ≠ 0 :=
    vsemirnovA_comp_one_add_ne_zero omega hp homega idx hmem
  apply cauchyPfaffianProductFormula_ofFn_zero_cons
  · norm_num [schurNegCayley, vsemirnovA]
  · exact Nat.not_even_iff_odd.mp (Nat.even_add_one.mp (by simpa using heven))
  · exact schurNegCayley_comp_injective_of_injective
      (fun k : Fin n => vsemirnovA p omega (idx k)) hunit
      (vsemirnovA_comp_injective_of_injective omega hp homega idx hmem hidxinj)
  · intro k
    exact schurNegCayley_ne_zero (vsemirnovA p omega (idx k)) (hunit k)
      (one_sub_vsemirnovA_ne_zero_of_ne_zero omega hp homega (hmem k) (by simp [idx]))
  · exact schurNegCayley_pairwiseDenomNonzero
      (fun k : Fin n => vsemirnovA p omega (idx k)) hunit
      (vsemirnovSchurPairwiseDenomNonzero_of_injective omega hp homega
        idx hmem hidxinj)

lemma vsemirnovSchurProductDetFormula_inv_nodes_of_product_det_formula
    {p n : Nat} [Fact p.Prime] (omega : Complex)
    (hp : p = 2 * n + 1) (homega : IsPrimitiveRoot omega p)
    (hbase : vsemirnovSchurProductDetFormula p n omega) :
    (vsemirnovSchurMatrix p n omega).det =
      schurPairProductFin
        (fun k : Fin (n + 1) => (vsemirnovA p omega k.val)⁻¹) ^ 2 := by
  rw [vsemirnovSchurPairProduct_inv_nodes omega hp homega]
  simpa [vsemirnovSchurProductDetFormula] using hbase

lemma vsemirnovSchurPfaffianProductFormula_of_cauchy_neg_cayley
    {p n m : Nat} [Fact p.Prime] (omega : Complex)
    (hp : p = 2 * n + 1) (homega : IsPrimitiveRoot omega p)
    (idx : Fin m → Nat)
    (hmem : ∀ k, idx k ∈ range (n + 1))
    (hinj : Function.Injective idx)
    (heven : Even m)
    (hcauchy :
      cauchyPfaffianProductFormula
        (List.ofFn (fun k : Fin m =>
          schurNegCayley (vsemirnovA p omega (idx k))))) :
    schurPfaffianProductFormula
      (List.ofFn (fun k : Fin m => vsemirnovA p omega (idx k))) := by
  apply schurPfaffianProductFormula_ofFn_of_cauchy_neg_cayley
  · exact vsemirnovA_comp_injective_of_injective omega hp homega idx hmem hinj
  · exact vsemirnovA_comp_one_add_ne_zero omega hp homega idx hmem
  · exact vsemirnovSchurPairwiseDenomNonzero_of_injective
      omega hp homega idx hmem hinj
  · exact heven
  · exact hcauchy

lemma vsemirnovSchurPfaffianProductFormula_initial_of_cauchy_neg_cayley
    {p n : Nat} [Fact p.Prime] (omega : Complex)
    (hp : p = 2 * n + 1) (homega : IsPrimitiveRoot omega p)
    (heven : Even (n + 1))
    (hcauchy :
      cauchyPfaffianProductFormula
        (List.ofFn (fun k : Fin (n + 1) =>
          schurNegCayley (vsemirnovA p omega k.val)))) :
    schurPfaffianProductFormula
      (List.ofFn (fun k : Fin (n + 1) => vsemirnovA p omega k.val)) := by
  apply schurPfaffianProductFormula_ofFn_of_cauchy_neg_cayley
  · exact vsemirnovA_comp_injective_of_injective omega hp homega
      (fun k : Fin (n + 1) => k.val)
      (by
        intro k
        exact mem_range.mpr k.isLt)
      (fun _ _ h => Fin.ext h)
  · exact vsemirnovA_comp_one_add_ne_zero omega hp homega
      (fun k : Fin (n + 1) => k.val)
      (by
        intro k
        exact mem_range.mpr k.isLt)
  · exact vsemirnovSchurPairwiseDenomNonzero_of_injective omega hp homega
      (fun k : Fin (n + 1) => k.val)
      (by
        intro k
        exact mem_range.mpr k.isLt)
      (fun _ _ h => Fin.ext h)
  · exact heven
  · exact hcauchy

lemma vsemirnovSchurPfaffianProductFormula_initial
    {p n : Nat} [Fact p.Prime] (omega : Complex)
    (hp : p = 2 * n + 1) (homega : IsPrimitiveRoot omega p)
    (heven : Even (n + 1)) :
    schurPfaffianProductFormula
      (List.ofFn (fun k : Fin (n + 1) => vsemirnovA p omega k.val)) :=
  vsemirnovSchurPfaffianProductFormula_initial_of_cauchy_neg_cayley
    omega hp homega heven
    (vsemirnovCauchyPfaffianProductFormula_neg_cayley_initial
      omega hp homega heven)

lemma vsemirnovSchurPfaffianProductFormula_augmented_zero_neg_one
    {p n : Nat} [Fact p.Prime] (omega : Complex)
    (hp : p = 2 * n + 1) (homega : IsPrimitiveRoot omega p)
    (heven : Even (n + 1)) :
    schurPfaffianProductFormula
      (List.ofFn
        (schurAugmentedNodeFin
          (fun k : Fin (n + 1) => vsemirnovA p omega k.val) 0 (-1))) := by
  apply schurPfaffianProductFormula_augmented_zero_neg_one_of_even_base
  · simp [vsemirnovA]
  · exact heven
  · exact vsemirnovA_comp_injective_of_injective omega hp homega
      (fun k : Fin (n + 1) => k.val)
      (fun k => mem_range.mpr k.isLt)
      (fun _ _ h => Fin.ext h)
  · intro i
    exact vsemirnovA_ne_zero_of_mem_range omega hp homega
      (mem_range.mpr i.isLt)
  · intro i
    exact vsemirnovA_ne_neg_one_of_mem_range omega hp homega
      (mem_range.mpr i.isLt)
  · exact vsemirnovSchurPairwiseDenomNonzero_of_injective omega hp homega
      (fun k : Fin (n + 1) => k.val)
      (fun k => mem_range.mpr k.isLt)
      (fun _ _ h => Fin.ext h)

lemma vsemirnovSchurPfaffianProductFormula_augmented_zero_neg_one_half
    {p : Nat} [Fact p.Prime] (omega : Complex)
    (hp4 : p % 4 = 3) (homega : IsPrimitiveRoot omega p) :
    schurPfaffianProductFormula
      (List.ofFn
        (schurAugmentedNodeFin
          (fun k : Fin (p / 2 + 1) => vsemirnovA p omega k.val) 0 (-1))) :=
  vsemirnovSchurPfaffianProductFormula_augmented_zero_neg_one
    (p := p) (n := p / 2) omega
    (eq_two_mul_half_add_one_of_mod_four_eq_three hp4)
    homega (even_half_add_one_of_mod_four_eq_three hp4)

lemma vsemirnovSchurPfaffianProductFormula_inv_augmented_zero_neg_one
    {p n : Nat} [Fact p.Prime] (omega : Complex)
    (hp : p = 2 * n + 1) (homega : IsPrimitiveRoot omega p)
    (heven : Even (n + 1)) :
    schurPfaffianProductFormula
      (List.ofFn
        (schurAugmentedNodeFin
          (fun k : Fin (n + 1) => (vsemirnovA p omega k.val)⁻¹) 0 (-1))) := by
  apply schurPfaffianProductFormula_augmented_zero_neg_one_of_even_base
  · simp [vsemirnovA]
  · exact heven
  · have hbase_inj :
        Function.Injective
          (fun k : Fin (n + 1) => vsemirnovA p omega k.val) :=
      vsemirnovA_comp_injective_of_injective omega hp homega
        (fun k : Fin (n + 1) => k.val)
        (fun k => mem_range.mpr k.isLt)
        (fun _ _ h => Fin.ext h)
    intro i j hij
    apply hbase_inj
    simpa using congrArg (fun z : Complex => z⁻¹) hij
  · intro i
    exact inv_ne_zero
      (vsemirnovA_ne_zero_of_mem_range omega hp homega
        (mem_range.mpr i.isLt))
  · intro i hneg
    have hbase_neg : vsemirnovA p omega i.val = -1 := by
      simpa using congrArg (fun z : Complex => z⁻¹) hneg
    exact vsemirnovA_ne_neg_one_of_mem_range omega hp homega
      (mem_range.mpr i.isLt) hbase_neg
  · apply schurPairwiseDenomNonzero_inv_nodes
    · intro i
      exact vsemirnovA_ne_zero_of_mem_range omega hp homega
        (mem_range.mpr i.isLt)
    · exact vsemirnovSchurPairwiseDenomNonzero_of_injective omega hp homega
        (fun k : Fin (n + 1) => k.val)
        (fun k => mem_range.mpr k.isLt)
        (fun _ _ h => Fin.ext h)

lemma vsemirnovSchurPfaffianProductFormula_inv_augmented_zero_neg_one_half
    {p : Nat} [Fact p.Prime] (omega : Complex)
    (hp4 : p % 4 = 3) (homega : IsPrimitiveRoot omega p) :
    schurPfaffianProductFormula
      (List.ofFn
        (schurAugmentedNodeFin
          (fun k : Fin (p / 2 + 1) => (vsemirnovA p omega k.val)⁻¹) 0 (-1))) :=
  vsemirnovSchurPfaffianProductFormula_inv_augmented_zero_neg_one
    (p := p) (n := p / 2) omega
    (eq_two_mul_half_add_one_of_mod_four_eq_three hp4)
    homega (even_half_add_one_of_mod_four_eq_three hp4)

lemma vsemirnovSchurProductDetFormula_of_cauchy_neg_cayley
    {p n m : Nat} [Fact p.Prime] (omega : Complex)
    (hp : p = 2 * n + 1) (homega : IsPrimitiveRoot omega p)
    (idx : Fin m → Nat)
    (hmem : ∀ k, idx k ∈ range (n + 1))
    (hinj : Function.Injective idx)
    (heven : Even m)
    (hcauchy :
      cauchyProductDetFormula
        (fun k : Fin m => schurNegCayley (vsemirnovA p omega (idx k)))) :
    schurProductDetFormula
      (fun k : Fin m => vsemirnovA p omega (idx k)) := by
  apply schurProductDetFormula_of_cauchy_neg_cayley
  · exact vsemirnovA_comp_injective_of_injective omega hp homega idx hmem hinj
  · exact vsemirnovA_comp_one_add_ne_zero omega hp homega idx hmem
  · exact vsemirnovSchurPairwiseDenomNonzero_of_injective
      omega hp homega idx hmem hinj
  · exact heven
  · exact hcauchy

lemma vsemirnovSchurProductDetFormula_initial_of_cauchy_neg_cayley
    {p n : Nat} [Fact p.Prime] (omega : Complex)
    (hp : p = 2 * n + 1) (homega : IsPrimitiveRoot omega p)
    (heven : Even (n + 1))
    (hcauchy :
      cauchyProductDetFormula
        (fun k : Fin (n + 1) => schurNegCayley (vsemirnovA p omega k.val))) :
    vsemirnovSchurProductDetFormula p n omega := by
  have hschur :
      schurProductDetFormula
        (fun k : Fin (n + 1) => vsemirnovA p omega k.val) := by
    apply schurProductDetFormula_of_cauchy_neg_cayley
    · exact vsemirnovA_comp_injective_of_injective omega hp homega
        (fun k : Fin (n + 1) => k.val)
        (by
          intro k
          exact mem_range.mpr k.isLt)
        (fun _ _ h => Fin.ext h)
    · exact vsemirnovA_comp_one_add_ne_zero omega hp homega
        (fun k : Fin (n + 1) => k.val)
        (by
          intro k
          exact mem_range.mpr k.isLt)
    · exact vsemirnovSchurPairwiseDenomNonzero_of_injective omega hp homega
        (fun k : Fin (n + 1) => k.val)
        (by
          intro k
          exact mem_range.mpr k.isLt)
        (fun _ _ h => Fin.ext h)
    · exact heven
    · exact hcauchy
  simpa [vsemirnovSchurProductDetFormula, vsemirnovSchurMatrix,
    vsemirnovSchurPairProduct, schurProductDetFormula] using hschur

lemma vsemirnovSchurProductDetFormula_of_pfaffianSquare
    {p m : Nat} [Fact p.Prime] (omega : Complex)
    (idx : Fin m → Nat)
    (hdet :
      schurPfaffianSquareDetFormula
        (fun k : Fin m => vsemirnovA p omega (idx k)))
    (hpf :
      schurPfaffianProductFormula
        (List.ofFn (fun k : Fin m => vsemirnovA p omega (idx k)))) :
    schurProductDetFormula
      (fun k : Fin m => vsemirnovA p omega (idx k)) := by
  exact schurProductDetFormula_of_pfaffianSquare
    (fun k : Fin m => vsemirnovA p omega (idx k)) hdet hpf

lemma vsemirnovSchurProductDetFormula_initial_of_pfaffianSquare
    {p n : Nat} [Fact p.Prime] (omega : Complex)
    (hdet :
      schurPfaffianSquareDetFormula
        (fun k : Fin (n + 1) => vsemirnovA p omega k.val))
    (hpf :
      schurPfaffianProductFormula
        (List.ofFn (fun k : Fin (n + 1) => vsemirnovA p omega k.val))) :
    vsemirnovSchurProductDetFormula p n omega := by
  have hschur :
      schurProductDetFormula
        (fun k : Fin (n + 1) => vsemirnovA p omega k.val) := by
    exact schurProductDetFormula_of_pfaffianSquare
      (fun k : Fin (n + 1) => vsemirnovA p omega k.val) hdet hpf
  simpa [vsemirnovSchurProductDetFormula, vsemirnovSchurMatrix,
    vsemirnovSchurPairProduct, schurProductDetFormula] using hschur

lemma vsemirnovSchurProductDetFormula_initial_of_pfaffianSquare_auto
    {p n : Nat} [Fact p.Prime] (omega : Complex)
    (hp : p = 2 * n + 1) (homega : IsPrimitiveRoot omega p)
    (heven : Even (n + 1))
    (hdet :
      schurPfaffianSquareDetFormula
        (fun k : Fin (n + 1) => vsemirnovA p omega k.val)) :
    vsemirnovSchurProductDetFormula p n omega :=
  vsemirnovSchurProductDetFormula_initial_of_pfaffianSquare
    (omega := omega) hdet
    (vsemirnovSchurPfaffianProductFormula_initial omega hp homega heven)

lemma vsemirnovSchurPfaffianSquareDetFormula_initial_of_product_det
    {p n : Nat} [Fact p.Prime] (omega : Complex)
    (hp : p = 2 * n + 1) (homega : IsPrimitiveRoot omega p)
    (heven : Even (n + 1))
    (hdet : vsemirnovSchurProductDetFormula p n omega) :
    schurPfaffianSquareDetFormula
      (fun k : Fin (n + 1) => vsemirnovA p omega k.val) := by
  apply schurPfaffianSquareDetFormula_of_productDet
  · simpa [vsemirnovSchurProductDetFormula, vsemirnovSchurMatrix,
      vsemirnovSchurPairProduct, schurProductDetFormula] using hdet
  · exact vsemirnovSchurPfaffianProductFormula_initial omega hp homega heven

lemma vsemirnovSchurPfaffianSquareDetFormula_augmented_zero_neg_one_of_product_det
    {p n : Nat} [Fact p.Prime] (omega : Complex)
    (hp : p = 2 * n + 1) (homega : IsPrimitiveRoot omega p)
    (heven : Even (n + 1))
    (hdet :
      schurProductDetFormula
        (schurAugmentedNodeFin
          (fun k : Fin (n + 1) => vsemirnovA p omega k.val) 0 (-1))) :
    schurPfaffianSquareDetFormula
      (schurAugmentedNodeFin
        (fun k : Fin (n + 1) => vsemirnovA p omega k.val) 0 (-1)) := by
  exact schurPfaffianSquareDetFormula_of_productDet
    (schurAugmentedNodeFin
      (fun k : Fin (n + 1) => vsemirnovA p omega k.val) 0 (-1))
    hdet
    (vsemirnovSchurPfaffianProductFormula_augmented_zero_neg_one
      omega hp homega heven)

lemma vsemirnovSchurPfaffianSquareDetFormula_augmented_zero_neg_one_half_of_product_det
    {p : Nat} [Fact p.Prime] (omega : Complex)
    (hp4 : p % 4 = 3) (homega : IsPrimitiveRoot omega p)
    (hdet :
      schurProductDetFormula
        (schurAugmentedNodeFin
          (fun k : Fin (p / 2 + 1) => vsemirnovA p omega k.val) 0 (-1))) :
    schurPfaffianSquareDetFormula
      (schurAugmentedNodeFin
        (fun k : Fin (p / 2 + 1) => vsemirnovA p omega k.val) 0 (-1)) :=
  vsemirnovSchurPfaffianSquareDetFormula_augmented_zero_neg_one_of_product_det
    (p := p) (n := p / 2) omega
    (eq_two_mul_half_add_one_of_mod_four_eq_three hp4)
    homega (even_half_add_one_of_mod_four_eq_three hp4) hdet

lemma vsemirnovSchurPfaffianSquareDetFormula_inv_augmented_zero_neg_one_of_product_det
    {p n : Nat} [Fact p.Prime] (omega : Complex)
    (hp : p = 2 * n + 1) (homega : IsPrimitiveRoot omega p)
    (heven : Even (n + 1))
    (hdet :
      schurProductDetFormula
        (schurAugmentedNodeFin
          (fun k : Fin (n + 1) => (vsemirnovA p omega k.val)⁻¹) 0 (-1))) :
    schurPfaffianSquareDetFormula
      (schurAugmentedNodeFin
        (fun k : Fin (n + 1) => (vsemirnovA p omega k.val)⁻¹) 0 (-1)) := by
  exact schurPfaffianSquareDetFormula_of_productDet
    (schurAugmentedNodeFin
      (fun k : Fin (n + 1) => (vsemirnovA p omega k.val)⁻¹) 0 (-1))
    hdet
    (vsemirnovSchurPfaffianProductFormula_inv_augmented_zero_neg_one
      omega hp homega heven)

lemma vsemirnovSchurPfaffianSquareDetFormula_inv_augmented_zero_neg_one_half_of_product_det
    {p : Nat} [Fact p.Prime] (omega : Complex)
    (hp4 : p % 4 = 3) (homega : IsPrimitiveRoot omega p)
    (hdet :
      schurProductDetFormula
        (schurAugmentedNodeFin
          (fun k : Fin (p / 2 + 1) => (vsemirnovA p omega k.val)⁻¹) 0 (-1))) :
    schurPfaffianSquareDetFormula
      (schurAugmentedNodeFin
        (fun k : Fin (p / 2 + 1) => (vsemirnovA p omega k.val)⁻¹) 0 (-1)) :=
  vsemirnovSchurPfaffianSquareDetFormula_inv_augmented_zero_neg_one_of_product_det
    (p := p) (n := p / 2) omega
    (eq_two_mul_half_add_one_of_mod_four_eq_three hp4)
    homega (even_half_add_one_of_mod_four_eq_three hp4) hdet

lemma vsemirnovCauchyProductDetFormula_neg_cayley_of_pfaffianSquare
    {p m : Nat} [Fact p.Prime] (omega : Complex)
    (idx : Fin m → Nat)
    (hdet :
      cauchyPfaffianSquareDetFormula
        (fun k : Fin m => schurNegCayley (vsemirnovA p omega (idx k))))
    (hpf :
      cauchyPfaffianProductFormula
        (List.ofFn (fun k : Fin m =>
          schurNegCayley (vsemirnovA p omega (idx k))))) :
    cauchyProductDetFormula
      (fun k : Fin m => schurNegCayley (vsemirnovA p omega (idx k))) := by
  exact cauchyProductDetFormula_of_pfaffianSquare
    (fun k : Fin m => schurNegCayley (vsemirnovA p omega (idx k))) hdet hpf

lemma vsemirnovSchurProductDetFormula_of_cauchy_neg_cayley_pfaffianSquare
    {p n m : Nat} [Fact p.Prime] (omega : Complex)
    (hp : p = 2 * n + 1) (homega : IsPrimitiveRoot omega p)
    (idx : Fin m → Nat)
    (hmem : ∀ k, idx k ∈ range (n + 1))
    (hinj : Function.Injective idx)
    (heven : Even m)
    (hdet :
      cauchyPfaffianSquareDetFormula
        (fun k : Fin m => schurNegCayley (vsemirnovA p omega (idx k))))
    (hpf :
      cauchyPfaffianProductFormula
        (List.ofFn (fun k : Fin m =>
          schurNegCayley (vsemirnovA p omega (idx k))))) :
    schurProductDetFormula
      (fun k : Fin m => vsemirnovA p omega (idx k)) := by
  apply vsemirnovSchurProductDetFormula_of_cauchy_neg_cayley
    (omega := omega) hp homega idx hmem hinj heven
  exact vsemirnovCauchyProductDetFormula_neg_cayley_of_pfaffianSquare
    (omega := omega) idx hdet hpf

lemma vsemirnovSchurProductDetFormula_initial_of_cauchy_neg_cayley_pfaffianSquare
    {p n : Nat} [Fact p.Prime] (omega : Complex)
    (hp : p = 2 * n + 1) (homega : IsPrimitiveRoot omega p)
    (heven : Even (n + 1))
    (hdet :
      cauchyPfaffianSquareDetFormula
        (fun k : Fin (n + 1) => schurNegCayley (vsemirnovA p omega k.val)))
    (hpf :
      cauchyPfaffianProductFormula
        (List.ofFn (fun k : Fin (n + 1) =>
          schurNegCayley (vsemirnovA p omega k.val)))) :
    vsemirnovSchurProductDetFormula p n omega := by
  apply vsemirnovSchurProductDetFormula_initial_of_cauchy_neg_cayley
    (omega := omega) hp homega heven
  exact cauchyProductDetFormula_of_pfaffianSquare
    (fun k : Fin (n + 1) => schurNegCayley (vsemirnovA p omega k.val)) hdet hpf

lemma vsemirnovCauchyProductDetFormula_neg_cayley_fin_six_of_injective
    {p n : Nat} [Fact p.Prime] (omega : Complex)
    (hp : p = 2 * n + 1) (homega : IsPrimitiveRoot omega p)
    (idx : Fin 6 → Nat)
    (hmem : ∀ k, idx k ∈ range (n + 1))
    (hinj : Function.Injective idx) :
    cauchyProductDetFormula
      (fun k : Fin 6 => schurNegCayley (vsemirnovA p omega (idx k))) := by
  apply cauchyProductDetFormula_fin_six_of_injective
  · exact schurNegCayley_comp_injective_of_injective
      (fun k : Fin 6 => vsemirnovA p omega (idx k))
      (vsemirnovA_comp_one_add_ne_zero omega hp homega idx hmem)
      (vsemirnovA_comp_injective_of_injective omega hp homega idx hmem hinj)
  · intro k
    exact sub_ne_zero.mpr
      (Ne.symm (schurNegCayley_ne_one
        (vsemirnovA p omega (idx k))
        ((vsemirnovA_comp_one_add_ne_zero omega hp homega idx hmem) k)))
  · exact schurNegCayley_pairwiseDenomNonzero
      (fun k : Fin 6 => vsemirnovA p omega (idx k))
      (vsemirnovA_comp_one_add_ne_zero omega hp homega idx hmem)
      (vsemirnovSchurPairwiseDenomNonzero_of_injective
        omega hp homega idx hmem hinj)

lemma vsemirnovCauchyProductDetFormula_neg_cayley_fin_six_initial
    {p n : Nat} [Fact p.Prime] (omega : Complex)
    (hp : p = 2 * n + 1) (homega : IsPrimitiveRoot omega p)
    (hn5 : 5 ≤ n) :
    cauchyProductDetFormula
      (fun k : Fin 6 => schurNegCayley (vsemirnovA p omega k.val)) := by
  apply vsemirnovCauchyProductDetFormula_neg_cayley_fin_six_of_injective
    (p := p) (n := n) omega hp homega (fun k : Fin 6 => k.val)
  · intro k
    simp [mem_range]
    omega
  · exact fun _ _ h => Fin.ext h

lemma vsemirnovSchurPfaffianProductFormula_fin_six_of_injective
    {p n : Nat} [Fact p.Prime] (omega : Complex)
    (hp : p = 2 * n + 1) (homega : IsPrimitiveRoot omega p)
    (idx : Fin 6 → Nat)
    (hmem : ∀ k, idx k ∈ range (n + 1))
    (hinj : Function.Injective idx) :
    schurPfaffianProductFormula
      (List.ofFn (fun k : Fin 6 => vsemirnovA p omega (idx k))) := by
  apply schurPfaffianProductFormula_ofFn_fin_six_of_one_add_ne_zero
  · exact vsemirnovA_comp_one_add_ne_zero omega hp homega idx hmem
  · exact vsemirnovSchurPairwiseDenomNonzero_of_injective
      omega hp homega idx hmem hinj

lemma vsemirnovSchurPfaffianProductFormula_fin_six_initial
    {p n : Nat} [Fact p.Prime] (omega : Complex)
    (hp : p = 2 * n + 1) (homega : IsPrimitiveRoot omega p)
    (hn5 : 5 ≤ n) :
    schurPfaffianProductFormula
      (List.ofFn (fun k : Fin 6 => vsemirnovA p omega k.val)) := by
  apply vsemirnovSchurPfaffianProductFormula_fin_six_of_injective
    (p := p) (n := n) omega hp homega (fun k : Fin 6 => k.val)
  · intro k
    simp [mem_range]
    omega
  · exact fun _ _ h => Fin.ext h

lemma vsemirnovSchurProductDetFormula_fin_six_of_injective
    {p n : Nat} [Fact p.Prime] (omega : Complex)
    (hp : p = 2 * n + 1) (homega : IsPrimitiveRoot omega p)
    (idx : Fin 6 → Nat)
    (hmem : ∀ k, idx k ∈ range (n + 1))
    (hinj : Function.Injective idx) :
    schurProductDetFormula
      (fun k : Fin 6 => vsemirnovA p omega (idx k)) := by
  apply schurProductDetFormula_fin_six_of_one_add_ne_zero
  · exact vsemirnovA_comp_injective_of_injective omega hp homega idx hmem hinj
  · exact vsemirnovSchurPairwiseDenomNonzero_of_injective
      omega hp homega idx hmem hinj
  · exact vsemirnovA_comp_one_add_ne_zero omega hp homega idx hmem

lemma vsemirnovSchurProductDetFormula_fin_six_initial
    {p n : Nat} [Fact p.Prime] (omega : Complex)
    (hp : p = 2 * n + 1) (homega : IsPrimitiveRoot omega p)
    (hn5 : 5 ≤ n) :
    schurProductDetFormula
      (fun k : Fin 6 => vsemirnovA p omega k.val) := by
  apply vsemirnovSchurProductDetFormula_fin_six_of_injective
    (p := p) (n := n) omega hp homega (fun k : Fin 6 => k.val)
  · intro k
    simp [mem_range]
    omega
  · exact fun _ _ h => Fin.ext h

lemma vsemirnovSchurPairProductFin_ne_zero_of_injective
    {p n m : Nat} [Fact p.Prime] (omega : Complex)
    (hp : p = 2 * n + 1) (homega : IsPrimitiveRoot omega p)
    (idx : Fin m → Nat)
    (hmem : ∀ k, idx k ∈ range (n + 1))
    (hinj : Function.Injective idx) :
    schurPairProductFin
      (fun k : Fin m => vsemirnovA p omega (idx k)) ≠ 0 :=
  schurPairProductFin_ne_zero_of_injective_pairwise
    (fun k : Fin m => vsemirnovA p omega (idx k))
    (vsemirnovA_comp_injective_of_injective omega hp homega idx hmem hinj)
    (vsemirnovSchurPairwiseDenomNonzero_of_injective
      omega hp homega idx hmem hinj)

lemma vsemirnovSchurPairProduct_ne_zero
    {p n : Nat} [Fact p.Prime] (omega : Complex)
    (hp : p = 2 * n + 1) (homega : IsPrimitiveRoot omega p) :
    vsemirnovSchurPairProduct p n omega ≠ 0 := by
  simpa [vsemirnovSchurPairProduct] using
    vsemirnovSchurPairProductFin_ne_zero_of_injective
      (p := p) (n := n) (m := n + 1) omega hp homega
      (fun k : Fin (n + 1) => k.val)
      (fun k => mem_range.mpr k.isLt)
      (fun _ _ h => Fin.ext h)

lemma vsemirnovSchurMatrix_det_ne_zero_of_product_formula
    {p n : Nat} [Fact p.Prime] (omega : Complex)
    (hp : p = 2 * n + 1) (homega : IsPrimitiveRoot omega p)
    (hformula : vsemirnovSchurProductDetFormula p n omega) :
    (vsemirnovSchurMatrix p n omega).det ≠ 0 := by
  rw [hformula]
  exact pow_ne_zero 2 (vsemirnovSchurPairProduct_ne_zero omega hp homega)

lemma vsemirnovSchurMatrix_det_ne_zero_of_pfaffianSquare_auto
    {p n : Nat} [Fact p.Prime] (omega : Complex)
    (hp : p = 2 * n + 1) (homega : IsPrimitiveRoot omega p)
    (heven : Even (n + 1))
    (hdet :
      schurPfaffianSquareDetFormula
        (fun k : Fin (n + 1) => vsemirnovA p omega k.val)) :
    (vsemirnovSchurMatrix p n omega).det ≠ 0 :=
  vsemirnovSchurMatrix_det_ne_zero_of_product_formula omega hp homega
    (vsemirnovSchurProductDetFormula_initial_of_pfaffianSquare_auto
      omega hp homega heven hdet)

lemma vsemirnovSchurProductDetFormula_fin_four_of_injective
    {p n : Nat} [Fact p.Prime] (omega : Complex)
    (hp : p = 2 * n + 1) (homega : IsPrimitiveRoot omega p)
    (idx : Fin 4 → Nat)
    (hmem : ∀ k, idx k ∈ range (n + 1))
    (hinj : Function.Injective idx) :
    schurProductDetFormula
      (fun k : Fin 4 => vsemirnovA p omega (idx k)) := by
  let a : Fin 4 → Complex := fun k => vsemirnovA p omega (idx k)
  apply schurProductDetFormula_fin_four_of_injective a
  · exact vsemirnovA_comp_injective_of_injective omega hp homega idx hmem hinj
  · exact vsemirnovSchurPairwiseDenomNonzero_of_injective
      omega hp homega idx hmem hinj

lemma vsemirnovSchurProductDetFormula_fin_four
    {p n : Nat} [Fact p.Prime] (omega : Complex)
    (hp : p = 2 * n + 1) (homega : IsPrimitiveRoot omega p)
    (hn3 : 3 ≤ n) :
    schurProductDetFormula
      (fun k : Fin 4 => vsemirnovA p omega k.val) := by
  apply vsemirnovSchurProductDetFormula_fin_four_of_injective
    (p := p) (n := n) omega hp homega (fun k : Fin 4 => k.val)
  · intro k
    simp [mem_range]
    omega
  · exact fun _ _ h => Fin.ext h

lemma vsemirnovSchurProductDetFormula_fin_four_append_two_of_resolvent_identity
    {p n : Nat} [Fact p.Prime] (omega z w : Complex)
    (hp : p = 2 * n + 1) (homega : IsPrimitiveRoot omega p)
    (idx : Fin 4 → Nat)
    (hmem : ∀ k, idx k ∈ range (n + 1))
    (hinj : Function.Injective idx)
    (hres :
      ((w - z) / (1 - z * w)) +
          schurResolventScalar
            ((fun i j =>
              schurKernel
                (fun k : Fin 4 => vsemirnovA p omega (idx k)) i j) :
              Matrix (Fin 4) (Fin 4) Complex)
            (fun k : Fin 4 => vsemirnovA p omega (idx k))
            (schurResolventVector
              (fun k : Fin 4 => vsemirnovA p omega (idx k)) w) z =
        schurResolventProduct (Finset.univ : Finset (Fin 4))
            (fun k : Fin 4 => vsemirnovA p omega (idx k)) z *
          schurResolventProduct (Finset.univ : Finset (Fin 4))
            (fun k : Fin 4 => vsemirnovA p omega (idx k)) w *
          schurScalarKernel z w) :
    schurProductDetFormula
      (schurAugmentedNodeFin
        (fun k : Fin 4 => vsemirnovA p omega (idx k)) z w) := by
  apply schurProductDetFormula_fin_four_append_two_of_resolvent_identity
  · exact vsemirnovA_comp_injective_of_injective omega hp homega idx hmem hinj
  · exact vsemirnovSchurPairwiseDenomNonzero_of_injective
      omega hp homega idx hmem hinj
  · exact hres

lemma vsemirnovSchurProductDetFormula_fin_four_append_two_of_resolvent_square'
    {p n : Nat} [Fact p.Prime] (omega z w : Complex)
    (hp : p = 2 * n + 1) (homega : IsPrimitiveRoot omega p)
    (idx : Fin 4 → Nat)
    (hmem : ∀ k, idx k ∈ range (n + 1))
    (hinj : Function.Injective idx)
    (hsquare :
      (((w - z) / (1 - z * w)) +
          schurResolventScalar
            ((fun i j =>
              schurKernel
                (fun k : Fin 4 => vsemirnovA p omega (idx k)) i j) :
              Matrix (Fin 4) (Fin 4) Complex)
            (fun k : Fin 4 => vsemirnovA p omega (idx k))
            (schurResolventVector
              (fun k : Fin 4 => vsemirnovA p omega (idx k)) w) z) ^ 2 =
        (schurResolventProduct (Finset.univ : Finset (Fin 4))
            (fun k : Fin 4 => vsemirnovA p omega (idx k)) z *
          schurResolventProduct (Finset.univ : Finset (Fin 4))
            (fun k : Fin 4 => vsemirnovA p omega (idx k)) w *
          schurScalarKernel z w) ^ 2) :
    schurProductDetFormula
      (schurAugmentedNodeFin
        (fun k : Fin 4 => vsemirnovA p omega (idx k)) z w) := by
  apply schurProductDetFormula_fin_four_append_two_of_resolvent_square'
  · exact vsemirnovA_comp_injective_of_injective omega hp homega idx hmem hinj
  · exact vsemirnovSchurPairwiseDenomNonzero_of_injective
      omega hp homega idx hmem hinj
  · exact hsquare

lemma vsemirnovSchurProductDetFormula_fin_four_append_two_of_resolvent_square
    {p n : Nat} [Fact p.Prime] (omega z w : Complex)
    (hp : p = 2 * n + 1) (homega : IsPrimitiveRoot omega p)
    (idx : Fin 4 → Nat)
    (hmem : ∀ k, idx k ∈ range (n + 1))
    (hinj : Function.Injective idx)
    (hsquare :
      (((w - z) / (1 - z * w)) +
          schurResolventScalar
            ((fun i j =>
              schurKernel
                (fun k : Fin 4 => vsemirnovA p omega (idx k)) i j) :
              Matrix (Fin 4) (Fin 4) Complex)
            (fun k : Fin 4 => vsemirnovA p omega (idx k))
            (schurResolventVector
              (fun k : Fin 4 => vsemirnovA p omega (idx k)) w) z) ^ 2 =
        (schurResolventProduct (Finset.univ : Finset (Fin 4))
            (fun k : Fin 4 => vsemirnovA p omega (idx k)) z *
          schurResolventProduct (Finset.univ : Finset (Fin 4))
            (fun k : Fin 4 => vsemirnovA p omega (idx k)) w *
          schurScalarKernel z w) ^ 2)
    (_hbranch :
      ((w - z) / (1 - z * w)) +
          schurResolventScalar
            ((fun i j =>
              schurKernel
                (fun k : Fin 4 => vsemirnovA p omega (idx k)) i j) :
              Matrix (Fin 4) (Fin 4) Complex)
            (fun k : Fin 4 => vsemirnovA p omega (idx k))
            (schurResolventVector
              (fun k : Fin 4 => vsemirnovA p omega (idx k)) w) z +
        schurResolventProduct (Finset.univ : Finset (Fin 4))
            (fun k : Fin 4 => vsemirnovA p omega (idx k)) z *
          schurResolventProduct (Finset.univ : Finset (Fin 4))
            (fun k : Fin 4 => vsemirnovA p omega (idx k)) w *
          schurScalarKernel z w ≠ 0) :
    schurProductDetFormula
      (schurAugmentedNodeFin
        (fun k : Fin 4 => vsemirnovA p omega (idx k)) z w) := by
  exact vsemirnovSchurProductDetFormula_fin_four_append_two_of_resolvent_square'
    omega z w hp homega idx hmem hinj hsquare

lemma vsemirnovSchurProductDetFormula_fin_six_of_first_four_resolvent_identity
    {p n : Nat} [Fact p.Prime] (omega : Complex)
    (hp : p = 2 * n + 1) (homega : IsPrimitiveRoot omega p)
    (idx : Fin 6 → Nat)
    (hmem : ∀ k, idx k ∈ range (n + 1))
    (hinj : Function.Injective idx)
    (hres :
      let a6 : Fin 6 → Complex := fun k => vsemirnovA p omega (idx k)
      let b : Fin 4 → Complex := fun i => a6 ⟨i.val, by omega⟩
      ((a6 5 - a6 4) / (1 - a6 4 * a6 5)) +
          schurResolventScalar
            ((fun i j => schurKernel b i j) :
              Matrix (Fin 4) (Fin 4) Complex)
            b (schurResolventVector b (a6 5)) (a6 4) =
        schurResolventProduct (Finset.univ : Finset (Fin 4)) b (a6 4) *
          schurResolventProduct (Finset.univ : Finset (Fin 4)) b (a6 5) *
          schurScalarKernel (a6 4) (a6 5)) :
    schurProductDetFormula
      (fun k : Fin 6 => vsemirnovA p omega (idx k)) := by
  apply schurProductDetFormula_fin_six_of_first_four_resolvent_identity
  · exact vsemirnovA_comp_injective_of_injective omega hp homega idx hmem hinj
  · exact vsemirnovSchurPairwiseDenomNonzero_of_injective
      omega hp homega idx hmem hinj
  · simpa using hres

lemma vsemirnovSchurProductDetFormula_fin_six_of_first_four_resolvent_square'
    {p n : Nat} [Fact p.Prime] (omega : Complex)
    (hp : p = 2 * n + 1) (homega : IsPrimitiveRoot omega p)
    (idx : Fin 6 → Nat)
    (hmem : ∀ k, idx k ∈ range (n + 1))
    (hinj : Function.Injective idx)
    (hsquare :
      let a6 : Fin 6 → Complex := fun k => vsemirnovA p omega (idx k)
      let b : Fin 4 → Complex := fun i => a6 ⟨i.val, by omega⟩
      (((a6 5 - a6 4) / (1 - a6 4 * a6 5)) +
          schurResolventScalar
            ((fun i j => schurKernel b i j) :
              Matrix (Fin 4) (Fin 4) Complex)
            b (schurResolventVector b (a6 5)) (a6 4)) ^ 2 =
        (schurResolventProduct (Finset.univ : Finset (Fin 4)) b (a6 4) *
          schurResolventProduct (Finset.univ : Finset (Fin 4)) b (a6 5) *
          schurScalarKernel (a6 4) (a6 5)) ^ 2) :
    schurProductDetFormula
      (fun k : Fin 6 => vsemirnovA p omega (idx k)) := by
  apply schurProductDetFormula_fin_six_of_first_four_resolvent_square'
  · exact vsemirnovA_comp_injective_of_injective omega hp homega idx hmem hinj
  · exact vsemirnovSchurPairwiseDenomNonzero_of_injective
      omega hp homega idx hmem hinj
  · simpa using hsquare

lemma vsemirnovSchurProductDetFormula_fin_six_of_first_four_resolvent_square
    {p n : Nat} [Fact p.Prime] (omega : Complex)
    (hp : p = 2 * n + 1) (homega : IsPrimitiveRoot omega p)
    (idx : Fin 6 → Nat)
    (hmem : ∀ k, idx k ∈ range (n + 1))
    (hinj : Function.Injective idx)
    (hsquare :
      let a6 : Fin 6 → Complex := fun k => vsemirnovA p omega (idx k)
      let b : Fin 4 → Complex := fun i => a6 ⟨i.val, by omega⟩
      (((a6 5 - a6 4) / (1 - a6 4 * a6 5)) +
          schurResolventScalar
            ((fun i j => schurKernel b i j) :
              Matrix (Fin 4) (Fin 4) Complex)
            b (schurResolventVector b (a6 5)) (a6 4)) ^ 2 =
        (schurResolventProduct (Finset.univ : Finset (Fin 4)) b (a6 4) *
          schurResolventProduct (Finset.univ : Finset (Fin 4)) b (a6 5) *
          schurScalarKernel (a6 4) (a6 5)) ^ 2)
    (_hbranch :
      let a6 : Fin 6 → Complex := fun k => vsemirnovA p omega (idx k)
      let b : Fin 4 → Complex := fun i => a6 ⟨i.val, by omega⟩
      ((a6 5 - a6 4) / (1 - a6 4 * a6 5)) +
          schurResolventScalar
            ((fun i j => schurKernel b i j) :
              Matrix (Fin 4) (Fin 4) Complex)
            b (schurResolventVector b (a6 5)) (a6 4) +
          schurResolventProduct (Finset.univ : Finset (Fin 4)) b (a6 4) *
          schurResolventProduct (Finset.univ : Finset (Fin 4)) b (a6 5) *
          schurScalarKernel (a6 4) (a6 5) ≠ 0) :
    schurProductDetFormula
      (fun k : Fin 6 => vsemirnovA p omega (idx k)) := by
  exact vsemirnovSchurProductDetFormula_fin_six_of_first_four_resolvent_square'
    omega hp homega idx hmem hinj hsquare

lemma vsemirnovSchurProductDetFormula_fin_six_initial_of_first_four_resolvent_identity
    {p n : Nat} [Fact p.Prime] (omega : Complex)
    (hp : p = 2 * n + 1) (homega : IsPrimitiveRoot omega p)
    (hn5 : 5 ≤ n)
    (hres :
      let a6 : Fin 6 → Complex := fun k => vsemirnovA p omega k.val
      let b : Fin 4 → Complex := fun i => a6 ⟨i.val, by omega⟩
      ((a6 5 - a6 4) / (1 - a6 4 * a6 5)) +
          schurResolventScalar
            ((fun i j => schurKernel b i j) :
              Matrix (Fin 4) (Fin 4) Complex)
            b (schurResolventVector b (a6 5)) (a6 4) =
        schurResolventProduct (Finset.univ : Finset (Fin 4)) b (a6 4) *
          schurResolventProduct (Finset.univ : Finset (Fin 4)) b (a6 5) *
          schurScalarKernel (a6 4) (a6 5)) :
    schurProductDetFormula
      (fun k : Fin 6 => vsemirnovA p omega k.val) := by
  apply vsemirnovSchurProductDetFormula_fin_six_of_first_four_resolvent_identity
    (p := p) (n := n) omega hp homega (fun k : Fin 6 => k.val)
  · intro k
    simp [mem_range]
    omega
  · exact fun _ _ h => Fin.ext h
  · simpa using hres

lemma vsemirnovSchurProductDetFormula_fin_six_initial_of_first_four_resolvent_square'
    {p n : Nat} [Fact p.Prime] (omega : Complex)
    (hp : p = 2 * n + 1) (homega : IsPrimitiveRoot omega p)
    (hn5 : 5 ≤ n)
    (hsquare :
      let a6 : Fin 6 → Complex := fun k => vsemirnovA p omega k.val
      let b : Fin 4 → Complex := fun i => a6 ⟨i.val, by omega⟩
      (((a6 5 - a6 4) / (1 - a6 4 * a6 5)) +
          schurResolventScalar
            ((fun i j => schurKernel b i j) :
              Matrix (Fin 4) (Fin 4) Complex)
            b (schurResolventVector b (a6 5)) (a6 4)) ^ 2 =
        (schurResolventProduct (Finset.univ : Finset (Fin 4)) b (a6 4) *
          schurResolventProduct (Finset.univ : Finset (Fin 4)) b (a6 5) *
          schurScalarKernel (a6 4) (a6 5)) ^ 2) :
    schurProductDetFormula
      (fun k : Fin 6 => vsemirnovA p omega k.val) := by
  apply vsemirnovSchurProductDetFormula_fin_six_of_first_four_resolvent_square'
    (p := p) (n := n) omega hp homega (fun k : Fin 6 => k.val)
  · intro k
    simp [mem_range]
    omega
  · exact fun _ _ h => Fin.ext h
  · simpa using hsquare

lemma vsemirnovSchurProductDetFormula_fin_six_initial_of_first_four_resolvent_square
    {p n : Nat} [Fact p.Prime] (omega : Complex)
    (hp : p = 2 * n + 1) (homega : IsPrimitiveRoot omega p)
    (hn5 : 5 ≤ n)
    (hsquare :
      let a6 : Fin 6 → Complex := fun k => vsemirnovA p omega k.val
      let b : Fin 4 → Complex := fun i => a6 ⟨i.val, by omega⟩
      (((a6 5 - a6 4) / (1 - a6 4 * a6 5)) +
          schurResolventScalar
            ((fun i j => schurKernel b i j) :
              Matrix (Fin 4) (Fin 4) Complex)
            b (schurResolventVector b (a6 5)) (a6 4)) ^ 2 =
        (schurResolventProduct (Finset.univ : Finset (Fin 4)) b (a6 4) *
          schurResolventProduct (Finset.univ : Finset (Fin 4)) b (a6 5) *
          schurScalarKernel (a6 4) (a6 5)) ^ 2)
    (_hbranch :
      let a6 : Fin 6 → Complex := fun k => vsemirnovA p omega k.val
      let b : Fin 4 → Complex := fun i => a6 ⟨i.val, by omega⟩
      ((a6 5 - a6 4) / (1 - a6 4 * a6 5)) +
          schurResolventScalar
            ((fun i j => schurKernel b i j) :
              Matrix (Fin 4) (Fin 4) Complex)
            b (schurResolventVector b (a6 5)) (a6 4) +
          schurResolventProduct (Finset.univ : Finset (Fin 4)) b (a6 4) *
          schurResolventProduct (Finset.univ : Finset (Fin 4)) b (a6 5) *
          schurScalarKernel (a6 4) (a6 5) ≠ 0) :
    schurProductDetFormula
      (fun k : Fin 6 => vsemirnovA p omega k.val) := by
  exact vsemirnovSchurProductDetFormula_fin_six_initial_of_first_four_resolvent_square'
    omega hp homega hn5 hsquare

lemma vsemirnovSchurPairProduct_augmentedNodeFin
    (p n : Nat) [Fact p.Prime] (omega z w : Complex) :
    schurPairProductFin
        (schurAugmentedNodeFin
          (fun k : Fin (n + 1) => vsemirnovA p omega k.val) z w) =
      vsemirnovSchurPairProduct p n omega *
        schurResolventProduct (Finset.univ : Finset (Fin (n + 1)))
          (fun k : Fin (n + 1) => vsemirnovA p omega k.val) z *
        schurResolventProduct (Finset.univ : Finset (Fin (n + 1)))
          (fun k : Fin (n + 1) => vsemirnovA p omega k.val) w *
        schurScalarKernel z w := by
  simpa [vsemirnovSchurPairProduct] using
    schurPairProductFin_augmentedNodeFin
      (fun k : Fin (n + 1) => vsemirnovA p omega k.val) z w

def vsemirnovSchurLScalar (p n : Nat) [Fact p.Prime] (omega : Complex)
    (m : Nat) : Complex :=
  schurLScalar (vsemirnovSchurMatrix p n omega)
    (fun k : Fin (n + 1) => vsemirnovA p omega k.val)
    (⟨0, by omega⟩ : Fin (n + 1)) m

def vsemirnovSchurInvPowerLScalar (p n : Nat) [Fact p.Prime] (omega : Complex) :
    Complex :=
  schurInvPowerLScalar (vsemirnovSchurMatrix p n omega)
    (fun k : Fin (n + 1) => vsemirnovA p omega k.val)
    (⟨0, by omega⟩ : Fin (n + 1))

def vsemirnovInvLeftScalar (p n : Nat) [Fact p.Prime] (omega : Complex)
    (m : Nat) : Complex :=
  schurInvLeftPowerScalar (vsemirnovSchurMatrix p n omega)
    (fun k : Fin (n + 1) => vsemirnovA p omega k.val) m

def schurKOneRegularized (n : Nat) : Fin (n + 1) → Complex :=
  fun i => if i.val = 0 then -1 else 1

def schurKMinusOne (n : Nat) : Fin (n + 1) → Complex :=
  fun _ => -1

lemma schurKernel_diag {ι : Type*} (a : ι → Complex) (i : ι) :
    schurKernel a i i = 0 := by
  simp [schurKernel]

lemma schurKernel_swap {ι : Type*} (a : ι → Complex) (i j : ι) :
    schurKernel a j i = -schurKernel a i j := by
  unfold schurKernel
  ring

lemma schurResolventVector_neg_one {ι : Type*} (a : ι → Complex) (i : ι)
    (hden : 1 + a i ≠ 0) :
    schurResolventVector a (-1) i = -1 := by
  unfold schurResolventVector
  field_simp [hden]
  ring_nf

lemma schurResolventVector_one {ι : Type*} (a : ι → Complex) (i : ι)
    (hden : 1 - a i ≠ 0) :
    schurResolventVector a 1 i = 1 := by
  unfold schurResolventVector
  field_simp [hden]

lemma schurResolventVector_zero {ι : Type*} (a : ι → Complex) (i : ι) :
    schurResolventVector a 0 i = -a i := by
  simp [schurResolventVector]

lemma schurResolventVector_eq_neg_mul_normalized
    {ι : Type*} (a : ι → Complex) (z : Complex) (i : ι)
    (ha : a i ≠ 0) :
    schurResolventVector a z i =
      -a i * schurNormalizedResolventVector a z i := by
  have hnum : z - a i = -a i * (1 - (a i)⁻¹ * z) := by
    field_simp [ha]
    ring
  unfold schurResolventVector schurNormalizedResolventVector
  rw [hnum]
  ring

lemma schurNormalizedResolventFactorSeries_coeff_zero
    {ι : Type*} (a : ι → Complex) (i : ι) :
    PowerSeries.coeff 0 (schurNormalizedResolventFactorSeries a i) = 1 := by
  simp [schurNormalizedResolventFactorSeries]

lemma schurNormalizedResolventFactorSeries_coeff_one
    {ι : Type*} (a : ι → Complex) (i : ι) :
    PowerSeries.coeff 1 (schurNormalizedResolventFactorSeries a i) =
      a i - (a i)⁻¹ := by
  simp [schurNormalizedResolventFactorSeries]

lemma schurNormalizedResolventFactorSeries_coeff_two
    {ι : Type*} (a : ι → Complex) (i : ι) (ha : a i ≠ 0) :
    PowerSeries.coeff 2 (schurNormalizedResolventFactorSeries a i) =
      ((a i - (a i)⁻¹) ^ 2 + a i ^ 2 - ((a i)⁻¹) ^ 2) / 2 := by
  simp [schurNormalizedResolventFactorSeries]
  field_simp [ha]
  ring

lemma schurNormalizedResolventFactorSeries_coeff_three
    {ι : Type*} (a : ι → Complex) (i : ι) (ha : a i ≠ 0) :
    PowerSeries.coeff 3 (schurNormalizedResolventFactorSeries a i) =
      ((a i - (a i)⁻¹) ^ 3 +
          3 * (a i - (a i)⁻¹) * (a i ^ 2 - ((a i)⁻¹) ^ 2) +
          2 * (a i ^ 3 - ((a i)⁻¹) ^ 3)) / 6 := by
  simp [schurNormalizedResolventFactorSeries]
  field_simp [ha]
  ring

lemma schurNormalizedResolventProductSeries_coeff_zero
    {ι : Type*} (s : Finset ι) (a : ι → Complex) :
    PowerSeries.coeff 0 (schurNormalizedResolventProductSeries s a) = 1 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp [schurNormalizedResolventProductSeries]
  | insert x s hx ih =>
      rw [schurNormalizedResolventProductSeries, prod_insert hx]
      change PowerSeries.coeff 0
          (schurNormalizedResolventFactorSeries a x *
            schurNormalizedResolventProductSeries s a) = 1
      rw [PowerSeries.coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      simp [schurNormalizedResolventFactorSeries_coeff_zero, ih]

lemma schurNormalizedResolventProductSeries_coeff_one
    {ι : Type*} (s : Finset ι) (a : ι → Complex) :
    PowerSeries.coeff 1 (schurNormalizedResolventProductSeries s a) =
      schurDeltaPowerSum s a 1 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp [schurNormalizedResolventProductSeries, schurDeltaPowerSum]
  | insert x s hx ih =>
      rw [schurNormalizedResolventProductSeries, prod_insert hx]
      change PowerSeries.coeff 1
          (schurNormalizedResolventFactorSeries a x *
            schurNormalizedResolventProductSeries s a) =
        schurDeltaPowerSum (insert x s) a 1
      rw [PowerSeries.coeff_one_mul]
      have hconstP :
          PowerSeries.constantCoeff (schurNormalizedResolventProductSeries s a) = 1 := by
        simpa [PowerSeries.coeff_zero_eq_constantCoeff_apply] using
          schurNormalizedResolventProductSeries_coeff_zero s a
      have hconstF :
          PowerSeries.constantCoeff (schurNormalizedResolventFactorSeries a x) = 1 := by
        simpa [PowerSeries.coeff_zero_eq_constantCoeff_apply] using
          schurNormalizedResolventFactorSeries_coeff_zero a x
      simp [hconstP, hconstF, schurNormalizedResolventFactorSeries_coeff_one,
        ih, schurDeltaPowerSum, hx]
      ring

lemma schurNormalizedResolventProductSeries_coeff_two
    {ι : Type*} (s : Finset ι) (a : ι → Complex)
    (ha : ∀ i ∈ s, a i ≠ 0) :
    PowerSeries.coeff 2 (schurNormalizedResolventProductSeries s a) =
      schurRho2 s a := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp [schurNormalizedResolventProductSeries, schurRho2, schurDeltaPowerSum]
  | insert x s hx ih =>
      rw [schurNormalizedResolventProductSeries, prod_insert hx]
      change PowerSeries.coeff 2
          (schurNormalizedResolventFactorSeries a x *
            schurNormalizedResolventProductSeries s a) =
        schurRho2 (insert x s) a
      rw [PowerSeries.coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      have hax : a x ≠ 0 := ha x (by simp [hx])
      have has : ∀ i ∈ s, a i ≠ 0 := fun i hi => ha i (by simp [hi])
      have hconstP :
          PowerSeries.constantCoeff (schurNormalizedResolventProductSeries s a) = 1 := by
        simpa [PowerSeries.coeff_zero_eq_constantCoeff_apply] using
          schurNormalizedResolventProductSeries_coeff_zero s a
      have h1old :
          PowerSeries.coeff 1 (schurNormalizedResolventProductSeries s a) =
            schurDeltaPowerSum s a 1 :=
        schurNormalizedResolventProductSeries_coeff_one s a
      have h2old :
          PowerSeries.coeff 2 (schurNormalizedResolventProductSeries s a) =
            schurRho2 s a := ih has
      simp [Finset.sum_range_succ, schurNormalizedResolventFactorSeries_coeff_zero,
        schurNormalizedResolventFactorSeries_coeff_one,
        schurNormalizedResolventFactorSeries_coeff_two, hconstP, h1old, h2old,
        schurRho2, schurDeltaPowerSum, hx, hax]
      ring

lemma schurNormalizedResolventProductSeries_coeff_three
    {ι : Type*} (s : Finset ι) (a : ι → Complex)
    (ha : ∀ i ∈ s, a i ≠ 0) :
    PowerSeries.coeff 3 (schurNormalizedResolventProductSeries s a) =
      schurRho3 s a := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp [schurNormalizedResolventProductSeries, schurRho3, schurDeltaPowerSum]
  | insert x s hx ih =>
      rw [schurNormalizedResolventProductSeries, prod_insert hx]
      change PowerSeries.coeff 3
          (schurNormalizedResolventFactorSeries a x *
            schurNormalizedResolventProductSeries s a) =
        schurRho3 (insert x s) a
      rw [PowerSeries.coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      have hax : a x ≠ 0 := ha x (by simp [hx])
      have has : ∀ i ∈ s, a i ≠ 0 := fun i hi => ha i (by simp [hi])
      have hconstP :
          PowerSeries.constantCoeff (schurNormalizedResolventProductSeries s a) = 1 := by
        simpa [PowerSeries.coeff_zero_eq_constantCoeff_apply] using
          schurNormalizedResolventProductSeries_coeff_zero s a
      have h1old :
          PowerSeries.coeff 1 (schurNormalizedResolventProductSeries s a) =
            schurDeltaPowerSum s a 1 :=
        schurNormalizedResolventProductSeries_coeff_one s a
      have h2old :
          PowerSeries.coeff 2 (schurNormalizedResolventProductSeries s a) =
            schurRho2 s a :=
        schurNormalizedResolventProductSeries_coeff_two s a has
      have h3old :
          PowerSeries.coeff 3 (schurNormalizedResolventProductSeries s a) =
            schurRho3 s a := ih has
      simp [Finset.sum_range_succ, schurNormalizedResolventFactorSeries_coeff_zero,
        schurNormalizedResolventFactorSeries_coeff_one,
        schurNormalizedResolventFactorSeries_coeff_two,
        schurNormalizedResolventFactorSeries_coeff_three, hconstP, h1old, h2old, h3old,
        schurRho2, schurRho3, schurDeltaPowerSum, hx, hax]
      ring

lemma schurOneSubNormalizedResolventProductDivXSeries_coeff_zero
    {ι : Type*} (s : Finset ι) (a : ι → Complex) :
    PowerSeries.coeff 0
        (schurOneSubNormalizedResolventProductDivXSeries s a) =
      -schurDeltaPowerSum s a 1 := by
  rw [schurOneSubNormalizedResolventProductDivXSeries, PowerSeries.coeff_mk]
  rw [zero_add, schurNormalizedResolventProductSeries_coeff_one]

lemma schurOneSubNormalizedResolventProductDivXSeries_coeff_one
    {ι : Type*} (s : Finset ι) (a : ι → Complex)
    (ha : ∀ i ∈ s, a i ≠ 0) :
    PowerSeries.coeff 1
        (schurOneSubNormalizedResolventProductDivXSeries s a) =
      -schurRho2 s a := by
  rw [schurOneSubNormalizedResolventProductDivXSeries, PowerSeries.coeff_mk]
  rw [show 1 + 1 = 2 by norm_num]
  rw [schurNormalizedResolventProductSeries_coeff_two s a ha]

lemma schurOneSubNormalizedResolventProductDivXSeries_coeff_two
    {ι : Type*} (s : Finset ι) (a : ι → Complex)
    (ha : ∀ i ∈ s, a i ≠ 0) :
    PowerSeries.coeff 2
        (schurOneSubNormalizedResolventProductDivXSeries s a) =
      -schurRho3 s a := by
  rw [schurOneSubNormalizedResolventProductDivXSeries, PowerSeries.coeff_mk]
  rw [show 2 + 1 = 3 by norm_num]
  rw [schurNormalizedResolventProductSeries_coeff_three s a ha]

lemma schurResolventScalarSeries_coeff_two_eq_C_mul_normalizedProduct_of_L_values
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (s : Finset ι) (K : Matrix ι ι Complex) (a : ι → Complex)
    (e : ι) (Delta : Complex)
    (ha : ∀ i ∈ s, a i ≠ 0)
    (hL1 : schurLScalar K a e 1 = -Delta)
    (hL3 : schurLScalar K a e 3 = -Delta * (1 + schurRho2 s a)) :
    PowerSeries.coeff 2
        (schurResolventScalarSeries K a (Pi.single e (1 : Complex))) =
    PowerSeries.coeff 2
        (PowerSeries.C Delta * schurNormalizedResolventProductSeries s a) := by
  have hP1 :
      schurPowerScalar K a (Pi.single e (1 : Complex)) 1 = -Delta := by
    simpa [schurLScalar] using hL1
  have hP3 :
      schurPowerScalar K a (Pi.single e (1 : Complex)) 3 =
        -Delta * (1 + schurRho2 s a) := by
    simpa [schurLScalar] using hL3
  rw [schurResolventScalarSeries_coeff_two, PowerSeries.coeff_C_mul,
    schurNormalizedResolventProductSeries_coeff_two s a ha, hP1, hP3]
  ring

lemma schurInvLeftResolventScalarSeries_coeff_zero_eq_oneSubProduct_of_value
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (s : Finset ι) (K : Matrix ι ι Complex) (a : ι → Complex)
    (hM1 : schurInvLeftPowerScalar K a 1 = schurDeltaPowerSum s a 1) :
    PowerSeries.coeff 0 (schurInvLeftResolventScalarSeries K a) =
      PowerSeries.coeff 0
        (schurOneSubNormalizedResolventProductDivXSeries s a) := by
  rw [schurInvLeftResolventScalarSeries_coeff_zero,
    schurOneSubNormalizedResolventProductDivXSeries_coeff_zero, hM1]

lemma schurInvLeftResolventScalarSeries_coeff_two_eq_oneSubProduct_of_values
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (s : Finset ι) (K : Matrix ι ι Complex) (a : ι → Complex)
    (ha : ∀ i ∈ s, a i ≠ 0)
    (hM1 : schurInvLeftPowerScalar K a 1 = schurDeltaPowerSum s a 1)
    (hM3 : schurInvLeftPowerScalar K a 3 =
      schurDeltaPowerSum s a 1 + schurRho3 s a) :
    PowerSeries.coeff 2 (schurInvLeftResolventScalarSeries K a) =
      PowerSeries.coeff 2
        (schurOneSubNormalizedResolventProductDivXSeries s a) := by
  rw [schurInvLeftResolventScalarSeries_coeff_two,
    schurOneSubNormalizedResolventProductDivXSeries_coeff_two s a ha,
    hM1, hM3]
  ring

lemma schurResolventCoefficientComparisons_of_scalar_values
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (s : Finset ι) (K : Matrix ι ι Complex) (a : ι → Complex)
    (e : ι) (Delta : Complex)
    (ha : ∀ i ∈ s, a i ≠ 0)
    (hL1 : schurLScalar K a e 1 = -Delta)
    (hL3 : schurLScalar K a e 3 = -Delta * (1 + schurRho2 s a))
    (hM1 : schurInvLeftPowerScalar K a 1 = schurDeltaPowerSum s a 1)
    (hM3 : schurInvLeftPowerScalar K a 3 =
      schurDeltaPowerSum s a 1 + schurRho3 s a) :
    PowerSeries.coeff 2
        (schurResolventScalarSeries K a (Pi.single e (1 : Complex))) =
      PowerSeries.coeff 2
        (PowerSeries.C Delta * schurNormalizedResolventProductSeries s a) ∧
    PowerSeries.coeff 0 (schurInvLeftResolventScalarSeries K a) =
      PowerSeries.coeff 0
        (schurOneSubNormalizedResolventProductDivXSeries s a) ∧
    PowerSeries.coeff 2 (schurInvLeftResolventScalarSeries K a) =
      PowerSeries.coeff 2
        (schurOneSubNormalizedResolventProductDivXSeries s a) := by
  constructor
  · exact schurResolventScalarSeries_coeff_two_eq_C_mul_normalizedProduct_of_L_values
      s K a e Delta ha hL1 hL3
  constructor
  · exact schurInvLeftResolventScalarSeries_coeff_zero_eq_oneSubProduct_of_value
      s K a hM1
  · exact schurInvLeftResolventScalarSeries_coeff_two_eq_oneSubProduct_of_values
      s K a ha hM1 hM3

lemma vsemirnovNormalizedResolventProductSeries_coeff_one_half_fin_univ
    {p : Nat} [Fact p.Prime] (omega : Complex) :
    PowerSeries.coeff 1
        (schurNormalizedResolventProductSeries (univ : Finset (Fin (p / 2 + 1)))
          (fun k : Fin (p / 2 + 1) => vsemirnovA p omega k.val)) =
      ∑ i ∈ range (p / 2 + 1),
        (vsemirnovA p omega i - (vsemirnovA p omega i)⁻¹) := by
  rw [schurNormalizedResolventProductSeries_coeff_one]
  rw [schurDeltaPowerSum]
  simp only [pow_one]
  exact Fin.sum_univ_eq_sum_range
    (fun i => (vsemirnovA p omega i - (vsemirnovA p omega i)⁻¹ : Complex))
    (p / 2 + 1)

lemma vsemirnovNormalizedResolventProductSeries_coeff_two_half_fin_univ
    {p : Nat} [Fact p.Prime] (omega : Complex)
    (hp4 : p % 4 = 3) (homega : IsPrimitiveRoot omega p) :
    PowerSeries.coeff 2
        (schurNormalizedResolventProductSeries (univ : Finset (Fin (p / 2 + 1)))
          (fun k : Fin (p / 2 + 1) => vsemirnovA p omega k.val)) =
      ((∑ i ∈ range (p / 2 + 1),
          (vsemirnovA p omega i - (vsemirnovA p omega i)⁻¹)) ^ 2 +
        ∑ i ∈ range (p / 2 + 1),
          (vsemirnovA p omega i ^ 2 - (vsemirnovA p omega i)⁻¹ ^ 2)) / 2 := by
  rw [schurNormalizedResolventProductSeries_coeff_two]
  · rw [schurRho2]
    rw [schurDeltaPowerSum, schurDeltaPowerSum]
    simp only [pow_one]
    rw [Fin.sum_univ_eq_sum_range
      (fun i => (vsemirnovA p omega i - (vsemirnovA p omega i)⁻¹ : Complex))
      (p / 2 + 1)]
    rw [Fin.sum_univ_eq_sum_range
      (fun i => (vsemirnovA p omega i ^ 2 - (vsemirnovA p omega i)⁻¹ ^ 2 : Complex))
      (p / 2 + 1)]
  · intro i _hi
    exact vsemirnovA_ne_zero_of_mem_range omega
      (eq_two_mul_half_add_one_of_mod_four_eq_three hp4) homega
      (mem_range.mpr i.isLt)

lemma vsemirnovNormalizedResolventProductSeries_coeff_three_half_fin_univ
    {p : Nat} [Fact p.Prime] (omega : Complex)
    (hp4 : p % 4 = 3) (homega : IsPrimitiveRoot omega p) :
    PowerSeries.coeff 3
        (schurNormalizedResolventProductSeries (univ : Finset (Fin (p / 2 + 1)))
          (fun k : Fin (p / 2 + 1) => vsemirnovA p omega k.val)) =
      ((∑ i ∈ range (p / 2 + 1),
          (vsemirnovA p omega i - (vsemirnovA p omega i)⁻¹)) ^ 3 +
        3 * (∑ i ∈ range (p / 2 + 1),
          (vsemirnovA p omega i - (vsemirnovA p omega i)⁻¹)) *
          (∑ i ∈ range (p / 2 + 1),
            (vsemirnovA p omega i ^ 2 - (vsemirnovA p omega i)⁻¹ ^ 2)) +
        2 * (∑ i ∈ range (p / 2 + 1),
          (vsemirnovA p omega i ^ 3 - (vsemirnovA p omega i)⁻¹ ^ 3))) / 6 := by
  rw [schurNormalizedResolventProductSeries_coeff_three]
  · rw [schurRho3]
    rw [schurDeltaPowerSum, schurDeltaPowerSum, schurDeltaPowerSum]
    simp only [pow_one]
    rw [Fin.sum_univ_eq_sum_range
      (fun i => (vsemirnovA p omega i - (vsemirnovA p omega i)⁻¹ : Complex))
      (p / 2 + 1)]
    rw [Fin.sum_univ_eq_sum_range
      (fun i => (vsemirnovA p omega i ^ 2 - (vsemirnovA p omega i)⁻¹ ^ 2 : Complex))
      (p / 2 + 1)]
    rw [Fin.sum_univ_eq_sum_range
      (fun i => (vsemirnovA p omega i ^ 3 - (vsemirnovA p omega i)⁻¹ ^ 3 : Complex))
      (p / 2 + 1)]
  · intro i _hi
    exact vsemirnovA_ne_zero_of_mem_range omega
      (eq_two_mul_half_add_one_of_mod_four_eq_three hp4) homega
      (mem_range.mpr i.isLt)

lemma vsemirnovOneSubNormalizedResolventProductDivXSeries_coeff_zero_half_fin_univ
    {p : Nat} [Fact p.Prime] (omega : Complex) :
    PowerSeries.coeff 0
        (schurOneSubNormalizedResolventProductDivXSeries
          (univ : Finset (Fin (p / 2 + 1)))
          (fun k : Fin (p / 2 + 1) => vsemirnovA p omega k.val)) =
      -(∑ i ∈ range (p / 2 + 1),
        (vsemirnovA p omega i - (vsemirnovA p omega i)⁻¹)) := by
  rw [schurOneSubNormalizedResolventProductDivXSeries, PowerSeries.coeff_mk]
  rw [zero_add, vsemirnovNormalizedResolventProductSeries_coeff_one_half_fin_univ]

lemma vsemirnovOneSubNormalizedResolventProductDivXSeries_coeff_two_half_fin_univ
    {p : Nat} [Fact p.Prime] (omega : Complex)
    (hp4 : p % 4 = 3) (homega : IsPrimitiveRoot omega p) :
    PowerSeries.coeff 2
        (schurOneSubNormalizedResolventProductDivXSeries
          (univ : Finset (Fin (p / 2 + 1)))
          (fun k : Fin (p / 2 + 1) => vsemirnovA p omega k.val)) =
      -(((∑ i ∈ range (p / 2 + 1),
          (vsemirnovA p omega i - (vsemirnovA p omega i)⁻¹)) ^ 3 +
        3 * (∑ i ∈ range (p / 2 + 1),
          (vsemirnovA p omega i - (vsemirnovA p omega i)⁻¹)) *
          (∑ i ∈ range (p / 2 + 1),
            (vsemirnovA p omega i ^ 2 - (vsemirnovA p omega i)⁻¹ ^ 2)) +
        2 * (∑ i ∈ range (p / 2 + 1),
          (vsemirnovA p omega i ^ 3 - (vsemirnovA p omega i)⁻¹ ^ 3))) / 6) := by
  rw [schurOneSubNormalizedResolventProductDivXSeries, PowerSeries.coeff_mk]
  rw [show 2 + 1 = 3 by norm_num]
  rw [vsemirnovNormalizedResolventProductSeries_coeff_three_half_fin_univ omega hp4 homega]

lemma schur_L1_L3_of_normalized_product_coefficients
    {ι : Type*} (s : Finset ι) (a : ι → Complex)
    (Delta L1 L3 : Complex) (F : PowerSeries Complex)
    (ha : ∀ i ∈ s, a i ≠ 0)
    (h0 : PowerSeries.coeff 0 F = -L1)
    (h2 : PowerSeries.coeff 2 F = L1 - L3)
    (hF : F = PowerSeries.C Delta * schurNormalizedResolventProductSeries s a) :
    L1 = -Delta ∧ L3 = -Delta * (1 + schurRho2 s a) := by
  have hcoeff0 := h0
  rw [hF, PowerSeries.coeff_C_mul,
    schurNormalizedResolventProductSeries_coeff_zero] at hcoeff0
  have hcoeff0simp : Delta = -L1 := by
    simpa using hcoeff0
  have hL1 : L1 = -Delta := by
    rw [hcoeff0simp]
    ring
  have hcoeff2 := h2
  rw [hF, PowerSeries.coeff_C_mul,
    schurNormalizedResolventProductSeries_coeff_two s a ha] at hcoeff2
  constructor
  · exact hL1
  · rw [hL1] at hcoeff2
    calc
      L3 = -Delta - Delta * schurRho2 s a := by
        rw [hcoeff2]
        ring
      _ = -Delta * (1 + schurRho2 s a) := by
        ring

lemma schur_invLeftScalars_of_one_sub_normalized_product_coefficients
    {ι : Type*} (s : Finset ι) (a : ι → Complex)
    (M1 M3 : Complex) (F : PowerSeries Complex)
    (ha : ∀ i ∈ s, a i ≠ 0)
    (h0 : PowerSeries.coeff 0 F = -M1)
    (h2 : PowerSeries.coeff 2 F = M1 - M3)
    (hF : F = schurOneSubNormalizedResolventProductDivXSeries s a) :
    M1 = schurDeltaPowerSum s a 1 ∧
      M3 = schurDeltaPowerSum s a 1 + schurRho3 s a := by
  have hcoeff0 := h0
  rw [hF] at hcoeff0
  rw [schurOneSubNormalizedResolventProductDivXSeries_coeff_zero] at hcoeff0
  have hM1 : M1 = schurDeltaPowerSum s a 1 := by
    have hneg := congrArg Neg.neg hcoeff0
    simpa using hneg.symm
  have hcoeff2 := h2
  rw [hF] at hcoeff2
  rw [schurOneSubNormalizedResolventProductDivXSeries_coeff_two s a ha] at hcoeff2
  constructor
  · exact hM1
  · rw [hM1] at hcoeff2
    calc
      M3 =
          schurDeltaPowerSum s a 1 -
            (schurDeltaPowerSum s a 1 - M3) := by
        ring
      _ = schurDeltaPowerSum s a 1 - (-schurRho3 s a) := by
        rw [← hcoeff2]
      _ = schurDeltaPowerSum s a 1 + schurRho3 s a := by
        ring

lemma vsemirnov_L1_L3_of_normalized_product_coefficients
    {p : Nat} [Fact p.Prime] (omega : Complex)
    (hp4 : p % 4 = 3) (homega : IsPrimitiveRoot omega p)
    (Delta L1 L3 : Complex) (F : PowerSeries Complex)
    (h0 : PowerSeries.coeff 0 F = -L1)
    (h2 : PowerSeries.coeff 2 F = L1 - L3)
    (hF :
      F =
        PowerSeries.C Delta *
          schurNormalizedResolventProductSeries
            (univ : Finset (Fin (p / 2 + 1)))
            (fun k : Fin (p / 2 + 1) => vsemirnovA p omega k.val)) :
    L1 = -Delta ∧
      L3 =
        -Delta *
          (1 +
            (((∑ i ∈ range (p / 2 + 1),
                (vsemirnovA p omega i - (vsemirnovA p omega i)⁻¹)) ^ 2 +
              ∑ i ∈ range (p / 2 + 1),
                (vsemirnovA p omega i ^ 2 - (vsemirnovA p omega i)⁻¹ ^ 2)) / 2)) := by
  have h :=
    schur_L1_L3_of_normalized_product_coefficients
      (s := (univ : Finset (Fin (p / 2 + 1))))
      (a := fun k : Fin (p / 2 + 1) => vsemirnovA p omega k.val)
      Delta L1 L3 F
      (by
        intro i _hi
        exact vsemirnovA_ne_zero_of_mem_range omega
          (eq_two_mul_half_add_one_of_mod_four_eq_three hp4) homega
          (mem_range.mpr i.isLt))
      h0 h2 hF
  constructor
  · exact h.1
  · rw [h.2]
    congr 1
    rw [schurRho2, schurDeltaPowerSum, schurDeltaPowerSum]
    simp only [pow_one]
    rw [Fin.sum_univ_eq_sum_range
      (fun i => (vsemirnovA p omega i - (vsemirnovA p omega i)⁻¹ : Complex))
      (p / 2 + 1)]
    rw [Fin.sum_univ_eq_sum_range
      (fun i => (vsemirnovA p omega i ^ 2 - (vsemirnovA p omega i)⁻¹ ^ 2 : Complex))
      (p / 2 + 1)]

lemma vsemirnov_invLeftScalars_of_one_sub_normalized_product_coefficients
    {p : Nat} [Fact p.Prime] (omega : Complex)
    (hp4 : p % 4 = 3) (homega : IsPrimitiveRoot omega p)
    (M1 M3 : Complex) (F : PowerSeries Complex)
    (h0 : PowerSeries.coeff 0 F = -M1)
    (h2 : PowerSeries.coeff 2 F = M1 - M3)
    (hF :
      F =
        schurOneSubNormalizedResolventProductDivXSeries
          (univ : Finset (Fin (p / 2 + 1)))
          (fun k : Fin (p / 2 + 1) => vsemirnovA p omega k.val)) :
    M1 =
        ∑ i ∈ range (p / 2 + 1),
          (vsemirnovA p omega i - (vsemirnovA p omega i)⁻¹) ∧
      M3 =
        (∑ i ∈ range (p / 2 + 1),
          (vsemirnovA p omega i - (vsemirnovA p omega i)⁻¹)) +
          (((∑ i ∈ range (p / 2 + 1),
              (vsemirnovA p omega i - (vsemirnovA p omega i)⁻¹)) ^ 3 +
            3 * (∑ i ∈ range (p / 2 + 1),
              (vsemirnovA p omega i - (vsemirnovA p omega i)⁻¹)) *
              (∑ i ∈ range (p / 2 + 1),
                (vsemirnovA p omega i ^ 2 - (vsemirnovA p omega i)⁻¹ ^ 2)) +
            2 * (∑ i ∈ range (p / 2 + 1),
              (vsemirnovA p omega i ^ 3 - (vsemirnovA p omega i)⁻¹ ^ 3))) / 6) := by
  have h :=
    schur_invLeftScalars_of_one_sub_normalized_product_coefficients
      (s := (univ : Finset (Fin (p / 2 + 1))))
      (a := fun k : Fin (p / 2 + 1) => vsemirnovA p omega k.val)
      M1 M3 F
      (by
        intro i _hi
        exact vsemirnovA_ne_zero_of_mem_range omega
          (eq_two_mul_half_add_one_of_mod_four_eq_three hp4) homega
          (mem_range.mpr i.isLt))
      h0 h2 hF
  constructor
  · rw [h.1, schurDeltaPowerSum]
    simp only [pow_one]
    exact Fin.sum_univ_eq_sum_range
      (fun i => (vsemirnovA p omega i - (vsemirnovA p omega i)⁻¹ : Complex))
      (p / 2 + 1)
  · rw [h.2, schurDeltaPowerSum, schurRho3]
    rw [schurDeltaPowerSum, schurDeltaPowerSum, schurDeltaPowerSum]
    simp only [pow_one]
    rw [Fin.sum_univ_eq_sum_range
      (fun i => (vsemirnovA p omega i - (vsemirnovA p omega i)⁻¹ : Complex))
      (p / 2 + 1)]
    rw [Fin.sum_univ_eq_sum_range
      (fun i => (vsemirnovA p omega i ^ 2 - (vsemirnovA p omega i)⁻¹ ^ 2 : Complex))
      (p / 2 + 1)]
    rw [Fin.sum_univ_eq_sum_range
      (fun i => (vsemirnovA p omega i ^ 3 - (vsemirnovA p omega i)⁻¹ ^ 3 : Complex))
      (p / 2 + 1)]

lemma schurResolventExpansionRemainder_zero
    {ι : Type*} (a : ι → Complex) :
    schurResolventExpansionRemainder a 0 = 0 := by
  ext i
  simp [schurResolventExpansionRemainder]

lemma schurRemainderScalar_zero
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (K : Matrix ι ι Complex) (a : ι → Complex) (u : ι → Complex) :
    schurRemainderScalar K a u 0 = 0 := by
  rw [schurRemainderScalar, schurResolventExpansionRemainder_zero]
  simp

lemma schurInvLeftRemainderScalar_zero
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (K : Matrix ι ι Complex) (a : ι → Complex) :
    schurInvLeftRemainderScalar K a 0 = 0 := by
  rw [schurInvLeftRemainderScalar, schurResolventExpansionRemainder_zero]
  simp

lemma schurResolventScalar_zero
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (K : Matrix ι ι Complex) (a : ι → Complex) (u : ι → Complex) :
    schurResolventScalar K a u 0 = -schurPowerScalar K a u 1 := by
  have hvec : schurResolventVector a 0 = -schurPowerVector a 1 := by
    ext i
    simp [schurResolventVector, schurPowerVector]
  rw [schurResolventScalar, schurPowerScalar, hvec]
  simp

lemma schurResolventScalar_single_zero
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (K : Matrix ι ι Complex) (a : ι → Complex) (e : ι) :
    schurResolventScalar K a (Pi.single e (1 : Complex)) 0 =
      -schurLScalar K a e 1 := by
  simpa [schurLScalar] using
    schurResolventScalar_zero K a (Pi.single e (1 : Complex))

lemma schurResolventScalarInfinity_single
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (K : Matrix ι ι Complex) (a : ι → Complex) (e : ι) :
    schurResolventScalarInfinity K a (Pi.single e (1 : Complex)) =
      -schurInvPowerLScalar K a e := by
  rw [schurResolventScalarInfinity, schurInvPowerLScalar]
  have hvec : schurResolventVectorInfinity a = -schurInvPowerVector a := by
    ext i
    simp [schurResolventVectorInfinity, schurInvPowerVector]
  rw [hvec, neg_dotProduct]

lemma schurInvLeftResolventScalar_zero
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (K : Matrix ι ι Complex) (a : ι → Complex) :
    schurInvLeftResolventScalar K a 0 =
      -schurInvLeftPowerScalar K a 1 := by
  have hvec : schurResolventVector a 0 = -schurPowerVector a 1 := by
    ext i
    simp [schurResolventVector, schurPowerVector]
  rw [schurInvLeftResolventScalar, schurInvLeftPowerScalar, hvec]
  simp [Matrix.mulVec_neg, dotProduct_neg]

lemma schurInvLeftPowerScalar_one_eq_of_zero_coeff
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (K : Matrix ι ι Complex) (a : ι → Complex)
    (M1 : Complex) (F : PowerSeries Complex)
    (h0 : PowerSeries.coeff 0 F = -M1)
    (hres : schurInvLeftResolventScalar K a 0 = PowerSeries.coeff 0 F) :
    schurInvLeftPowerScalar K a 1 = M1 := by
  have hzero := schurInvLeftResolventScalar_zero K a
  rw [hres, h0] at hzero
  exact (neg_inj.mp hzero).symm

lemma schurInvLeftPowerScalar_three_eq_of_second_coeff
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (K : Matrix ι ι Complex) (a : ι → Complex)
    (M1 M3 c2 : Complex)
    (hM1 : schurInvLeftPowerScalar K a 1 = M1)
    (hM3def : M3 = M1 - c2)
    (hcoeff :
      schurInvLeftPowerScalar K a 1 - schurInvLeftPowerScalar K a 3 = c2) :
    schurInvLeftPowerScalar K a 3 = M3 := by
  rw [hM3def, ← hM1, ← hcoeff]
  ring

lemma schurInvLeftPowerScalar_eq_neg_powerScalar_invVector_of_inv_skew
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (K : Matrix ι ι Complex) (a : ι → Complex) (m : Nat)
    (hKinv : K⁻¹.transpose = -K⁻¹) :
    schurInvLeftPowerScalar K a m =
      -schurPowerScalar K a (schurInvPowerVector a) m := by
  simpa [schurInvLeftPowerScalar, schurPowerScalar] using
    dotProduct_mulVec_eq_neg_reverse_of_transpose_eq_neg_complex K⁻¹ hKinv
      (schurInvPowerVector a) (schurPowerVector a m)

lemma schurInvPowerLScalar_eq_neg_inv_mulVec_apply_of_inv_skew
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (K : Matrix ι ι Complex) (a : ι → Complex) (e : ι)
    (hKinv : K⁻¹.transpose = -K⁻¹) :
    schurInvPowerLScalar K a e =
      -((K⁻¹.mulVec (schurInvPowerVector a)) e) := by
  have h :=
    dotProduct_mulVec_eq_neg_reverse_of_transpose_eq_neg_complex K⁻¹ hKinv
      (schurInvPowerVector a) (Pi.single e (1 : Complex))
  simpa [schurInvPowerLScalar, single_one_dotProduct] using h

lemma schurInvLeftResolventScalar_eq_neg_resolventScalar_invVector_of_inv_skew
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (K : Matrix ι ι Complex) (a : ι → Complex) (z : Complex)
    (hKinv : K⁻¹.transpose = -K⁻¹) :
    schurInvLeftResolventScalar K a z =
      -schurResolventScalar K a (schurInvPowerVector a) z := by
  simpa [schurInvLeftResolventScalar, schurResolventScalar] using
    dotProduct_mulVec_eq_neg_reverse_of_transpose_eq_neg_complex K⁻¹ hKinv
      (schurInvPowerVector a) (schurResolventVector a z)

lemma schurInvLeftRemainderScalar_eq_neg_remainderScalar_invVector_of_inv_skew
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (K : Matrix ι ι Complex) (a : ι → Complex) (z : Complex)
    (hKinv : K⁻¹.transpose = -K⁻¹) :
    schurInvLeftRemainderScalar K a z =
      -schurRemainderScalar K a (schurInvPowerVector a) z := by
  simpa [schurInvLeftRemainderScalar, schurRemainderScalar] using
    dotProduct_mulVec_eq_neg_reverse_of_transpose_eq_neg_complex K⁻¹ hKinv
      (schurInvPowerVector a) (schurResolventExpansionRemainder a z)

lemma schurResolventScalar_add
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (K : Matrix ι ι Complex) (a : ι → Complex)
    (u v : ι → Complex) (z : Complex) :
    schurResolventScalar K a (u + v) z =
      schurResolventScalar K a u z + schurResolventScalar K a v z := by
  simp [schurResolventScalar, Matrix.mulVec_add, dotProduct_add]

lemma schurResolventScalar_smul
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (K : Matrix ι ι Complex) (a : ι → Complex)
    (c : Complex) (u : ι → Complex) (z : Complex) :
    schurResolventScalar K a (c • u) z =
      c * schurResolventScalar K a u z := by
  simp [schurResolventScalar, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]

lemma schurResolventScalarInfinity_add
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (K : Matrix ι ι Complex) (a : ι → Complex)
    (u v : ι → Complex) :
    schurResolventScalarInfinity K a (u + v) =
      schurResolventScalarInfinity K a u +
        schurResolventScalarInfinity K a v := by
  simp [schurResolventScalarInfinity, Matrix.mulVec_add, dotProduct_add]

lemma schurResolventScalarInfinity_smul
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (K : Matrix ι ι Complex) (a : ι → Complex)
    (c : Complex) (u : ι → Complex) :
    schurResolventScalarInfinity K a (c • u) =
      c * schurResolventScalarInfinity K a u := by
  simp [schurResolventScalarInfinity, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]

lemma schurResolventVector_expansion_order_one
    {ι : Type*} (a : ι → Complex) (z : Complex) (i : ι)
    (hden : 1 - a i * z ≠ 0) :
    schurResolventVector a z i =
      -a i + z * (1 - a i ^ 2) / (1 - a i * z) := by
  have hden' : 1 - z * a i ≠ 0 := by
    simpa [mul_comm] using hden
  unfold schurResolventVector
  field_simp [hden, hden']
  ring_nf

lemma schurResolventVector_expansion_order_two
    {ι : Type*} (a : ι → Complex) (z : Complex) (i : ι)
    (hden : 1 - a i * z ≠ 0) :
    schurResolventVector a z i =
      -a i + z * (1 - a i ^ 2) +
        z ^ 2 * (a i - a i ^ 3) / (1 - a i * z) := by
  have hden' : 1 - z * a i ≠ 0 := by
    simpa [mul_comm] using hden
  unfold schurResolventVector
  field_simp [hden, hden']
  ring_nf

lemma schurResolventVector_expansion_order_three
    {ι : Type*} (a : ι → Complex) (z : Complex) (i : ι)
    (hden : 1 - a i * z ≠ 0) :
    schurResolventVector a z i =
      -a i + z * (1 - a i ^ 2) + z ^ 2 * (a i - a i ^ 3) +
        z ^ 3 * (a i ^ 2 - a i ^ 4) / (1 - a i * z) := by
  have hden' : 1 - z * a i ≠ 0 := by
    simpa [mul_comm] using hden
  unfold schurResolventVector
  field_simp [hden, hden']
  ring_nf

lemma schurResolventVector_expansion_order_three_vector
    {ι : Type*} (a : ι → Complex) (z : Complex)
    (hden : ∀ i, 1 - a i * z ≠ 0) :
    schurResolventVector a z =
      -schurPowerVector a 1 +
        z • (schurPowerVector a 0 - schurPowerVector a 2) +
        z ^ 2 • (schurPowerVector a 1 - schurPowerVector a 3) +
        schurResolventExpansionRemainder a z := by
  ext i
  rw [schurResolventVector_expansion_order_three a z i (hden i)]
  simp [schurPowerVector, schurResolventExpansionRemainder]

lemma schurResolventVector_dotProduct_expansion_order_three
    {ι : Type*} [Fintype ι] (a : ι → Complex) (z : Complex)
    (w : ι → Complex) (hden : ∀ i, 1 - a i * z ≠ 0) :
    dotProduct (schurResolventVector a z) w =
      -dotProduct (schurPowerVector a 1) w +
        z * dotProduct (schurPowerVector a 0 - schurPowerVector a 2) w +
        z ^ 2 * dotProduct (schurPowerVector a 1 - schurPowerVector a 3) w +
        dotProduct (schurResolventExpansionRemainder a z) w := by
  rw [schurResolventVector_expansion_order_three_vector a z hden]
  simp [add_dotProduct, sub_dotProduct, smul_eq_mul]

lemma schurResolventScalar_expansion_order_three
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (K : Matrix ι ι Complex) (a : ι → Complex) (u : ι → Complex)
    (z : Complex) (hden : ∀ i, 1 - a i * z ≠ 0) :
    schurResolventScalar K a u z =
      -schurPowerScalar K a u 1 +
        z * (schurPowerScalar K a u 0 - schurPowerScalar K a u 2) +
        z ^ 2 * (schurPowerScalar K a u 1 - schurPowerScalar K a u 3) +
        schurRemainderScalar K a u z := by
  rw [schurResolventScalar, schurPowerScalar, schurRemainderScalar]
  rw [schurResolventVector_dotProduct_expansion_order_three a z (K⁻¹.mulVec u) hden]
  simp [schurPowerScalar, sub_dotProduct]

lemma schurResolventScalar_single_expansion_order_three
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (K : Matrix ι ι Complex) (a : ι → Complex) (e : ι)
    (z : Complex) (hden : ∀ i, 1 - a i * z ≠ 0) :
    schurResolventScalar K a (Pi.single e (1 : Complex)) z =
      -schurLScalar K a e 1 +
        z * (schurLScalar K a e 0 - schurLScalar K a e 2) +
        z ^ 2 * (schurLScalar K a e 1 - schurLScalar K a e 3) +
        schurRemainderScalar K a (Pi.single e (1 : Complex)) z := by
  simpa [schurLScalar] using
    schurResolventScalar_expansion_order_three K a (Pi.single e (1 : Complex)) z hden

lemma schurInvLeftResolventScalar_expansion_order_three
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (K : Matrix ι ι Complex) (a : ι → Complex)
    (z : Complex) (hden : ∀ i, 1 - a i * z ≠ 0) :
    schurInvLeftResolventScalar K a z =
      -schurInvLeftPowerScalar K a 1 +
        z * (schurInvLeftPowerScalar K a 0 - schurInvLeftPowerScalar K a 2) +
        z ^ 2 * (schurInvLeftPowerScalar K a 1 - schurInvLeftPowerScalar K a 3) +
        schurInvLeftRemainderScalar K a z := by
  rw [schurInvLeftResolventScalar, schurInvLeftPowerScalar,
    schurInvLeftRemainderScalar]
  rw [schurResolventVector_expansion_order_three_vector a z hden]
  simp [schurInvLeftPowerScalar, Matrix.mulVec_add, Matrix.mulVec_smul,
    Matrix.mulVec_neg, dotProduct_add, dotProduct_smul, sub_eq_add_neg,
    smul_eq_mul]
  ring

lemma schurResolventProduct_neg_one {ι : Type*} (s : Finset ι) (a : ι → Complex)
    (hden : ∀ i ∈ s, 1 + a i ≠ 0) (heven : Even s.card) :
    schurResolventProduct s a (-1) = 1 := by
  unfold schurResolventProduct
  calc
    (∏ i ∈ s, schurResolventVector a (-1) i) =
        ∏ _i ∈ s, (-1 : Complex) := by
      refine prod_congr rfl ?_
      intro i hi
      exact schurResolventVector_neg_one a i (hden i hi)
    _ = 1 := by
      rcases heven with ⟨k, hk⟩
      rw [prod_const, hk, show k + k = 2 * k by omega, pow_mul]
      norm_num

lemma schurResolventProduct_zero_eq_prod_of_even
    {ι : Type*} (s : Finset ι) (a : ι → Complex) (heven : Even s.card) :
    schurResolventProduct s a 0 = ∏ i ∈ s, a i := by
  unfold schurResolventProduct
  calc
    (∏ i ∈ s, schurResolventVector a 0 i) =
        ∏ i ∈ s, -a i := by
      exact prod_congr rfl fun i _hi => schurResolventVector_zero a i
    _ = (-1 : Complex) ^ s.card * ∏ i ∈ s, a i := by
      exact Finset.prod_neg (s := s) (f := fun i => a i)
    _ = ∏ i ∈ s, a i := by
      rw [show (-1 : Complex) ^ s.card = 1 by exact Even.neg_one_pow heven]
      ring

lemma schurResolventProduct_zero_sq_eq_prod_sq
    {ι : Type*} (s : Finset ι) (a : ι → Complex) :
    schurResolventProduct s a 0 ^ 2 = ∏ i ∈ s, a i ^ 2 := by
  unfold schurResolventProduct
  have hprod :
      (∏ i ∈ s, schurResolventVector a 0 i) = ∏ i ∈ s, -a i := by
    exact prod_congr rfl fun i _hi => schurResolventVector_zero a i
  rw [hprod]
  calc
    (∏ i ∈ s, -a i) ^ 2 = ∏ i ∈ s, (-a i) ^ 2 := by
      rw [Finset.prod_pow]
    _ = ∏ i ∈ s, a i ^ 2 := by
      refine prod_congr rfl ?_
      intro i _hi
      ring

lemma schurResolventProduct_eq_prod_mul_normalized_of_even
    {ι : Type*} (s : Finset ι) (a : ι → Complex) (z : Complex)
    (ha : ∀ i ∈ s, a i ≠ 0) (heven : Even s.card) :
    schurResolventProduct s a z =
      (∏ i ∈ s, a i) * schurNormalizedResolventProduct s a z := by
  unfold schurResolventProduct schurNormalizedResolventProduct
  calc
    (∏ i ∈ s, schurResolventVector a z i) =
        ∏ i ∈ s, (-a i) * schurNormalizedResolventVector a z i := by
      refine prod_congr rfl ?_
      intro i hi
      exact schurResolventVector_eq_neg_mul_normalized a z i (ha i hi)
    _ = (∏ i ∈ s, -a i) *
        (∏ i ∈ s, schurNormalizedResolventVector a z i) := by
      rw [Finset.prod_mul_distrib]
    _ = ((-1 : Complex) ^ s.card * ∏ i ∈ s, a i) *
        (∏ i ∈ s, schurNormalizedResolventVector a z i) := by
      rw [Finset.prod_neg]
    _ = (∏ i ∈ s, a i) *
        (∏ i ∈ s, schurNormalizedResolventVector a z i) := by
      rw [show (-1 : Complex) ^ s.card = 1 by exact Even.neg_one_pow heven]
      ring

lemma schurResolventProductInfinity_eq_inv_prod_of_even
    {ι : Type*} (s : Finset ι) (a : ι → Complex) (heven : Even s.card) :
    schurResolventProductInfinity s a =
      (∏ i ∈ s, a i)⁻¹ := by
  change (∏ i ∈ s, -(a i)⁻¹) = (∏ i ∈ s, a i)⁻¹
  calc
    (∏ i ∈ s, -(a i)⁻¹) =
        (-1 : Complex) ^ s.card * ∏ i ∈ s, (a i)⁻¹ := by
      exact Finset.prod_neg (s := s) (f := fun i => (a i)⁻¹)
    _ = (∏ i ∈ s, a i)⁻¹ := by
      rw [show (-1 : Complex) ^ s.card = 1 by exact Even.neg_one_pow heven]
      simp [Finset.prod_inv_distrib]

lemma schurLScalar_one_eq_neg_prod_of_resolventScalar_zero
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (K : Matrix ι ι Complex) (a : ι → Complex) (e : ι)
    (heven : Even (Fintype.card ι))
    (hres :
      schurResolventScalar K a (Pi.single e (1 : Complex)) 0 =
        schurResolventProduct (univ : Finset ι) a 0) :
    schurLScalar K a e 1 = -(∏ i, a i) := by
  have hzero := schurResolventScalar_single_zero K a e
  rw [hres] at hzero
  have hprod :
      schurResolventProduct (univ : Finset ι) a 0 = ∏ i, a i :=
    schurResolventProduct_zero_eq_prod_of_even (univ : Finset ι) a
      (by simpa using heven)
  rw [hprod] at hzero
  have hneg : -schurLScalar K a e 1 = ∏ i, a i := hzero.symm
  rw [← hneg]
  ring

lemma schurInvPowerLScalar_eq_neg_inv_prod_of_resolventScalarInfinity
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (K : Matrix ι ι Complex) (a : ι → Complex) (e : ι)
    (heven : Even (Fintype.card ι))
    (hres :
      schurResolventScalarInfinity K a (Pi.single e (1 : Complex)) =
        schurResolventProductInfinity (univ : Finset ι) a) :
    schurInvPowerLScalar K a e = -((∏ i, a i)⁻¹) := by
  have hinf := schurResolventScalarInfinity_single K a e
  rw [hres] at hinf
  have hprod :
      schurResolventProductInfinity (univ : Finset ι) a = (∏ i, a i)⁻¹ :=
    schurResolventProductInfinity_eq_inv_prod_of_even (univ : Finset ι) a
      (by simpa using heven)
  rw [hprod] at hinf
  have hneg : -schurInvPowerLScalar K a e = (∏ i, a i)⁻¹ := hinf.symm
  rw [← hneg]
  ring

lemma schurLScalar_three_eq_of_second_coeff
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (K : Matrix ι ι Complex) (a : ι → Complex) (e : ι)
    (L1 L3 c2 : Complex)
    (hL1 : schurLScalar K a e 1 = L1)
    (hL3def : L3 = L1 - c2)
    (hcoeff : schurLScalar K a e 1 - schurLScalar K a e 3 = c2) :
    schurLScalar K a e 3 = L3 := by
  rw [hL3def, ← hL1, ← hcoeff]
  ring

lemma schurResolventProductInfinity_sq_eq_inv_prod_sq
    {ι : Type*} (s : Finset ι) (a : ι → Complex) :
    schurResolventProductInfinity s a ^ 2 =
      (∏ i ∈ s, a i ^ 2)⁻¹ := by
  unfold schurResolventProductInfinity schurResolventVectorInfinity
  calc
    (∏ i ∈ s, -(a i)⁻¹) ^ 2 =
        ∏ i ∈ s, (-(a i)⁻¹) ^ 2 := by
      rw [Finset.prod_pow]
    _ = ∏ i ∈ s, (a i ^ 2)⁻¹ := by
      refine Finset.prod_congr rfl ?_
      intro i _hi
      simp [pow_two]
    _ = (∏ i ∈ s, a i ^ 2)⁻¹ := by
      simp [Finset.prod_inv_distrib]

lemma schurKOneRegularized_zero (n : Nat) :
    schurKOneRegularized n ⟨0, by omega⟩ = -1 := by
  simp [schurKOneRegularized]

lemma schurKOneRegularized_of_ne_zero (n : Nat) (i : Fin (n + 1))
    (hi0 : i.val ≠ 0) :
    schurKOneRegularized n i = 1 := by
  simp [schurKOneRegularized, hi0]

lemma schurKOneRegularized_eq_one_sub_two_single (n : Nat) :
    schurKOneRegularized n =
      fun i : Fin (n + 1) =>
        1 - 2 * Pi.single (⟨0, by omega⟩ : Fin (n + 1)) (1 : Complex) i := by
  ext i
  by_cases hi : i = (⟨0, by omega⟩ : Fin (n + 1))
  · subst i
    simp [schurKOneRegularized]
    norm_num
  · have hival : i.val ≠ 0 := by
      intro hval
      exact hi (Fin.ext hval)
    rw [schurKOneRegularized_of_ne_zero n i hival, Pi.single_eq_of_ne hi]
    norm_num

lemma schurKMinusOne_apply (n : Nat) (i : Fin (n + 1)) :
    schurKMinusOne n i = -1 := by
  rfl

lemma schurKMinusOne_add_schurKOneRegularized
    (n : Nat) :
    schurKMinusOne n + schurKOneRegularized n =
      fun i : Fin (n + 1) =>
        -2 * Pi.single (⟨0, by omega⟩ : Fin (n + 1)) (1 : Complex) i := by
  ext i
  rw [schurKOneRegularized_eq_one_sub_two_single n]
  simp [schurKMinusOne]
  ring

lemma schurSingle_zero_eq_neg_half_smul_boundary_sum
    (n : Nat) :
    Pi.single (⟨0, by omega⟩ : Fin (n + 1)) (1 : Complex) =
      (-1 / 2 : Complex) • (schurKMinusOne n + schurKOneRegularized n) := by
  ext i
  rw [schurKMinusOne_add_schurKOneRegularized n]
  simp
  ring

lemma schurResolventScalar_single_eq_of_boundary_resolvent_scalars
    (n : Nat) (K : Matrix (Fin (n + 1)) (Fin (n + 1)) Complex)
    (a : Fin (n + 1) → Complex) (z P : Complex)
    (hminus :
      schurResolventScalar K a (schurKMinusOne n) z = 1 - P)
    (hplus :
      schurResolventScalar K a (schurKOneRegularized n) z = -(P + 1)) :
    schurResolventScalar K a
        (Pi.single (⟨0, by omega⟩ : Fin (n + 1)) (1 : Complex)) z = P := by
  rw [schurSingle_zero_eq_neg_half_smul_boundary_sum n]
  rw [schurResolventScalar_smul, schurResolventScalar_add, hminus, hplus]
  ring

lemma schurResolventScalarInfinity_single_eq_of_boundary_resolvent_scalars
    (n : Nat) (K : Matrix (Fin (n + 1)) (Fin (n + 1)) Complex)
    (a : Fin (n + 1) → Complex) (P : Complex)
    (hminus :
      schurResolventScalarInfinity K a (schurKMinusOne n) = 1 - P)
    (hplus :
      schurResolventScalarInfinity K a (schurKOneRegularized n) = -(P + 1)) :
    schurResolventScalarInfinity K a
        (Pi.single (⟨0, by omega⟩ : Fin (n + 1)) (1 : Complex)) = P := by
  rw [schurSingle_zero_eq_neg_half_smul_boundary_sum n]
  rw [schurResolventScalarInfinity_smul, schurResolventScalarInfinity_add,
    hminus, hplus]
  ring

lemma schurBoundaryMinus_resolventInfinity_eq_of_inv_nodes_zero
    {n : Nat} (K : Matrix (Fin (n + 1)) (Fin (n + 1)) Complex)
    (a : Fin (n + 1) → Complex)
    (hzero :
      schurResolventScalar K (fun k => (a k)⁻¹) (schurKMinusOne n) 0 =
        1 -
          schurResolventProduct (univ : Finset (Fin (n + 1)))
            (fun k => (a k)⁻¹) 0) :
    schurResolventScalarInfinity K a (schurKMinusOne n) =
      1 - schurResolventProductInfinity (univ : Finset (Fin (n + 1))) a := by
  rw [← schurResolventScalar_inv_nodes_zero K a (schurKMinusOne n)]
  rw [← schurResolventProduct_inv_nodes_zero (univ : Finset (Fin (n + 1))) a]
  exact hzero

lemma schurKOneRegularized_prod_univ (n : Nat) :
    (∏ i : Fin (n + 1), schurKOneRegularized n i) = -1 := by
  rw [Fin.prod_univ_succ]
  simp [schurKOneRegularized]

lemma matrix_inv_mulVec_mulVec_sub_self
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (K : Matrix ι ι Complex) [Invertible K] (u : ι → Complex) :
    K⁻¹.mulVec (K.mulVec u - u) = u - K⁻¹.mulVec u := by
  ext i
  simp [Matrix.mulVec_sub, Matrix.mulVec_mulVec, Matrix.inv_mul_of_invertible]

lemma schurBoundaryMinus_resolvent_square_of_product_det_formula
    {n : Nat} (K : Matrix (Fin (n + 1)) (Fin (n + 1)) Complex) [Invertible K]
    (a : Fin (n + 1) → Complex) (z : Complex)
    (hKdef : K = fun i j => schurKernel a i j)
    (hbase : K.det = schurPairProductFin a ^ 2)
    (haug : schurProductDetFormula (schurAugmentedNodeFin a z (-1)))
    (hKdet : K.det ≠ 0)
    (hz : 1 + z ≠ 0)
    (hneg : ∀ i : Fin (n + 1), 1 + a i ≠ 0)
    (heven : Even (n + 1)) :
    (1 - schurResolventScalar K a (schurKMinusOne n) z) ^ 2 =
      (schurResolventProduct (univ : Finset (Fin (n + 1))) a z) ^ 2 := by
  have hvec :
      schurResolventVector a (-1) = schurKMinusOne n := by
    ext i
    exact schurResolventVector_neg_one a i (hneg i)
  have hminus :
      schurResolventProduct (univ : Finset (Fin (n + 1))) a (-1) = 1 := by
    exact
      schurResolventProduct_neg_one
        (univ : Finset (Fin (n + 1))) a
        (by
          intro i _hi
          exact hneg i)
        (by simpa using heven)
  have hkernel : schurScalarKernel z (-1) = -1 := by
    unfold schurScalarKernel
    have hden : 1 - z * (-1 : Complex) = 1 + z := by ring
    rw [hden]
    field_simp [hz]
    ring
  have hfrac : ((-1 - z) / (1 - z * (-1 : Complex))) = -1 := by
    have hden : 1 - z * (-1 : Complex) = 1 + z := by ring
    rw [hden]
    field_simp [hz]
    ring
  have hsquare :=
    schurAugmented_resolvent_square_of_product_det_formula
      K a z (-1) hKdef hbase haug hKdet
  rw [hvec, hminus, hkernel, hfrac] at hsquare
  ring_nf at hsquare ⊢
  exact hsquare

lemma schurBoundaryMinus_resolvent_eq_of_product_det_formula
    {n : Nat} (K : Matrix (Fin (n + 1)) (Fin (n + 1)) Complex) [Invertible K]
    (a : Fin (n + 1) → Complex) (z : Complex)
    (hKdef : K = fun i j => schurKernel a i j)
    (hbase : K.det = schurPairProductFin a ^ 2)
    (haug : schurProductDetFormula (schurAugmentedNodeFin a z (-1)))
    (hKdet : K.det ≠ 0)
    (hz : 1 + z ≠ 0)
    (hneg : ∀ i : Fin (n + 1), 1 + a i ≠ 0)
    (heven : Even (n + 1))
    (hsign :
      1 - schurResolventScalar K a (schurKMinusOne n) z +
          schurResolventProduct (univ : Finset (Fin (n + 1))) a z ≠ 0) :
    schurResolventScalar K a (schurKMinusOne n) z =
      1 - schurResolventProduct (univ : Finset (Fin (n + 1))) a z := by
  let R : Complex := schurResolventScalar K a (schurKMinusOne n) z
  let P : Complex := schurResolventProduct (univ : Finset (Fin (n + 1))) a z
  have hsquare :
      (1 - R) ^ 2 = P ^ 2 := by
    simpa [R, P] using
      schurBoundaryMinus_resolvent_square_of_product_det_formula
        K a z hKdef hbase haug hKdet hz hneg heven
  rcases eq_or_eq_neg_of_sq_eq_sq (1 - R) P hsquare with h | h
  · calc
      R = 1 - (1 - R) := by ring
      _ = 1 - P := by rw [h]
  · exfalso
    apply hsign
    dsimp [R, P] at h ⊢
    rw [h]
    ring

lemma schurBoundaryMinus_resolventInfinity_eq_of_inv_nodes_product_det_formula
    {n : Nat} (K : Matrix (Fin (n + 1)) (Fin (n + 1)) Complex) [Invertible K]
    (a : Fin (n + 1) → Complex)
    (hKdef : K = fun i j => schurKernel (fun k => (a k)⁻¹) i j)
    (hbase : K.det = schurPairProductFin (fun k => (a k)⁻¹) ^ 2)
    (haug :
      schurProductDetFormula
        (schurAugmentedNodeFin (fun k => (a k)⁻¹) 0 (-1)))
    (hKdet : K.det ≠ 0)
    (hneg : ∀ i : Fin (n + 1), 1 + (a i)⁻¹ ≠ 0)
    (heven : Even (n + 1))
    (hsign :
      1 -
          schurResolventScalar K (fun k => (a k)⁻¹) (schurKMinusOne n) 0 +
        schurResolventProduct (univ : Finset (Fin (n + 1)))
          (fun k => (a k)⁻¹) 0 ≠ 0) :
    schurResolventScalarInfinity K a (schurKMinusOne n) =
      1 - schurResolventProductInfinity (univ : Finset (Fin (n + 1))) a := by
  apply schurBoundaryMinus_resolventInfinity_eq_of_inv_nodes_zero
    (K := K) (a := a)
  exact schurBoundaryMinus_resolvent_eq_of_product_det_formula
    (K := K) (a := fun k : Fin (n + 1) => (a k)⁻¹) (z := 0)
    hKdef hbase haug hKdet (by norm_num) hneg heven hsign

lemma vsemirnovSchurMatrix_apply
    (p n : Nat) [Fact p.Prime] (omega : Complex)
    (i j : Fin (n + 1)) :
    vsemirnovSchurMatrix p n omega i j =
      (vsemirnovA p omega j.val - vsemirnovA p omega i.val) /
        (1 - vsemirnovA p omega i.val * vsemirnovA p omega j.val) := by
  rfl

lemma vsemirnovSchurMatrix_transpose
    (p n : Nat) [Fact p.Prime] (omega : Complex) :
    (vsemirnovSchurMatrix p n omega).transpose =
      -(vsemirnovSchurMatrix p n omega) := by
  ext i j
  change
    schurKernel (fun k : Fin (n + 1) => vsemirnovA p omega k.val) j i =
      -schurKernel (fun k : Fin (n + 1) => vsemirnovA p omega k.val) i j
  exact schurKernel_swap (fun k : Fin (n + 1) => vsemirnovA p omega k.val) i j

def vsemirnovSchurAugmentedMatrix
    (p n : Nat) [Fact p.Prime] (omega z w : Complex) :
    Matrix (Fin (n + 1) ⊕ Fin 2) (Fin (n + 1) ⊕ Fin 2) Complex :=
  schurAugmentedMatrix (vsemirnovSchurMatrix p n omega)
    (fun k : Fin (n + 1) => vsemirnovA p omega k.val) z w

def vsemirnovSchurAugmentedMatrixFin
    (p n : Nat) [Fact p.Prime] (omega z w : Complex) :
    Matrix (Fin (n + 3)) (Fin (n + 3)) Complex :=
  schurAugmentedMatrixFin (vsemirnovSchurMatrix p n omega)
    (fun k : Fin (n + 1) => vsemirnovA p omega k.val) z w

lemma vsemirnovSchurAugmentedMatrix_eq_schurKernel_sum
    (p n : Nat) [Fact p.Prime] (omega z w : Complex) :
    vsemirnovSchurAugmentedMatrix p n omega z w =
      fun i j =>
        schurKernel
          (schurAugmentedNode
            (fun k : Fin (n + 1) => vsemirnovA p omega k.val) z w) i j := by
  simpa [vsemirnovSchurAugmentedMatrix, vsemirnovSchurMatrix] using
    schurAugmentedMatrix_eq_schurKernel_sum
      (fun k : Fin (n + 1) => vsemirnovA p omega k.val) z w

lemma vsemirnovSchurAugmentedMatrixFin_eq_schurKernel
    (p n : Nat) [Fact p.Prime] (omega z w : Complex) :
    vsemirnovSchurAugmentedMatrixFin p n omega z w =
      fun i j =>
        schurKernel
          (schurAugmentedNodeFin
            (fun k : Fin (n + 1) => vsemirnovA p omega k.val) z w) i j := by
  simpa [vsemirnovSchurAugmentedMatrixFin, vsemirnovSchurMatrix] using
    schurAugmentedMatrixFin_eq_schurKernel
      (fun k : Fin (n + 1) => vsemirnovA p omega k.val) z w

lemma vsemirnovSchurAugmentedMatrixFin_det
    (p n : Nat) [Fact p.Prime] (omega z w : Complex) :
    (vsemirnovSchurAugmentedMatrixFin p n omega z w).det =
      (vsemirnovSchurAugmentedMatrix p n omega z w).det := by
  simpa [vsemirnovSchurAugmentedMatrixFin, vsemirnovSchurAugmentedMatrix] using
    schurAugmentedMatrixFin_det (vsemirnovSchurMatrix p n omega)
      (fun k : Fin (n + 1) => vsemirnovA p omega k.val) z w

lemma vsemirnovSchurAugmentedMatrix_det
    (p n : Nat) [Fact p.Prime] (omega z w : Complex)
    [Invertible (vsemirnovSchurMatrix p n omega)] :
    (vsemirnovSchurAugmentedMatrix p n omega z w).det =
      (vsemirnovSchurMatrix p n omega).det *
        (((w - z) / (1 - z * w)) +
          schurResolventScalar (vsemirnovSchurMatrix p n omega)
            (fun k : Fin (n + 1) => vsemirnovA p omega k.val)
            (schurResolventVector
              (fun k : Fin (n + 1) => vsemirnovA p omega k.val) w) z) ^ 2 := by
  simpa [vsemirnovSchurAugmentedMatrix] using
    schurAugmentedMatrix_det (vsemirnovSchurMatrix p n omega)
      (vsemirnovSchurMatrix_transpose p n omega)
      (fun k : Fin (n + 1) => vsemirnovA p omega k.val) z w

lemma vsemirnovSchurAugmented_resolvent_square_of_det
    (p n : Nat) [Fact p.Prime] (omega z w target : Complex)
    [Invertible (vsemirnovSchurMatrix p n omega)]
    (hdet :
      (vsemirnovSchurAugmentedMatrix p n omega z w).det =
        (vsemirnovSchurMatrix p n omega).det * target ^ 2)
    (hKdet : (vsemirnovSchurMatrix p n omega).det ≠ 0) :
    (((w - z) / (1 - z * w)) +
        schurResolventScalar (vsemirnovSchurMatrix p n omega)
          (fun k : Fin (n + 1) => vsemirnovA p omega k.val)
          (schurResolventVector
            (fun k : Fin (n + 1) => vsemirnovA p omega k.val) w) z) ^ 2 =
      target ^ 2 := by
  simpa [vsemirnovSchurAugmentedMatrix] using
    schurAugmented_resolvent_square_of_det
      (vsemirnovSchurMatrix p n omega)
      (vsemirnovSchurMatrix_transpose p n omega)
      (fun k : Fin (n + 1) => vsemirnovA p omega k.val) z w target hdet hKdet

lemma vsemirnovSchurAugmented_resolvent_square_of_fin_kernel_product_det
    (p n : Nat) [Fact p.Prime] (omega z w : Complex)
    [Invertible (vsemirnovSchurMatrix p n omega)]
    (hbase :
      (vsemirnovSchurMatrix p n omega).det =
        vsemirnovSchurPairProduct p n omega ^ 2)
    (haug :
      Matrix.det
        ((fun i j =>
          schurKernel
            (schurAugmentedNodeFin
              (fun k : Fin (n + 1) => vsemirnovA p omega k.val) z w) i j) :
          Matrix (Fin (n + 3)) (Fin (n + 3)) Complex) =
        schurPairProductFin
          (schurAugmentedNodeFin
            (fun k : Fin (n + 1) => vsemirnovA p omega k.val) z w) ^ 2)
    (hKdet : (vsemirnovSchurMatrix p n omega).det ≠ 0) :
    (((w - z) / (1 - z * w)) +
        schurResolventScalar (vsemirnovSchurMatrix p n omega)
          (fun k : Fin (n + 1) => vsemirnovA p omega k.val)
          (schurResolventVector
            (fun k : Fin (n + 1) => vsemirnovA p omega k.val) w) z) ^ 2 =
      (schurResolventProduct (Finset.univ : Finset (Fin (n + 1)))
          (fun k : Fin (n + 1) => vsemirnovA p omega k.val) z *
        schurResolventProduct (Finset.univ : Finset (Fin (n + 1)))
          (fun k : Fin (n + 1) => vsemirnovA p omega k.val) w *
        schurScalarKernel z w) ^ 2 := by
  simpa [vsemirnovSchurPairProduct] using
    schurAugmented_resolvent_square_of_fin_kernel_product_det
      (vsemirnovSchurMatrix p n omega)
      (fun k : Fin (n + 1) => vsemirnovA p omega k.val) z w
      (by rfl) hbase haug hKdet

lemma vsemirnovSchurAugmented_resolvent_square_of_product_det_formula
    (p n : Nat) [Fact p.Prime] (omega z w : Complex)
    [Invertible (vsemirnovSchurMatrix p n omega)]
    (hbase : vsemirnovSchurProductDetFormula p n omega)
    (haug :
      schurProductDetFormula
        (schurAugmentedNodeFin
          (fun k : Fin (n + 1) => vsemirnovA p omega k.val) z w))
    (hKdet : (vsemirnovSchurMatrix p n omega).det ≠ 0) :
    (((w - z) / (1 - z * w)) +
        schurResolventScalar (vsemirnovSchurMatrix p n omega)
          (fun k : Fin (n + 1) => vsemirnovA p omega k.val)
          (schurResolventVector
            (fun k : Fin (n + 1) => vsemirnovA p omega k.val) w) z) ^ 2 =
      (schurResolventProduct (Finset.univ : Finset (Fin (n + 1)))
          (fun k : Fin (n + 1) => vsemirnovA p omega k.val) z *
        schurResolventProduct (Finset.univ : Finset (Fin (n + 1)))
          (fun k : Fin (n + 1) => vsemirnovA p omega k.val) w *
        schurScalarKernel z w) ^ 2 := by
  exact
    vsemirnovSchurAugmented_resolvent_square_of_fin_kernel_product_det
      p n omega z w hbase haug hKdet

lemma vsemirnovSchurProductDetFormula_augmented_of_resolvent_identity
    (p n : Nat) [Fact p.Prime] (omega z w : Complex)
    [Invertible (vsemirnovSchurMatrix p n omega)]
    (hbase : vsemirnovSchurProductDetFormula p n omega)
    (hres :
      ((w - z) / (1 - z * w)) +
          schurResolventScalar (vsemirnovSchurMatrix p n omega)
            (fun k : Fin (n + 1) => vsemirnovA p omega k.val)
            (schurResolventVector
              (fun k : Fin (n + 1) => vsemirnovA p omega k.val) w) z =
        schurResolventProduct (Finset.univ : Finset (Fin (n + 1)))
            (fun k : Fin (n + 1) => vsemirnovA p omega k.val) z *
          schurResolventProduct (Finset.univ : Finset (Fin (n + 1)))
            (fun k : Fin (n + 1) => vsemirnovA p omega k.val) w *
          schurScalarKernel z w) :
    schurProductDetFormula
      (schurAugmentedNodeFin
        (fun k : Fin (n + 1) => vsemirnovA p omega k.val) z w) := by
  apply
    schurProductDetFormula_augmented_of_resolvent_identity
      (K := vsemirnovSchurMatrix p n omega)
      (a := fun k : Fin (n + 1) => vsemirnovA p omega k.val)
      (z := z) (w := w)
  · rfl
  · simpa [vsemirnovSchurProductDetFormula, vsemirnovSchurPairProduct] using hbase
  · exact hres

lemma vsemirnovSchurProductDetFormula_augmented_of_resolvent_square
    (p n : Nat) [Fact p.Prime] (omega z w : Complex)
    [Invertible (vsemirnovSchurMatrix p n omega)]
    (hbase : vsemirnovSchurProductDetFormula p n omega)
    (hsquare :
      (((w - z) / (1 - z * w)) +
          schurResolventScalar (vsemirnovSchurMatrix p n omega)
            (fun k : Fin (n + 1) => vsemirnovA p omega k.val)
            (schurResolventVector
              (fun k : Fin (n + 1) => vsemirnovA p omega k.val) w) z) ^ 2 =
        (schurResolventProduct (Finset.univ : Finset (Fin (n + 1)))
            (fun k : Fin (n + 1) => vsemirnovA p omega k.val) z *
          schurResolventProduct (Finset.univ : Finset (Fin (n + 1)))
            (fun k : Fin (n + 1) => vsemirnovA p omega k.val) w *
          schurScalarKernel z w) ^ 2)
    (hbranch :
      ((w - z) / (1 - z * w)) +
          schurResolventScalar (vsemirnovSchurMatrix p n omega)
            (fun k : Fin (n + 1) => vsemirnovA p omega k.val)
            (schurResolventVector
              (fun k : Fin (n + 1) => vsemirnovA p omega k.val) w) z +
        schurResolventProduct (Finset.univ : Finset (Fin (n + 1)))
            (fun k : Fin (n + 1) => vsemirnovA p omega k.val) z *
          schurResolventProduct (Finset.univ : Finset (Fin (n + 1)))
            (fun k : Fin (n + 1) => vsemirnovA p omega k.val) w *
          schurScalarKernel z w ≠ 0) :
    schurProductDetFormula
      (schurAugmentedNodeFin
        (fun k : Fin (n + 1) => vsemirnovA p omega k.val) z w) := by
  apply schurProductDetFormula_augmented_of_base_formula_resolvent_square
    (K := vsemirnovSchurMatrix p n omega)
    (a := fun k : Fin (n + 1) => vsemirnovA p omega k.val)
    (z := z) (w := w)
  · rfl
  · simpa [vsemirnovSchurProductDetFormula, vsemirnovSchurPairProduct] using hbase
  · exact hsquare
  · exact hbranch

lemma vsemirnovBoundaryMinus_resolvent_square_of_product_det_formula
    {p n : Nat} [Fact p.Prime] (omega z : Complex)
    [Invertible (vsemirnovSchurMatrix p n omega)]
    (hp : p = 2 * n + 1) (homega : IsPrimitiveRoot omega p)
    (heven : Even (n + 1))
    (hbase : vsemirnovSchurProductDetFormula p n omega)
    (haug :
      schurProductDetFormula
        (schurAugmentedNodeFin
          (fun k : Fin (n + 1) => vsemirnovA p omega k.val) z (-1)))
    (hKdet : (vsemirnovSchurMatrix p n omega).det ≠ 0)
    (hz : 1 + z ≠ 0) :
    (1 -
        schurResolventScalar (vsemirnovSchurMatrix p n omega)
          (fun k : Fin (n + 1) => vsemirnovA p omega k.val)
          (schurKMinusOne n) z) ^ 2 =
      (schurResolventProduct (univ : Finset (Fin (n + 1)))
        (fun k : Fin (n + 1) => vsemirnovA p omega k.val) z) ^ 2 := by
  apply
    schurBoundaryMinus_resolvent_square_of_product_det_formula
      (K := vsemirnovSchurMatrix p n omega)
      (a := fun k : Fin (n + 1) => vsemirnovA p omega k.val)
      (z := z)
  · rfl
  · simpa [vsemirnovSchurProductDetFormula, vsemirnovSchurPairProduct] using hbase
  · exact haug
  · exact hKdet
  · exact hz
  · intro i
    exact one_add_vsemirnovA_ne_zero_of_mem_range omega hp homega
      (mem_range.mpr i.isLt)
  · exact heven

lemma vsemirnovBoundaryMinus_resolvent_eq_of_product_det_formula
    {p n : Nat} [Fact p.Prime] (omega z : Complex)
    [Invertible (vsemirnovSchurMatrix p n omega)]
    (hp : p = 2 * n + 1) (homega : IsPrimitiveRoot omega p)
    (heven : Even (n + 1))
    (hbase : vsemirnovSchurProductDetFormula p n omega)
    (haug :
      schurProductDetFormula
        (schurAugmentedNodeFin
          (fun k : Fin (n + 1) => vsemirnovA p omega k.val) z (-1)))
    (hKdet : (vsemirnovSchurMatrix p n omega).det ≠ 0)
    (hz : 1 + z ≠ 0)
    (hsign :
      1 -
          schurResolventScalar (vsemirnovSchurMatrix p n omega)
            (fun k : Fin (n + 1) => vsemirnovA p omega k.val)
            (schurKMinusOne n) z +
        schurResolventProduct (univ : Finset (Fin (n + 1)))
          (fun k : Fin (n + 1) => vsemirnovA p omega k.val) z ≠ 0) :
    schurResolventScalar (vsemirnovSchurMatrix p n omega)
        (fun k : Fin (n + 1) => vsemirnovA p omega k.val)
        (schurKMinusOne n) z =
      1 -
        schurResolventProduct (univ : Finset (Fin (n + 1)))
          (fun k : Fin (n + 1) => vsemirnovA p omega k.val) z := by
  apply
    schurBoundaryMinus_resolvent_eq_of_product_det_formula
      (K := vsemirnovSchurMatrix p n omega)
      (a := fun k : Fin (n + 1) => vsemirnovA p omega k.val)
      (z := z)
  · rfl
  · simpa [vsemirnovSchurProductDetFormula, vsemirnovSchurPairProduct] using hbase
  · exact haug
  · exact hKdet
  · exact hz
  · intro i
    exact one_add_vsemirnovA_ne_zero_of_mem_range omega hp homega
      (mem_range.mpr i.isLt)
  · exact heven
  · exact hsign

lemma vsemirnovBoundaryMinus_resolventInfinity_eq_of_inv_nodes_product_det_formula
    {p n : Nat} [Fact p.Prime] (omega : Complex)
    [Invertible (vsemirnovSchurMatrix p n omega)]
    (hp : p = 2 * n + 1) (homega : IsPrimitiveRoot omega p)
    (heven : Even (n + 1))
    (hbaseInv :
      (vsemirnovSchurMatrix p n omega).det =
        schurPairProductFin
          (fun k : Fin (n + 1) => (vsemirnovA p omega k.val)⁻¹) ^ 2)
    (haugInv :
      schurProductDetFormula
        (schurAugmentedNodeFin
          (fun k : Fin (n + 1) => (vsemirnovA p omega k.val)⁻¹) 0 (-1)))
    (hKdet : (vsemirnovSchurMatrix p n omega).det ≠ 0)
    (hsignInv :
      1 -
          schurResolventScalar (vsemirnovSchurMatrix p n omega)
            (fun k : Fin (n + 1) => (vsemirnovA p omega k.val)⁻¹)
            (schurKMinusOne n) 0 +
        schurResolventProduct (univ : Finset (Fin (n + 1)))
          (fun k : Fin (n + 1) => (vsemirnovA p omega k.val)⁻¹) 0 ≠ 0) :
    schurResolventScalarInfinity (vsemirnovSchurMatrix p n omega)
        (fun k : Fin (n + 1) => vsemirnovA p omega k.val)
        (schurKMinusOne n) =
      1 -
        schurResolventProductInfinity (univ : Finset (Fin (n + 1)))
          (fun k : Fin (n + 1) => vsemirnovA p omega k.val) := by
  apply
    schurBoundaryMinus_resolventInfinity_eq_of_inv_nodes_product_det_formula
      (K := vsemirnovSchurMatrix p n omega)
      (a := fun k : Fin (n + 1) => vsemirnovA p omega k.val)
  · exact vsemirnovSchurMatrix_eq_schurKernel_inv_nodes omega hp homega
  · exact hbaseInv
  · exact haugInv
  · exact hKdet
  · intro i
    have hi0 : vsemirnovA p omega i.val ≠ 0 :=
      vsemirnovA_ne_zero_of_mem_range omega hp homega (mem_range.mpr i.isLt)
    have hplus : 1 + vsemirnovA p omega i.val ≠ 0 :=
      one_add_vsemirnovA_ne_zero_of_mem_range omega hp homega
        (mem_range.mpr i.isLt)
    have hmul :
        vsemirnovA p omega i.val *
            (1 + (vsemirnovA p omega i.val)⁻¹) =
          1 + vsemirnovA p omega i.val := by
      field_simp [hi0]
      ring
    intro hinv
    apply hplus
    rw [← hmul, hinv, mul_zero]
  · exact heven
  · exact hsignInv

lemma vsemirnovSchurMatrix_diag
    (p n : Nat) [Fact p.Prime] (omega : Complex) (i : Fin (n + 1)) :
    vsemirnovSchurMatrix p n omega i i = 0 := by
  simp [vsemirnovSchurMatrix, schurKernel_diag]

lemma vsemirnovSchurMatrix_zero_left
    {p n : Nat} [Fact p.Prime] (omega : Complex)
    (hp : p = 2 * n + 1) (homega : IsPrimitiveRoot omega p)
    (j : Fin (n + 1)) (hj0 : j.val ≠ 0) :
    vsemirnovSchurMatrix p n omega ⟨0, by omega⟩ j = -1 := by
  have hden :
      1 - vsemirnovA p omega j.val ≠ 0 :=
    one_sub_vsemirnovA_ne_zero_of_ne_zero omega hp homega
      (mem_range.mpr j.isLt) hj0
  have hden' :
      1 - legendreComplex p j.val * omega ^ j.val ≠ 0 := by
    simpa [vsemirnovA, hj0] using hden
  rw [vsemirnovSchurMatrix_apply]
  simp [vsemirnovA, hj0]
  field_simp [hden']
  ring_nf

lemma vsemirnovSchurMatrix_zero_right
    {p n : Nat} [Fact p.Prime] (omega : Complex)
    (hp : p = 2 * n + 1) (homega : IsPrimitiveRoot omega p)
    (i : Fin (n + 1)) (hi0 : i.val ≠ 0) :
    vsemirnovSchurMatrix p n omega i ⟨0, by omega⟩ = 1 := by
  have hden :
      1 - vsemirnovA p omega i.val ≠ 0 :=
    one_sub_vsemirnovA_ne_zero_of_ne_zero omega hp homega
      (mem_range.mpr i.isLt) hi0
  have hden' :
      1 - legendreComplex p i.val * omega ^ i.val ≠ 0 := by
    simpa [vsemirnovA, hi0] using hden
  rw [vsemirnovSchurMatrix_apply]
  simp only [vsemirnovA, hi0, if_false, if_true, mul_one]
  exact div_self hden'

lemma vsemirnovSchurMatrix_mulVec_single_zero_sub_single
    {p n : Nat} [Fact p.Prime] (omega : Complex)
    (hp : p = 2 * n + 1) (homega : IsPrimitiveRoot omega p) :
    (vsemirnovSchurMatrix p n omega).mulVec
          (Pi.single (⟨0, by omega⟩ : Fin (n + 1)) (1 : Complex)) -
        Pi.single (⟨0, by omega⟩ : Fin (n + 1)) (1 : Complex) =
      schurKOneRegularized n := by
  ext i
  by_cases hi : i = (⟨0, by omega⟩ : Fin (n + 1))
  · subst i
    rw [Pi.sub_apply]
    simp [Matrix.mulVec_single, vsemirnovSchurMatrix_diag, schurKOneRegularized]
  · have hival : i.val ≠ 0 := by
      intro hval
      exact hi (Fin.ext hval)
    rw [Pi.sub_apply]
    rw [schurKOneRegularized_of_ne_zero n i hival]
    rw [Pi.single_eq_of_ne hi]
    simpa [Matrix.mulVec_single, Matrix.col] using
      (vsemirnovSchurMatrix_zero_right omega hp homega i hival)

lemma vsemirnovSchurResolventScalar_regularized_of_ne_one
    {p n : Nat} [Fact p.Prime] (omega z : Complex)
    [Invertible (vsemirnovSchurMatrix p n omega)]
    (hp : p = 2 * n + 1) (homega : IsPrimitiveRoot omega p)
    (hz : 1 - z ≠ 0) :
    schurResolventScalar (vsemirnovSchurMatrix p n omega)
        (fun k : Fin (n + 1) => vsemirnovA p omega k.val)
        (schurKOneRegularized n) z =
      -1 -
        schurResolventScalar (vsemirnovSchurMatrix p n omega)
          (fun k : Fin (n + 1) => vsemirnovA p omega k.val)
          (Pi.single (⟨0, by omega⟩ : Fin (n + 1)) (1 : Complex)) z := by
  let e0 : Fin (n + 1) := ⟨0, by omega⟩
  let e : Fin (n + 1) → Complex := Pi.single e0 (1 : Complex)
  let K : Matrix (Fin (n + 1)) (Fin (n + 1)) Complex :=
    vsemirnovSchurMatrix p n omega
  let a : Fin (n + 1) → Complex := fun k => vsemirnovA p omega k.val
  have hreg : K.mulVec e - e = schurKOneRegularized n := by
    simpa [K, e, e0] using
      vsemirnovSchurMatrix_mulVec_single_zero_sub_single omega hp homega
  have hdot : dotProduct (schurResolventVector a z) e = -1 := by
    rw [show e = Pi.single e0 (1 : Complex) by rfl]
    rw [dotProduct_single_one]
    simp only [schurResolventVector, a, e0, vsemirnovA, ↓reduceIte]
    field_simp [hz]
    ring
  rw [← hreg]
  simp only [schurResolventScalar]
  rw [matrix_inv_mulVec_mulVec_sub_self]
  rw [dotProduct_sub, hdot]

lemma vsemirnovSchurResolventScalar_regularized_zero
    {p n : Nat} [Fact p.Prime] (omega : Complex)
    [Invertible (vsemirnovSchurMatrix p n omega)]
    (hp : p = 2 * n + 1) (homega : IsPrimitiveRoot omega p) :
    schurResolventScalar (vsemirnovSchurMatrix p n omega)
        (fun k : Fin (n + 1) => vsemirnovA p omega k.val)
        (schurKOneRegularized n) 0 =
      -1 -
        schurResolventScalar (vsemirnovSchurMatrix p n omega)
          (fun k : Fin (n + 1) => vsemirnovA p omega k.val)
          (Pi.single (⟨0, by omega⟩ : Fin (n + 1)) (1 : Complex)) 0 := by
  let e0 : Fin (n + 1) := ⟨0, by omega⟩
  let e : Fin (n + 1) → Complex := Pi.single e0 (1 : Complex)
  let K : Matrix (Fin (n + 1)) (Fin (n + 1)) Complex :=
    vsemirnovSchurMatrix p n omega
  let a : Fin (n + 1) → Complex := fun k => vsemirnovA p omega k.val
  have hreg : K.mulVec e - e = schurKOneRegularized n := by
    simpa [K, e, e0] using
      vsemirnovSchurMatrix_mulVec_single_zero_sub_single omega hp homega
  have hdot : dotProduct (schurResolventVector a 0) e = -1 := by
    rw [show e = Pi.single e0 (1 : Complex) by rfl]
    rw [dotProduct_single_one]
    simp [schurResolventVector, a, e0, vsemirnovA]
  rw [← hreg]
  simp only [schurResolventScalar]
  rw [matrix_inv_mulVec_mulVec_sub_self]
  rw [dotProduct_sub, hdot]

lemma vsemirnovSchurResolventScalarInfinity_regularized
    {p n : Nat} [Fact p.Prime] (omega : Complex)
    [Invertible (vsemirnovSchurMatrix p n omega)]
    (hp : p = 2 * n + 1) (homega : IsPrimitiveRoot omega p) :
    schurResolventScalarInfinity (vsemirnovSchurMatrix p n omega)
        (fun k : Fin (n + 1) => vsemirnovA p omega k.val)
        (schurKOneRegularized n) =
      -1 -
        schurResolventScalarInfinity (vsemirnovSchurMatrix p n omega)
          (fun k : Fin (n + 1) => vsemirnovA p omega k.val)
          (Pi.single (⟨0, by omega⟩ : Fin (n + 1)) (1 : Complex)) := by
  let e0 : Fin (n + 1) := ⟨0, by omega⟩
  let e : Fin (n + 1) → Complex := Pi.single e0 (1 : Complex)
  let K : Matrix (Fin (n + 1)) (Fin (n + 1)) Complex :=
    vsemirnovSchurMatrix p n omega
  let a : Fin (n + 1) → Complex := fun k => vsemirnovA p omega k.val
  have hreg : K.mulVec e - e = schurKOneRegularized n := by
    simpa [K, e, e0] using
      vsemirnovSchurMatrix_mulVec_single_zero_sub_single omega hp homega
  have hdot : dotProduct (schurResolventVectorInfinity a) e = -1 := by
    rw [show e = Pi.single e0 (1 : Complex) by rfl]
    rw [dotProduct_single_one]
    simp [schurResolventVectorInfinity, a, e0, vsemirnovA]
  rw [← hreg]
  simp only [schurResolventScalarInfinity]
  rw [matrix_inv_mulVec_mulVec_sub_self]
  rw [dotProduct_sub, hdot]

lemma vsemirnovSchurResolventScalar_single_zero_eq_of_boundaryMinus
    {p n : Nat} [Fact p.Prime] (omega : Complex)
    [Invertible (vsemirnovSchurMatrix p n omega)]
    (hp : p = 2 * n + 1) (homega : IsPrimitiveRoot omega p)
    (hminus :
      schurResolventScalar (vsemirnovSchurMatrix p n omega)
          (fun k : Fin (n + 1) => vsemirnovA p omega k.val)
          (schurKMinusOne n) 0 =
        1 -
          schurResolventProduct (univ : Finset (Fin (n + 1)))
            (fun k : Fin (n + 1) => vsemirnovA p omega k.val) 0) :
    schurResolventScalar (vsemirnovSchurMatrix p n omega)
        (fun k : Fin (n + 1) => vsemirnovA p omega k.val)
        (Pi.single (⟨0, by omega⟩ : Fin (n + 1)) (1 : Complex)) 0 =
      schurResolventProduct (univ : Finset (Fin (n + 1)))
        (fun k : Fin (n + 1) => vsemirnovA p omega k.val) 0 := by
  let K : Matrix (Fin (n + 1)) (Fin (n + 1)) Complex :=
    vsemirnovSchurMatrix p n omega
  let a : Fin (n + 1) → Complex := fun k => vsemirnovA p omega k.val
  let e : Fin (n + 1) → Complex :=
    Pi.single (⟨0, by omega⟩ : Fin (n + 1)) (1 : Complex)
  let E : Complex := schurResolventScalar K a e 0
  let P : Complex := schurResolventProduct (univ : Finset (Fin (n + 1))) a 0
  let Rminus : Complex := schurResolventScalar K a (schurKMinusOne n) 0
  let Rplus : Complex := schurResolventScalar K a (schurKOneRegularized n) 0
  have hdecomp : E = (-1 / 2 : Complex) * (Rminus + Rplus) := by
    have hsingle :
        e = (-1 / 2 : Complex) • (schurKMinusOne n + schurKOneRegularized n) := by
      simpa [e] using schurSingle_zero_eq_neg_half_smul_boundary_sum n
    calc
      E = schurResolventScalar K a e 0 := rfl
      _ = schurResolventScalar K a
          ((-1 / 2 : Complex) • (schurKMinusOne n + schurKOneRegularized n)) 0 := by
        rw [hsingle]
      _ = (-1 / 2 : Complex) * (Rminus + Rplus) := by
        rw [schurResolventScalar_smul, schurResolventScalar_add]
  have hplus : Rplus = -1 - E := by
    simpa [Rplus, E, K, a, e] using
      vsemirnovSchurResolventScalar_regularized_zero omega hp homega
  have hminus' : Rminus = 1 - P := by
    simpa [Rminus, P, K, a] using hminus
  have hE : E = P := by
    have hlin : E = P * (1 / 2) + E * (1 / 2) := by
      have htmp := hdecomp
      rw [hminus', hplus] at htmp
      ring_nf at htmp
      exact htmp
    have hmul := congrArg (fun x : Complex => 2 * x) hlin
    have hmul' : 2 * E = 2 * (P * (1 / 2) + E * (1 / 2)) := by
      simpa using hmul
    calc
      E = 2 * E - E := by ring
      _ = 2 * (P * (1 / 2) + E * (1 / 2)) - E := by rw [hmul']
      _ = P := by ring
  simpa [E, P, K, a, e] using hE

lemma vsemirnovSchurResolventScalar_single_eq_of_boundaryMinus
    {p n : Nat} [Fact p.Prime] (omega z : Complex)
    [Invertible (vsemirnovSchurMatrix p n omega)]
    (hp : p = 2 * n + 1) (homega : IsPrimitiveRoot omega p)
    (hz : 1 - z ≠ 0)
    (hminus :
      schurResolventScalar (vsemirnovSchurMatrix p n omega)
          (fun k : Fin (n + 1) => vsemirnovA p omega k.val)
          (schurKMinusOne n) z =
        1 -
          schurResolventProduct (univ : Finset (Fin (n + 1)))
            (fun k : Fin (n + 1) => vsemirnovA p omega k.val) z) :
    schurResolventScalar (vsemirnovSchurMatrix p n omega)
        (fun k : Fin (n + 1) => vsemirnovA p omega k.val)
        (Pi.single (⟨0, by omega⟩ : Fin (n + 1)) (1 : Complex)) z =
      schurResolventProduct (univ : Finset (Fin (n + 1)))
        (fun k : Fin (n + 1) => vsemirnovA p omega k.val) z := by
  let K : Matrix (Fin (n + 1)) (Fin (n + 1)) Complex :=
    vsemirnovSchurMatrix p n omega
  let a : Fin (n + 1) → Complex := fun k => vsemirnovA p omega k.val
  let e : Fin (n + 1) → Complex :=
    Pi.single (⟨0, by omega⟩ : Fin (n + 1)) (1 : Complex)
  let E : Complex := schurResolventScalar K a e z
  let P : Complex := schurResolventProduct (univ : Finset (Fin (n + 1))) a z
  let Rminus : Complex := schurResolventScalar K a (schurKMinusOne n) z
  let Rplus : Complex := schurResolventScalar K a (schurKOneRegularized n) z
  have hdecomp : E = (-1 / 2 : Complex) * (Rminus + Rplus) := by
    have hsingle :
        e = (-1 / 2 : Complex) • (schurKMinusOne n + schurKOneRegularized n) := by
      simpa [e] using schurSingle_zero_eq_neg_half_smul_boundary_sum n
    calc
      E = schurResolventScalar K a e z := rfl
      _ = schurResolventScalar K a
          ((-1 / 2 : Complex) • (schurKMinusOne n + schurKOneRegularized n)) z := by
        rw [hsingle]
      _ = (-1 / 2 : Complex) * (Rminus + Rplus) := by
        rw [schurResolventScalar_smul, schurResolventScalar_add]
  have hplus : Rplus = -1 - E := by
    simpa [Rplus, E, K, a, e] using
      vsemirnovSchurResolventScalar_regularized_of_ne_one omega z hp homega hz
  have hminus' : Rminus = 1 - P := by
    simpa [Rminus, P, K, a] using hminus
  have hE : E = P := by
    have hlin : E = P * (1 / 2) + E * (1 / 2) := by
      have htmp := hdecomp
      rw [hminus', hplus] at htmp
      ring_nf at htmp
      exact htmp
    have hmul := congrArg (fun x : Complex => 2 * x) hlin
    have hmul' : 2 * E = 2 * (P * (1 / 2) + E * (1 / 2)) := by
      simpa using hmul
    calc
      E = 2 * E - E := by ring
      _ = 2 * (P * (1 / 2) + E * (1 / 2)) - E := by rw [hmul']
      _ = P := by ring
  simpa [E, P, K, a, e] using hE

lemma vsemirnovSchurResolventScalarInfinity_single_eq_of_boundaryMinus
    {p n : Nat} [Fact p.Prime] (omega : Complex)
    [Invertible (vsemirnovSchurMatrix p n omega)]
    (hp : p = 2 * n + 1) (homega : IsPrimitiveRoot omega p)
    (hminus :
      schurResolventScalarInfinity (vsemirnovSchurMatrix p n omega)
          (fun k : Fin (n + 1) => vsemirnovA p omega k.val)
          (schurKMinusOne n) =
        1 -
          schurResolventProductInfinity (univ : Finset (Fin (n + 1)))
            (fun k : Fin (n + 1) => vsemirnovA p omega k.val)) :
    schurResolventScalarInfinity (vsemirnovSchurMatrix p n omega)
        (fun k : Fin (n + 1) => vsemirnovA p omega k.val)
        (Pi.single (⟨0, by omega⟩ : Fin (n + 1)) (1 : Complex)) =
      schurResolventProductInfinity (univ : Finset (Fin (n + 1)))
        (fun k : Fin (n + 1) => vsemirnovA p omega k.val) := by
  let K : Matrix (Fin (n + 1)) (Fin (n + 1)) Complex :=
    vsemirnovSchurMatrix p n omega
  let a : Fin (n + 1) → Complex := fun k => vsemirnovA p omega k.val
  let e : Fin (n + 1) → Complex :=
    Pi.single (⟨0, by omega⟩ : Fin (n + 1)) (1 : Complex)
  let E : Complex := schurResolventScalarInfinity K a e
  let P : Complex := schurResolventProductInfinity (univ : Finset (Fin (n + 1))) a
  let Rminus : Complex := schurResolventScalarInfinity K a (schurKMinusOne n)
  let Rplus : Complex := schurResolventScalarInfinity K a (schurKOneRegularized n)
  have hdecomp : E = (-1 / 2 : Complex) * (Rminus + Rplus) := by
    have hsingle :
        e = (-1 / 2 : Complex) • (schurKMinusOne n + schurKOneRegularized n) := by
      simpa [e] using schurSingle_zero_eq_neg_half_smul_boundary_sum n
    calc
      E = schurResolventScalarInfinity K a e := rfl
      _ = schurResolventScalarInfinity K a
          ((-1 / 2 : Complex) • (schurKMinusOne n + schurKOneRegularized n)) := by
        rw [hsingle]
      _ = (-1 / 2 : Complex) * (Rminus + Rplus) := by
        rw [schurResolventScalarInfinity_smul, schurResolventScalarInfinity_add]
  have hplus : Rplus = -1 - E := by
    simpa [Rplus, E, K, a, e] using
      vsemirnovSchurResolventScalarInfinity_regularized omega hp homega
  have hminus' : Rminus = 1 - P := by
    simpa [Rminus, P, K, a] using hminus
  have hE : E = P := by
    have hlin : E = P * (1 / 2) + E * (1 / 2) := by
      have htmp := hdecomp
      rw [hminus', hplus] at htmp
      ring_nf at htmp
      exact htmp
    have hmul := congrArg (fun x : Complex => 2 * x) hlin
    have hmul' : 2 * E = 2 * (P * (1 / 2) + E * (1 / 2)) := by
      simpa using hmul
    calc
      E = 2 * E - E := by ring
      _ = 2 * (P * (1 / 2) + E * (1 / 2)) - E := by rw [hmul']
      _ = P := by ring
  simpa [E, P, K, a, e] using hE

lemma vsemirnovSchurResolventScalarInfinity_single_eq_of_inv_nodes_product_det_formula
    {p n : Nat} [Fact p.Prime] (omega : Complex)
    [Invertible (vsemirnovSchurMatrix p n omega)]
    (hp : p = 2 * n + 1) (homega : IsPrimitiveRoot omega p)
    (heven : Even (n + 1))
    (hbaseInv :
      (vsemirnovSchurMatrix p n omega).det =
        schurPairProductFin
          (fun k : Fin (n + 1) => (vsemirnovA p omega k.val)⁻¹) ^ 2)
    (haugInv :
      schurProductDetFormula
        (schurAugmentedNodeFin
          (fun k : Fin (n + 1) => (vsemirnovA p omega k.val)⁻¹) 0 (-1)))
    (hKdet : (vsemirnovSchurMatrix p n omega).det ≠ 0)
    (hsignInv :
      1 -
          schurResolventScalar (vsemirnovSchurMatrix p n omega)
            (fun k : Fin (n + 1) => (vsemirnovA p omega k.val)⁻¹)
            (schurKMinusOne n) 0 +
        schurResolventProduct (univ : Finset (Fin (n + 1)))
          (fun k : Fin (n + 1) => (vsemirnovA p omega k.val)⁻¹) 0 ≠ 0) :
    schurResolventScalarInfinity (vsemirnovSchurMatrix p n omega)
        (fun k : Fin (n + 1) => vsemirnovA p omega k.val)
        (Pi.single (⟨0, by omega⟩ : Fin (n + 1)) (1 : Complex)) =
      schurResolventProductInfinity (univ : Finset (Fin (n + 1)))
        (fun k : Fin (n + 1) => vsemirnovA p omega k.val) := by
  apply vsemirnovSchurResolventScalarInfinity_single_eq_of_boundaryMinus
    (p := p) (n := n) omega hp homega
  exact vsemirnovBoundaryMinus_resolventInfinity_eq_of_inv_nodes_product_det_formula
    (p := p) (n := n) omega hp homega heven
    hbaseInv haugInv hKdet hsignInv

lemma vsemirnovSchurResolventScalarInfinity_single_half_eq_of_inv_nodes_product_det_formula
    {p : Nat} [Fact p.Prime] (omega : Complex)
    [Invertible (vsemirnovSchurMatrix p (p / 2) omega)]
    (hp4 : p % 4 = 3) (homega : IsPrimitiveRoot omega p)
    (hbaseInv :
      (vsemirnovSchurMatrix p (p / 2) omega).det =
        schurPairProductFin
          (fun k : Fin (p / 2 + 1) => (vsemirnovA p omega k.val)⁻¹) ^ 2)
    (haugInv :
      schurProductDetFormula
        (schurAugmentedNodeFin
          (fun k : Fin (p / 2 + 1) => (vsemirnovA p omega k.val)⁻¹) 0 (-1)))
    (hKdet : (vsemirnovSchurMatrix p (p / 2) omega).det ≠ 0)
    (hsignInv :
      1 -
          schurResolventScalar (vsemirnovSchurMatrix p (p / 2) omega)
            (fun k : Fin (p / 2 + 1) => (vsemirnovA p omega k.val)⁻¹)
            (schurKMinusOne (p / 2)) 0 +
        schurResolventProduct (univ : Finset (Fin (p / 2 + 1)))
          (fun k : Fin (p / 2 + 1) => (vsemirnovA p omega k.val)⁻¹) 0 ≠ 0) :
    schurResolventScalarInfinity (vsemirnovSchurMatrix p (p / 2) omega)
        (fun k : Fin (p / 2 + 1) => vsemirnovA p omega k.val)
        (Pi.single (⟨0, by omega⟩ : Fin (p / 2 + 1)) (1 : Complex)) =
      schurResolventProductInfinity (univ : Finset (Fin (p / 2 + 1)))
        (fun k : Fin (p / 2 + 1) => vsemirnovA p omega k.val) := by
  exact vsemirnovSchurResolventScalarInfinity_single_eq_of_inv_nodes_product_det_formula
    (p := p) (n := p / 2) omega
    (eq_two_mul_half_add_one_of_mod_four_eq_three hp4)
    homega (even_half_add_one_of_mod_four_eq_three hp4)
    hbaseInv haugInv hKdet hsignInv

lemma vsemirnovSchurResolventScalarInfinity_single_eq_of_product_det_formula
    {p n : Nat} [Fact p.Prime] (omega : Complex)
    [Invertible (vsemirnovSchurMatrix p n omega)]
    (hp : p = 2 * n + 1) (homega : IsPrimitiveRoot omega p)
    (heven : Even (n + 1))
    (hbase : vsemirnovSchurProductDetFormula p n omega)
    (haugInv :
      schurProductDetFormula
        (schurAugmentedNodeFin
          (fun k : Fin (n + 1) => (vsemirnovA p omega k.val)⁻¹) 0 (-1)))
    (hKdet : (vsemirnovSchurMatrix p n omega).det ≠ 0)
    (hsignInv :
      1 -
          schurResolventScalar (vsemirnovSchurMatrix p n omega)
            (fun k : Fin (n + 1) => (vsemirnovA p omega k.val)⁻¹)
            (schurKMinusOne n) 0 +
        schurResolventProduct (univ : Finset (Fin (n + 1)))
          (fun k : Fin (n + 1) => (vsemirnovA p omega k.val)⁻¹) 0 ≠ 0) :
    schurResolventScalarInfinity (vsemirnovSchurMatrix p n omega)
        (fun k : Fin (n + 1) => vsemirnovA p omega k.val)
        (Pi.single (⟨0, by omega⟩ : Fin (n + 1)) (1 : Complex)) =
      schurResolventProductInfinity (univ : Finset (Fin (n + 1)))
        (fun k : Fin (n + 1) => vsemirnovA p omega k.val) := by
  apply vsemirnovSchurResolventScalarInfinity_single_eq_of_inv_nodes_product_det_formula
    (p := p) (n := n) omega hp homega heven
  · exact vsemirnovSchurProductDetFormula_inv_nodes_of_product_det_formula
      omega hp homega hbase
  · exact haugInv
  · exact hKdet
  · exact hsignInv

lemma vsemirnovSchurResolventScalarInfinity_single_half_eq_of_product_det_formula
    {p : Nat} [Fact p.Prime] (omega : Complex)
    [Invertible (vsemirnovSchurMatrix p (p / 2) omega)]
    (hp4 : p % 4 = 3) (homega : IsPrimitiveRoot omega p)
    (hbase : vsemirnovSchurProductDetFormula p (p / 2) omega)
    (haugInv :
      schurProductDetFormula
        (schurAugmentedNodeFin
          (fun k : Fin (p / 2 + 1) => (vsemirnovA p omega k.val)⁻¹) 0 (-1)))
    (hKdet : (vsemirnovSchurMatrix p (p / 2) omega).det ≠ 0)
    (hsignInv :
      1 -
          schurResolventScalar (vsemirnovSchurMatrix p (p / 2) omega)
            (fun k : Fin (p / 2 + 1) => (vsemirnovA p omega k.val)⁻¹)
            (schurKMinusOne (p / 2)) 0 +
        schurResolventProduct (univ : Finset (Fin (p / 2 + 1)))
          (fun k : Fin (p / 2 + 1) => (vsemirnovA p omega k.val)⁻¹) 0 ≠ 0) :
    schurResolventScalarInfinity (vsemirnovSchurMatrix p (p / 2) omega)
        (fun k : Fin (p / 2 + 1) => vsemirnovA p omega k.val)
        (Pi.single (⟨0, by omega⟩ : Fin (p / 2 + 1)) (1 : Complex)) =
      schurResolventProductInfinity (univ : Finset (Fin (p / 2 + 1)))
        (fun k : Fin (p / 2 + 1) => vsemirnovA p omega k.val) := by
  exact vsemirnovSchurResolventScalarInfinity_single_eq_of_product_det_formula
    (p := p) (n := p / 2) omega
    (eq_two_mul_half_add_one_of_mod_four_eq_three hp4)
    homega (even_half_add_one_of_mod_four_eq_three hp4)
    hbase haugInv hKdet hsignInv

lemma vsemirnovSchurResolventScalarInfinity_single_half_eq_of_product_det_formula_auto_det
    {p : Nat} [Fact p.Prime] (omega : Complex)
    [Invertible (vsemirnovSchurMatrix p (p / 2) omega)]
    (hp4 : p % 4 = 3) (homega : IsPrimitiveRoot omega p)
    (hbase : vsemirnovSchurProductDetFormula p (p / 2) omega)
    (haugInv :
      schurProductDetFormula
        (schurAugmentedNodeFin
          (fun k : Fin (p / 2 + 1) => (vsemirnovA p omega k.val)⁻¹) 0 (-1)))
    (hsignInv :
      1 -
          schurResolventScalar (vsemirnovSchurMatrix p (p / 2) omega)
            (fun k : Fin (p / 2 + 1) => (vsemirnovA p omega k.val)⁻¹)
            (schurKMinusOne (p / 2)) 0 +
        schurResolventProduct (univ : Finset (Fin (p / 2 + 1)))
          (fun k : Fin (p / 2 + 1) => (vsemirnovA p omega k.val)⁻¹) 0 ≠ 0) :
    schurResolventScalarInfinity (vsemirnovSchurMatrix p (p / 2) omega)
        (fun k : Fin (p / 2 + 1) => vsemirnovA p omega k.val)
        (Pi.single (⟨0, by omega⟩ : Fin (p / 2 + 1)) (1 : Complex)) =
      schurResolventProductInfinity (univ : Finset (Fin (p / 2 + 1)))
        (fun k : Fin (p / 2 + 1) => vsemirnovA p omega k.val) := by
  exact vsemirnovSchurResolventScalarInfinity_single_half_eq_of_product_det_formula
    (omega := omega) hp4 homega hbase haugInv
    (vsemirnovSchurMatrix_det_ne_zero_of_product_formula omega
      (eq_two_mul_half_add_one_of_mod_four_eq_three hp4) homega hbase)
    hsignInv

lemma vsemirnovSchurResolventScalarInfinity_single_half_eq_of_pfaffianSquare
    {p : Nat} [Fact p.Prime] (omega : Complex)
    [Invertible (vsemirnovSchurMatrix p (p / 2) omega)]
    (hp4 : p % 4 = 3) (homega : IsPrimitiveRoot omega p)
    (hbaseDet :
      schurPfaffianSquareDetFormula
        (fun k : Fin (p / 2 + 1) => vsemirnovA p omega k.val))
    (hbasePf :
      schurPfaffianProductFormula
        (List.ofFn (fun k : Fin (p / 2 + 1) => vsemirnovA p omega k.val)))
    (haugInvDet :
      schurPfaffianSquareDetFormula
        (schurAugmentedNodeFin
          (fun k : Fin (p / 2 + 1) => (vsemirnovA p omega k.val)⁻¹) 0 (-1)))
    (haugInvPf :
      schurPfaffianProductFormula
        (List.ofFn
          (schurAugmentedNodeFin
            (fun k : Fin (p / 2 + 1) => (vsemirnovA p omega k.val)⁻¹) 0 (-1))))
    (hKdet : (vsemirnovSchurMatrix p (p / 2) omega).det ≠ 0)
    (hsignInv :
      1 -
          schurResolventScalar (vsemirnovSchurMatrix p (p / 2) omega)
            (fun k : Fin (p / 2 + 1) => (vsemirnovA p omega k.val)⁻¹)
            (schurKMinusOne (p / 2)) 0 +
        schurResolventProduct (univ : Finset (Fin (p / 2 + 1)))
          (fun k : Fin (p / 2 + 1) => (vsemirnovA p omega k.val)⁻¹) 0 ≠ 0) :
    schurResolventScalarInfinity (vsemirnovSchurMatrix p (p / 2) omega)
        (fun k : Fin (p / 2 + 1) => vsemirnovA p omega k.val)
        (Pi.single (⟨0, by omega⟩ : Fin (p / 2 + 1)) (1 : Complex)) =
      schurResolventProductInfinity (univ : Finset (Fin (p / 2 + 1)))
        (fun k : Fin (p / 2 + 1) => vsemirnovA p omega k.val) := by
  have hbase : vsemirnovSchurProductDetFormula p (p / 2) omega :=
    vsemirnovSchurProductDetFormula_initial_of_pfaffianSquare
      (omega := omega) hbaseDet hbasePf
  have haugInv :
      schurProductDetFormula
        (schurAugmentedNodeFin
          (fun k : Fin (p / 2 + 1) => (vsemirnovA p omega k.val)⁻¹) 0 (-1)) := by
    exact schurProductDetFormula_of_pfaffianSquare
      (schurAugmentedNodeFin
        (fun k : Fin (p / 2 + 1) => (vsemirnovA p omega k.val)⁻¹) 0 (-1))
      haugInvDet haugInvPf
  exact vsemirnovSchurResolventScalarInfinity_single_half_eq_of_product_det_formula
    (omega := omega) hp4 homega hbase haugInv hKdet hsignInv

lemma vsemirnovSchurResolventScalarInfinity_single_half_eq_of_pfaffianSquare_auto_base
    {p : Nat} [Fact p.Prime] (omega : Complex)
    [Invertible (vsemirnovSchurMatrix p (p / 2) omega)]
    (hp4 : p % 4 = 3) (homega : IsPrimitiveRoot omega p)
    (hbaseDet :
      schurPfaffianSquareDetFormula
        (fun k : Fin (p / 2 + 1) => vsemirnovA p omega k.val))
    (haugInvDet :
      schurPfaffianSquareDetFormula
        (schurAugmentedNodeFin
          (fun k : Fin (p / 2 + 1) => (vsemirnovA p omega k.val)⁻¹) 0 (-1)))
    (haugInvPf :
      schurPfaffianProductFormula
        (List.ofFn
          (schurAugmentedNodeFin
            (fun k : Fin (p / 2 + 1) => (vsemirnovA p omega k.val)⁻¹) 0 (-1))))
    (hKdet : (vsemirnovSchurMatrix p (p / 2) omega).det ≠ 0)
    (hsignInv :
      1 -
          schurResolventScalar (vsemirnovSchurMatrix p (p / 2) omega)
            (fun k : Fin (p / 2 + 1) => (vsemirnovA p omega k.val)⁻¹)
            (schurKMinusOne (p / 2)) 0 +
        schurResolventProduct (univ : Finset (Fin (p / 2 + 1)))
          (fun k : Fin (p / 2 + 1) => (vsemirnovA p omega k.val)⁻¹) 0 ≠ 0) :
    schurResolventScalarInfinity (vsemirnovSchurMatrix p (p / 2) omega)
        (fun k : Fin (p / 2 + 1) => vsemirnovA p omega k.val)
        (Pi.single (⟨0, by omega⟩ : Fin (p / 2 + 1)) (1 : Complex)) =
      schurResolventProductInfinity (univ : Finset (Fin (p / 2 + 1)))
        (fun k : Fin (p / 2 + 1) => vsemirnovA p omega k.val) := by
  exact vsemirnovSchurResolventScalarInfinity_single_half_eq_of_pfaffianSquare
    (omega := omega) hp4 homega hbaseDet
    (vsemirnovSchurPfaffianProductFormula_initial omega
      (eq_two_mul_half_add_one_of_mod_four_eq_three hp4) homega
      (even_half_add_one_of_mod_four_eq_three hp4))
    haugInvDet haugInvPf hKdet hsignInv

lemma vsemirnovSchurResolventScalarInfinity_single_half_eq_of_pfaffianSquare_auto_base_det
    {p : Nat} [Fact p.Prime] (omega : Complex)
    [Invertible (vsemirnovSchurMatrix p (p / 2) omega)]
    (hp4 : p % 4 = 3) (homega : IsPrimitiveRoot omega p)
    (hbaseDet :
      schurPfaffianSquareDetFormula
        (fun k : Fin (p / 2 + 1) => vsemirnovA p omega k.val))
    (haugInvDet :
      schurPfaffianSquareDetFormula
        (schurAugmentedNodeFin
          (fun k : Fin (p / 2 + 1) => (vsemirnovA p omega k.val)⁻¹) 0 (-1)))
    (haugInvPf :
      schurPfaffianProductFormula
        (List.ofFn
          (schurAugmentedNodeFin
            (fun k : Fin (p / 2 + 1) => (vsemirnovA p omega k.val)⁻¹) 0 (-1))))
    (hsignInv :
      1 -
          schurResolventScalar (vsemirnovSchurMatrix p (p / 2) omega)
            (fun k : Fin (p / 2 + 1) => (vsemirnovA p omega k.val)⁻¹)
            (schurKMinusOne (p / 2)) 0 +
        schurResolventProduct (univ : Finset (Fin (p / 2 + 1)))
          (fun k : Fin (p / 2 + 1) => (vsemirnovA p omega k.val)⁻¹) 0 ≠ 0) :
    schurResolventScalarInfinity (vsemirnovSchurMatrix p (p / 2) omega)
        (fun k : Fin (p / 2 + 1) => vsemirnovA p omega k.val)
        (Pi.single (⟨0, by omega⟩ : Fin (p / 2 + 1)) (1 : Complex)) =
      schurResolventProductInfinity (univ : Finset (Fin (p / 2 + 1)))
        (fun k : Fin (p / 2 + 1) => vsemirnovA p omega k.val) := by
  exact vsemirnovSchurResolventScalarInfinity_single_half_eq_of_pfaffianSquare_auto_base
    (omega := omega) hp4 homega hbaseDet haugInvDet haugInvPf
    (vsemirnovSchurMatrix_det_ne_zero_of_pfaffianSquare_auto omega
      (eq_two_mul_half_add_one_of_mod_four_eq_three hp4) homega
      (even_half_add_one_of_mod_four_eq_three hp4) hbaseDet)
    hsignInv

lemma vsemirnovSchurResolventScalarInfinity_single_half_eq_of_pfaffianSquare_auto_base_det_aug_pf
    {p : Nat} [Fact p.Prime] (omega : Complex)
    [Invertible (vsemirnovSchurMatrix p (p / 2) omega)]
    (hp4 : p % 4 = 3) (homega : IsPrimitiveRoot omega p)
    (hbaseDet :
      schurPfaffianSquareDetFormula
        (fun k : Fin (p / 2 + 1) => vsemirnovA p omega k.val))
    (haugInvDet :
      schurPfaffianSquareDetFormula
        (schurAugmentedNodeFin
          (fun k : Fin (p / 2 + 1) => (vsemirnovA p omega k.val)⁻¹) 0 (-1)))
    (hsignInv :
      1 -
          schurResolventScalar (vsemirnovSchurMatrix p (p / 2) omega)
            (fun k : Fin (p / 2 + 1) => (vsemirnovA p omega k.val)⁻¹)
            (schurKMinusOne (p / 2)) 0 +
        schurResolventProduct (univ : Finset (Fin (p / 2 + 1)))
          (fun k : Fin (p / 2 + 1) => (vsemirnovA p omega k.val)⁻¹) 0 ≠ 0) :
    schurResolventScalarInfinity (vsemirnovSchurMatrix p (p / 2) omega)
        (fun k : Fin (p / 2 + 1) => vsemirnovA p omega k.val)
        (Pi.single (⟨0, by omega⟩ : Fin (p / 2 + 1)) (1 : Complex)) =
      schurResolventProductInfinity (univ : Finset (Fin (p / 2 + 1)))
        (fun k : Fin (p / 2 + 1) => vsemirnovA p omega k.val) := by
  exact vsemirnovSchurResolventScalarInfinity_single_half_eq_of_pfaffianSquare_auto_base_det
    (omega := omega) hp4 homega hbaseDet haugInvDet
    (vsemirnovSchurPfaffianProductFormula_inv_augmented_zero_neg_one_half
      omega hp4 homega)
    hsignInv

lemma vsemirnovSchurResolventScalar_single_eq_of_product_det_formula
    {p n : Nat} [Fact p.Prime] (omega z : Complex)
    [Invertible (vsemirnovSchurMatrix p n omega)]
    (hp : p = 2 * n + 1) (homega : IsPrimitiveRoot omega p)
    (heven : Even (n + 1))
    (hbase : vsemirnovSchurProductDetFormula p n omega)
    (haug :
      schurProductDetFormula
        (schurAugmentedNodeFin
          (fun k : Fin (n + 1) => vsemirnovA p omega k.val) z (-1)))
    (hKdet : (vsemirnovSchurMatrix p n omega).det ≠ 0)
    (hzneg : 1 + z ≠ 0)
    (hzone : 1 - z ≠ 0)
    (hsign :
      1 -
          schurResolventScalar (vsemirnovSchurMatrix p n omega)
            (fun k : Fin (n + 1) => vsemirnovA p omega k.val)
            (schurKMinusOne n) z +
        schurResolventProduct (univ : Finset (Fin (n + 1)))
          (fun k : Fin (n + 1) => vsemirnovA p omega k.val) z ≠ 0) :
    schurResolventScalar (vsemirnovSchurMatrix p n omega)
        (fun k : Fin (n + 1) => vsemirnovA p omega k.val)
        (Pi.single (⟨0, by omega⟩ : Fin (n + 1)) (1 : Complex)) z =
      schurResolventProduct (univ : Finset (Fin (n + 1)))
        (fun k : Fin (n + 1) => vsemirnovA p omega k.val) z := by
  apply vsemirnovSchurResolventScalar_single_eq_of_boundaryMinus
    (p := p) (n := n) omega z hp homega hzone
  exact vsemirnovBoundaryMinus_resolvent_eq_of_product_det_formula
    (p := p) (n := n) omega z hp homega heven hbase haug hKdet hzneg hsign

lemma vsemirnovSchurResolventScalar_single_half_eq_of_product_det_formula
    {p : Nat} [Fact p.Prime] (omega z : Complex)
    [Invertible (vsemirnovSchurMatrix p (p / 2) omega)]
    (hp4 : p % 4 = 3) (homega : IsPrimitiveRoot omega p)
    (hbase : vsemirnovSchurProductDetFormula p (p / 2) omega)
    (haug :
      schurProductDetFormula
        (schurAugmentedNodeFin
          (fun k : Fin (p / 2 + 1) => vsemirnovA p omega k.val) z (-1)))
    (hKdet : (vsemirnovSchurMatrix p (p / 2) omega).det ≠ 0)
    (hzneg : 1 + z ≠ 0)
    (hzone : 1 - z ≠ 0)
    (hsign :
      1 -
          schurResolventScalar (vsemirnovSchurMatrix p (p / 2) omega)
            (fun k : Fin (p / 2 + 1) => vsemirnovA p omega k.val)
            (schurKMinusOne (p / 2)) z +
        schurResolventProduct (univ : Finset (Fin (p / 2 + 1)))
          (fun k : Fin (p / 2 + 1) => vsemirnovA p omega k.val) z ≠ 0) :
    schurResolventScalar (vsemirnovSchurMatrix p (p / 2) omega)
        (fun k : Fin (p / 2 + 1) => vsemirnovA p omega k.val)
        (Pi.single (⟨0, by omega⟩ : Fin (p / 2 + 1)) (1 : Complex)) z =
      schurResolventProduct (univ : Finset (Fin (p / 2 + 1)))
        (fun k : Fin (p / 2 + 1) => vsemirnovA p omega k.val) z := by
  exact vsemirnovSchurResolventScalar_single_eq_of_product_det_formula
    (p := p) (n := p / 2) omega z
    (eq_two_mul_half_add_one_of_mod_four_eq_three hp4)
    homega (even_half_add_one_of_mod_four_eq_three hp4)
    hbase haug hKdet hzneg hzone hsign

lemma vsemirnovSchurResolventScalar_single_zero_eq_of_product_det_formula
    {p n : Nat} [Fact p.Prime] (omega : Complex)
    [Invertible (vsemirnovSchurMatrix p n omega)]
    (hp : p = 2 * n + 1) (homega : IsPrimitiveRoot omega p)
    (heven : Even (n + 1))
    (hbase : vsemirnovSchurProductDetFormula p n omega)
    (haug :
      schurProductDetFormula
        (schurAugmentedNodeFin
          (fun k : Fin (n + 1) => vsemirnovA p omega k.val) 0 (-1)))
    (hKdet : (vsemirnovSchurMatrix p n omega).det ≠ 0)
    (hsign :
      1 -
          schurResolventScalar (vsemirnovSchurMatrix p n omega)
            (fun k : Fin (n + 1) => vsemirnovA p omega k.val)
            (schurKMinusOne n) 0 +
        schurResolventProduct (univ : Finset (Fin (n + 1)))
          (fun k : Fin (n + 1) => vsemirnovA p omega k.val) 0 ≠ 0) :
    schurResolventScalar (vsemirnovSchurMatrix p n omega)
        (fun k : Fin (n + 1) => vsemirnovA p omega k.val)
        (Pi.single (⟨0, by omega⟩ : Fin (n + 1)) (1 : Complex)) 0 =
      schurResolventProduct (univ : Finset (Fin (n + 1)))
        (fun k : Fin (n + 1) => vsemirnovA p omega k.val) 0 := by
  apply vsemirnovSchurResolventScalar_single_zero_eq_of_boundaryMinus
    (p := p) (n := n) omega hp homega
  exact vsemirnovBoundaryMinus_resolvent_eq_of_product_det_formula
    (p := p) (n := n) omega 0 hp homega heven hbase haug hKdet
    (by norm_num) hsign

lemma vsemirnovSchurResolventScalar_single_zero_half_eq_of_product_det_formula
    {p : Nat} [Fact p.Prime] (omega : Complex)
    [Invertible (vsemirnovSchurMatrix p (p / 2) omega)]
    (hp4 : p % 4 = 3) (homega : IsPrimitiveRoot omega p)
    (hbase : vsemirnovSchurProductDetFormula p (p / 2) omega)
    (haug :
      schurProductDetFormula
        (schurAugmentedNodeFin
          (fun k : Fin (p / 2 + 1) => vsemirnovA p omega k.val) 0 (-1)))
    (hKdet : (vsemirnovSchurMatrix p (p / 2) omega).det ≠ 0)
    (hsign :
      1 -
          schurResolventScalar (vsemirnovSchurMatrix p (p / 2) omega)
            (fun k : Fin (p / 2 + 1) => vsemirnovA p omega k.val)
            (schurKMinusOne (p / 2)) 0 +
        schurResolventProduct (univ : Finset (Fin (p / 2 + 1)))
          (fun k : Fin (p / 2 + 1) => vsemirnovA p omega k.val) 0 ≠ 0) :
    schurResolventScalar (vsemirnovSchurMatrix p (p / 2) omega)
        (fun k : Fin (p / 2 + 1) => vsemirnovA p omega k.val)
        (Pi.single (⟨0, by omega⟩ : Fin (p / 2 + 1)) (1 : Complex)) 0 =
      schurResolventProduct (univ : Finset (Fin (p / 2 + 1)))
        (fun k : Fin (p / 2 + 1) => vsemirnovA p omega k.val) 0 := by
  exact vsemirnovSchurResolventScalar_single_zero_eq_of_product_det_formula
    (p := p) (n := p / 2) omega
    (eq_two_mul_half_add_one_of_mod_four_eq_three hp4)
    homega (even_half_add_one_of_mod_four_eq_three hp4)
    hbase haug hKdet hsign

lemma vsemirnovSchurResolventScalar_single_zero_half_eq_of_product_det_formula_auto_det
    {p : Nat} [Fact p.Prime] (omega : Complex)
    [Invertible (vsemirnovSchurMatrix p (p / 2) omega)]
    (hp4 : p % 4 = 3) (homega : IsPrimitiveRoot omega p)
    (hbase : vsemirnovSchurProductDetFormula p (p / 2) omega)
    (haug :
      schurProductDetFormula
        (schurAugmentedNodeFin
          (fun k : Fin (p / 2 + 1) => vsemirnovA p omega k.val) 0 (-1)))
    (hsign :
      1 -
          schurResolventScalar (vsemirnovSchurMatrix p (p / 2) omega)
            (fun k : Fin (p / 2 + 1) => vsemirnovA p omega k.val)
            (schurKMinusOne (p / 2)) 0 +
        schurResolventProduct (univ : Finset (Fin (p / 2 + 1)))
          (fun k : Fin (p / 2 + 1) => vsemirnovA p omega k.val) 0 ≠ 0) :
    schurResolventScalar (vsemirnovSchurMatrix p (p / 2) omega)
        (fun k : Fin (p / 2 + 1) => vsemirnovA p omega k.val)
        (Pi.single (⟨0, by omega⟩ : Fin (p / 2 + 1)) (1 : Complex)) 0 =
      schurResolventProduct (univ : Finset (Fin (p / 2 + 1)))
        (fun k : Fin (p / 2 + 1) => vsemirnovA p omega k.val) 0 := by
  exact vsemirnovSchurResolventScalar_single_zero_half_eq_of_product_det_formula
    (omega := omega) hp4 homega hbase haug
    (vsemirnovSchurMatrix_det_ne_zero_of_product_formula omega
      (eq_two_mul_half_add_one_of_mod_four_eq_three hp4) homega hbase)
    hsign

lemma vsemirnovSchurResolventScalar_single_zero_half_eq_of_pfaffianSquare
    {p : Nat} [Fact p.Prime] (omega : Complex)
    [Invertible (vsemirnovSchurMatrix p (p / 2) omega)]
    (hp4 : p % 4 = 3) (homega : IsPrimitiveRoot omega p)
    (hbaseDet :
      schurPfaffianSquareDetFormula
        (fun k : Fin (p / 2 + 1) => vsemirnovA p omega k.val))
    (hbasePf :
      schurPfaffianProductFormula
        (List.ofFn (fun k : Fin (p / 2 + 1) => vsemirnovA p omega k.val)))
    (haugDet :
      schurPfaffianSquareDetFormula
        (schurAugmentedNodeFin
          (fun k : Fin (p / 2 + 1) => vsemirnovA p omega k.val) 0 (-1)))
    (haugPf :
      schurPfaffianProductFormula
        (List.ofFn
          (schurAugmentedNodeFin
            (fun k : Fin (p / 2 + 1) => vsemirnovA p omega k.val) 0 (-1))))
    (hKdet : (vsemirnovSchurMatrix p (p / 2) omega).det ≠ 0)
    (hsign :
      1 -
          schurResolventScalar (vsemirnovSchurMatrix p (p / 2) omega)
            (fun k : Fin (p / 2 + 1) => vsemirnovA p omega k.val)
            (schurKMinusOne (p / 2)) 0 +
        schurResolventProduct (univ : Finset (Fin (p / 2 + 1)))
          (fun k : Fin (p / 2 + 1) => vsemirnovA p omega k.val) 0 ≠ 0) :
    schurResolventScalar (vsemirnovSchurMatrix p (p / 2) omega)
        (fun k : Fin (p / 2 + 1) => vsemirnovA p omega k.val)
        (Pi.single (⟨0, by omega⟩ : Fin (p / 2 + 1)) (1 : Complex)) 0 =
      schurResolventProduct (univ : Finset (Fin (p / 2 + 1)))
        (fun k : Fin (p / 2 + 1) => vsemirnovA p omega k.val) 0 := by
  have hbase : vsemirnovSchurProductDetFormula p (p / 2) omega :=
    vsemirnovSchurProductDetFormula_initial_of_pfaffianSquare
      (omega := omega) hbaseDet hbasePf
  have haug :
      schurProductDetFormula
        (schurAugmentedNodeFin
          (fun k : Fin (p / 2 + 1) => vsemirnovA p omega k.val) 0 (-1)) := by
    exact schurProductDetFormula_of_pfaffianSquare
      (schurAugmentedNodeFin
        (fun k : Fin (p / 2 + 1) => vsemirnovA p omega k.val) 0 (-1))
      haugDet haugPf
  exact vsemirnovSchurResolventScalar_single_zero_half_eq_of_product_det_formula
    (omega := omega) hp4 homega hbase haug hKdet hsign

lemma vsemirnovSchurResolventScalar_single_zero_half_eq_of_pfaffianSquare_auto_base
    {p : Nat} [Fact p.Prime] (omega : Complex)
    [Invertible (vsemirnovSchurMatrix p (p / 2) omega)]
    (hp4 : p % 4 = 3) (homega : IsPrimitiveRoot omega p)
    (hbaseDet :
      schurPfaffianSquareDetFormula
        (fun k : Fin (p / 2 + 1) => vsemirnovA p omega k.val))
    (haugDet :
      schurPfaffianSquareDetFormula
        (schurAugmentedNodeFin
          (fun k : Fin (p / 2 + 1) => vsemirnovA p omega k.val) 0 (-1)))
    (haugPf :
      schurPfaffianProductFormula
        (List.ofFn
          (schurAugmentedNodeFin
            (fun k : Fin (p / 2 + 1) => vsemirnovA p omega k.val) 0 (-1))))
    (hKdet : (vsemirnovSchurMatrix p (p / 2) omega).det ≠ 0)
    (hsign :
      1 -
          schurResolventScalar (vsemirnovSchurMatrix p (p / 2) omega)
            (fun k : Fin (p / 2 + 1) => vsemirnovA p omega k.val)
            (schurKMinusOne (p / 2)) 0 +
        schurResolventProduct (univ : Finset (Fin (p / 2 + 1)))
          (fun k : Fin (p / 2 + 1) => vsemirnovA p omega k.val) 0 ≠ 0) :
    schurResolventScalar (vsemirnovSchurMatrix p (p / 2) omega)
        (fun k : Fin (p / 2 + 1) => vsemirnovA p omega k.val)
        (Pi.single (⟨0, by omega⟩ : Fin (p / 2 + 1)) (1 : Complex)) 0 =
      schurResolventProduct (univ : Finset (Fin (p / 2 + 1)))
        (fun k : Fin (p / 2 + 1) => vsemirnovA p omega k.val) 0 := by
  exact vsemirnovSchurResolventScalar_single_zero_half_eq_of_pfaffianSquare
    (omega := omega) hp4 homega hbaseDet
    (vsemirnovSchurPfaffianProductFormula_initial omega
      (eq_two_mul_half_add_one_of_mod_four_eq_three hp4) homega
      (even_half_add_one_of_mod_four_eq_three hp4))
    haugDet haugPf hKdet hsign

lemma vsemirnovSchurResolventScalar_single_zero_half_eq_of_pfaffianSquare_auto_base_det
    {p : Nat} [Fact p.Prime] (omega : Complex)
    [Invertible (vsemirnovSchurMatrix p (p / 2) omega)]
    (hp4 : p % 4 = 3) (homega : IsPrimitiveRoot omega p)
    (hbaseDet :
      schurPfaffianSquareDetFormula
        (fun k : Fin (p / 2 + 1) => vsemirnovA p omega k.val))
    (haugDet :
      schurPfaffianSquareDetFormula
        (schurAugmentedNodeFin
          (fun k : Fin (p / 2 + 1) => vsemirnovA p omega k.val) 0 (-1)))
    (haugPf :
      schurPfaffianProductFormula
        (List.ofFn
          (schurAugmentedNodeFin
            (fun k : Fin (p / 2 + 1) => vsemirnovA p omega k.val) 0 (-1))))
    (hsign :
      1 -
          schurResolventScalar (vsemirnovSchurMatrix p (p / 2) omega)
            (fun k : Fin (p / 2 + 1) => vsemirnovA p omega k.val)
            (schurKMinusOne (p / 2)) 0 +
        schurResolventProduct (univ : Finset (Fin (p / 2 + 1)))
          (fun k : Fin (p / 2 + 1) => vsemirnovA p omega k.val) 0 ≠ 0) :
    schurResolventScalar (vsemirnovSchurMatrix p (p / 2) omega)
        (fun k : Fin (p / 2 + 1) => vsemirnovA p omega k.val)
        (Pi.single (⟨0, by omega⟩ : Fin (p / 2 + 1)) (1 : Complex)) 0 =
      schurResolventProduct (univ : Finset (Fin (p / 2 + 1)))
        (fun k : Fin (p / 2 + 1) => vsemirnovA p omega k.val) 0 := by
  exact vsemirnovSchurResolventScalar_single_zero_half_eq_of_pfaffianSquare_auto_base
    (omega := omega) hp4 homega hbaseDet haugDet haugPf
    (vsemirnovSchurMatrix_det_ne_zero_of_pfaffianSquare_auto omega
      (eq_two_mul_half_add_one_of_mod_four_eq_three hp4) homega
      (even_half_add_one_of_mod_four_eq_three hp4) hbaseDet)
    hsign

lemma vsemirnovSchurResolventScalar_single_zero_half_eq_of_pfaffianSquare_auto_base_det_aug_pf
    {p : Nat} [Fact p.Prime] (omega : Complex)
    [Invertible (vsemirnovSchurMatrix p (p / 2) omega)]
    (hp4 : p % 4 = 3) (homega : IsPrimitiveRoot omega p)
    (hbaseDet :
      schurPfaffianSquareDetFormula
        (fun k : Fin (p / 2 + 1) => vsemirnovA p omega k.val))
    (haugDet :
      schurPfaffianSquareDetFormula
        (schurAugmentedNodeFin
          (fun k : Fin (p / 2 + 1) => vsemirnovA p omega k.val) 0 (-1)))
    (hsign :
      1 -
          schurResolventScalar (vsemirnovSchurMatrix p (p / 2) omega)
            (fun k : Fin (p / 2 + 1) => vsemirnovA p omega k.val)
            (schurKMinusOne (p / 2)) 0 +
        schurResolventProduct (univ : Finset (Fin (p / 2 + 1)))
          (fun k : Fin (p / 2 + 1) => vsemirnovA p omega k.val) 0 ≠ 0) :
    schurResolventScalar (vsemirnovSchurMatrix p (p / 2) omega)
        (fun k : Fin (p / 2 + 1) => vsemirnovA p omega k.val)
        (Pi.single (⟨0, by omega⟩ : Fin (p / 2 + 1)) (1 : Complex)) 0 =
      schurResolventProduct (univ : Finset (Fin (p / 2 + 1)))
        (fun k : Fin (p / 2 + 1) => vsemirnovA p omega k.val) 0 := by
  exact vsemirnovSchurResolventScalar_single_zero_half_eq_of_pfaffianSquare_auto_base_det
    (omega := omega) hp4 homega hbaseDet haugDet
    (vsemirnovSchurPfaffianProductFormula_augmented_zero_neg_one_half
      omega hp4 homega)
    hsign

lemma vsemirnovSchurMatrix_inv_transpose
    (p n : Nat) [Fact p.Prime] (omega : Complex)
    [Invertible (vsemirnovSchurMatrix p n omega)] :
    (vsemirnovSchurMatrix p n omega)⁻¹.transpose =
      -(vsemirnovSchurMatrix p n omega)⁻¹ :=
  nonsing_inv_transpose_eq_neg_of_transpose_eq_neg_complex'
    (vsemirnovSchurMatrix p n omega)
    (vsemirnovSchurMatrix_transpose p n omega)

lemma vsemirnovSchurRemainderScalar_single_zero
    {p n : Nat} [Fact p.Prime] (omega : Complex) :
    schurRemainderScalar (vsemirnovSchurMatrix p n omega)
        (fun k : Fin (n + 1) => vsemirnovA p omega k.val)
        (Pi.single (⟨0, by omega⟩ : Fin (n + 1)) (1 : Complex)) 0 = 0 := by
  simpa using
    schurRemainderScalar_zero (vsemirnovSchurMatrix p n omega)
      (fun k : Fin (n + 1) => vsemirnovA p omega k.val)
      (Pi.single (⟨0, by omega⟩ : Fin (n + 1)) (1 : Complex))

lemma vsemirnovInvLeftRemainderScalar_zero
    {p n : Nat} [Fact p.Prime] (omega : Complex) :
    schurInvLeftRemainderScalar (vsemirnovSchurMatrix p n omega)
        (fun k : Fin (n + 1) => vsemirnovA p omega k.val) 0 = 0 := by
  simpa using
    schurInvLeftRemainderScalar_zero (vsemirnovSchurMatrix p n omega)
      (fun k : Fin (n + 1) => vsemirnovA p omega k.val)

lemma vsemirnovSchurResolventScalar_single_zero
    {p n : Nat} [Fact p.Prime] (omega : Complex) :
    schurResolventScalar (vsemirnovSchurMatrix p n omega)
        (fun k : Fin (n + 1) => vsemirnovA p omega k.val)
        (Pi.single (⟨0, by omega⟩ : Fin (n + 1)) (1 : Complex)) 0 =
      -vsemirnovSchurLScalar p n omega 1 := by
  simpa [vsemirnovSchurLScalar] using
    schurResolventScalar_single_zero
      (vsemirnovSchurMatrix p n omega)
      (fun k : Fin (n + 1) => vsemirnovA p omega k.val)
      (⟨0, by omega⟩ : Fin (n + 1))

lemma vsemirnovInvLeftResolventScalar_zero
    {p n : Nat} [Fact p.Prime] (omega : Complex) :
    schurInvLeftResolventScalar (vsemirnovSchurMatrix p n omega)
        (fun k : Fin (n + 1) => vsemirnovA p omega k.val) 0 =
      -vsemirnovInvLeftScalar p n omega 1 := by
  simpa [vsemirnovInvLeftScalar] using
    schurInvLeftResolventScalar_zero
      (vsemirnovSchurMatrix p n omega)
      (fun k : Fin (n + 1) => vsemirnovA p omega k.val)

lemma vsemirnovInvLeftScalar_eq_neg_powerScalar_invVector
    (p n : Nat) [Fact p.Prime] (omega : Complex)
    [Invertible (vsemirnovSchurMatrix p n omega)] (m : Nat) :
    vsemirnovInvLeftScalar p n omega m =
      -schurPowerScalar (vsemirnovSchurMatrix p n omega)
        (fun k : Fin (n + 1) => vsemirnovA p omega k.val)
          (schurInvPowerVector
            (fun k : Fin (n + 1) => vsemirnovA p omega k.val)) m := by
    simpa [vsemirnovInvLeftScalar] using
      schurInvLeftPowerScalar_eq_neg_powerScalar_invVector_of_inv_skew
        (vsemirnovSchurMatrix p n omega)
        (fun k : Fin (n + 1) => vsemirnovA p omega k.val) m
        (vsemirnovSchurMatrix_inv_transpose p n omega)

lemma vsemirnovSchurInvPowerLScalar_eq_neg_inv_mulVec_apply
    (p n : Nat) [Fact p.Prime] (omega : Complex)
    [Invertible (vsemirnovSchurMatrix p n omega)] :
    vsemirnovSchurInvPowerLScalar p n omega =
      -(((vsemirnovSchurMatrix p n omega)⁻¹.mulVec
          (schurInvPowerVector
            (fun k : Fin (n + 1) => vsemirnovA p omega k.val)))
          (⟨0, by omega⟩ : Fin (n + 1))) := by
  simpa [vsemirnovSchurInvPowerLScalar] using
    schurInvPowerLScalar_eq_neg_inv_mulVec_apply_of_inv_skew
      (vsemirnovSchurMatrix p n omega)
      (fun k : Fin (n + 1) => vsemirnovA p omega k.val)
      (⟨0, by omega⟩ : Fin (n + 1))
      (vsemirnovSchurMatrix_inv_transpose p n omega)

lemma vsemirnovInvLeftResolventScalar_eq_neg_resolventScalar_invVector
    (p n : Nat) [Fact p.Prime] (omega z : Complex)
    [Invertible (vsemirnovSchurMatrix p n omega)] :
    schurInvLeftResolventScalar (vsemirnovSchurMatrix p n omega)
        (fun k : Fin (n + 1) => vsemirnovA p omega k.val) z =
      -schurResolventScalar (vsemirnovSchurMatrix p n omega)
        (fun k : Fin (n + 1) => vsemirnovA p omega k.val)
        (schurInvPowerVector
          (fun k : Fin (n + 1) => vsemirnovA p omega k.val)) z := by
  simpa using
    schurInvLeftResolventScalar_eq_neg_resolventScalar_invVector_of_inv_skew
      (vsemirnovSchurMatrix p n omega)
      (fun k : Fin (n + 1) => vsemirnovA p omega k.val) z
      (vsemirnovSchurMatrix_inv_transpose p n omega)

lemma vsemirnovInvLeftRemainderScalar_eq_neg_remainderScalar_invVector
    (p n : Nat) [Fact p.Prime] (omega z : Complex)
    [Invertible (vsemirnovSchurMatrix p n omega)] :
    schurInvLeftRemainderScalar (vsemirnovSchurMatrix p n omega)
        (fun k : Fin (n + 1) => vsemirnovA p omega k.val) z =
      -schurRemainderScalar (vsemirnovSchurMatrix p n omega)
        (fun k : Fin (n + 1) => vsemirnovA p omega k.val)
        (schurInvPowerVector
          (fun k : Fin (n + 1) => vsemirnovA p omega k.val)) z := by
  simpa using
    schurInvLeftRemainderScalar_eq_neg_remainderScalar_invVector_of_inv_skew
      (vsemirnovSchurMatrix p n omega)
      (fun k : Fin (n + 1) => vsemirnovA p omega k.val) z
      (vsemirnovSchurMatrix_inv_transpose p n omega)

lemma vsemirnovSchurResolventScalar_single_eq_of_boundary_resolvent_scalars
    {p n : Nat} [Fact p.Prime] (omega : Complex) (z P : Complex)
    (hminus :
      schurResolventScalar (vsemirnovSchurMatrix p n omega)
        (fun k : Fin (n + 1) => vsemirnovA p omega k.val)
        (schurKMinusOne n) z = 1 - P)
    (hplus :
      schurResolventScalar (vsemirnovSchurMatrix p n omega)
        (fun k : Fin (n + 1) => vsemirnovA p omega k.val)
        (schurKOneRegularized n) z = -(P + 1)) :
    schurResolventScalar (vsemirnovSchurMatrix p n omega)
        (fun k : Fin (n + 1) => vsemirnovA p omega k.val)
        (Pi.single (⟨0, by omega⟩ : Fin (n + 1)) (1 : Complex)) z = P :=
  schurResolventScalar_single_eq_of_boundary_resolvent_scalars n
    (vsemirnovSchurMatrix p n omega)
    (fun k : Fin (n + 1) => vsemirnovA p omega k.val) z P hminus hplus

lemma vsemirnovSchurResolventScalarInfinity_single_eq_of_boundary_resolvent_scalars
    {p n : Nat} [Fact p.Prime] (omega : Complex) (P : Complex)
    (hminus :
      schurResolventScalarInfinity (vsemirnovSchurMatrix p n omega)
        (fun k : Fin (n + 1) => vsemirnovA p omega k.val)
        (schurKMinusOne n) = 1 - P)
    (hplus :
      schurResolventScalarInfinity (vsemirnovSchurMatrix p n omega)
        (fun k : Fin (n + 1) => vsemirnovA p omega k.val)
        (schurKOneRegularized n) = -(P + 1)) :
    schurResolventScalarInfinity (vsemirnovSchurMatrix p n omega)
        (fun k : Fin (n + 1) => vsemirnovA p omega k.val)
        (Pi.single (⟨0, by omega⟩ : Fin (n + 1)) (1 : Complex)) = P :=
  schurResolventScalarInfinity_single_eq_of_boundary_resolvent_scalars n
    (vsemirnovSchurMatrix p n omega)
    (fun k : Fin (n + 1) => vsemirnovA p omega k.val) P hminus hplus

lemma vsemirnovSchurResolventScalar_single_expansion_order_three
    {p n : Nat} [Fact p.Prime] (omega : Complex)
    (z : Complex)
    (hden : ∀ i : Fin (n + 1), 1 - vsemirnovA p omega i.val * z ≠ 0) :
    schurResolventScalar (vsemirnovSchurMatrix p n omega)
        (fun k : Fin (n + 1) => vsemirnovA p omega k.val)
        (Pi.single (⟨0, by omega⟩ : Fin (n + 1)) (1 : Complex)) z =
      -vsemirnovSchurLScalar p n omega 1 +
        z * (vsemirnovSchurLScalar p n omega 0 -
          vsemirnovSchurLScalar p n omega 2) +
        z ^ 2 * (vsemirnovSchurLScalar p n omega 1 -
          vsemirnovSchurLScalar p n omega 3) +
        schurRemainderScalar (vsemirnovSchurMatrix p n omega)
          (fun k : Fin (n + 1) => vsemirnovA p omega k.val)
          (Pi.single (⟨0, by omega⟩ : Fin (n + 1)) (1 : Complex)) z := by
  simpa [vsemirnovSchurLScalar] using
    schurResolventScalar_single_expansion_order_three
      (vsemirnovSchurMatrix p n omega)
      (fun k : Fin (n + 1) => vsemirnovA p omega k.val)
      (⟨0, by omega⟩ : Fin (n + 1)) z hden

lemma vsemirnovInvLeftResolventScalar_expansion_order_three
    {p n : Nat} [Fact p.Prime] (omega : Complex)
    (z : Complex)
    (hden : ∀ i : Fin (n + 1), 1 - vsemirnovA p omega i.val * z ≠ 0) :
    schurInvLeftResolventScalar (vsemirnovSchurMatrix p n omega)
        (fun k : Fin (n + 1) => vsemirnovA p omega k.val) z =
      -vsemirnovInvLeftScalar p n omega 1 +
        z * (vsemirnovInvLeftScalar p n omega 0 -
          vsemirnovInvLeftScalar p n omega 2) +
        z ^ 2 * (vsemirnovInvLeftScalar p n omega 1 -
          vsemirnovInvLeftScalar p n omega 3) +
        schurInvLeftRemainderScalar (vsemirnovSchurMatrix p n omega)
          (fun k : Fin (n + 1) => vsemirnovA p omega k.val) z := by
  simpa [vsemirnovInvLeftScalar] using
    schurInvLeftResolventScalar_expansion_order_three
      (vsemirnovSchurMatrix p n omega)
      (fun k : Fin (n + 1) => vsemirnovA p omega k.val) z hden

lemma vsemirnovSchurMatrix_den_ne_zero
    {p n : Nat} [Fact p.Prime] (omega : Complex)
    (hp : p = 2 * n + 1) (homega : IsPrimitiveRoot omega p)
    {i j : Fin (n + 1)} (hij : i ≠ j) :
    1 - vsemirnovA p omega i.val * vsemirnovA p omega j.val ≠ 0 := by
  exact one_sub_vsemirnovA_mul_ne_zero_of_ne omega hp homega
    (mem_range.mpr i.isLt) (mem_range.mpr j.isLt)
    (fun hval => hij (Fin.ext hval))

lemma vsemirnovResolventVector_neg_one_fin
    {p n : Nat} [Fact p.Prime] (omega : Complex)
    (hp : p = 2 * n + 1) (homega : IsPrimitiveRoot omega p)
    (i : Fin (n + 1)) :
    schurResolventVector
        (fun k : Fin (n + 1) => vsemirnovA p omega k.val) (-1) i = -1 := by
  exact schurResolventVector_neg_one
    (fun k : Fin (n + 1) => vsemirnovA p omega k.val) i
    (one_add_vsemirnovA_ne_zero_of_mem_range omega hp homega
      (mem_range.mpr i.isLt))

lemma vsemirnovResolventVector_zero_fin
    {p n : Nat} [Fact p.Prime] (omega : Complex)
    (i : Fin (n + 1)) :
    schurResolventVector
        (fun k : Fin (n + 1) => vsemirnovA p omega k.val) 0 i =
      -vsemirnovA p omega i.val := by
  exact schurResolventVector_zero
    (fun k : Fin (n + 1) => vsemirnovA p omega k.val) i

lemma vsemirnovResolventVector_expansion_order_three_fin
    {p n : Nat} [Fact p.Prime] (omega : Complex)
    (z : Complex) (i : Fin (n + 1))
    (hden : 1 - vsemirnovA p omega i.val * z ≠ 0) :
    schurResolventVector
        (fun k : Fin (n + 1) => vsemirnovA p omega k.val) z i =
      -vsemirnovA p omega i.val +
        z * (1 - vsemirnovA p omega i.val ^ 2) +
        z ^ 2 * (vsemirnovA p omega i.val - vsemirnovA p omega i.val ^ 3) +
        z ^ 3 *
          (vsemirnovA p omega i.val ^ 2 - vsemirnovA p omega i.val ^ 4) /
            (1 - vsemirnovA p omega i.val * z) := by
  exact schurResolventVector_expansion_order_three
    (fun k : Fin (n + 1) => vsemirnovA p omega k.val) z i hden

lemma vsemirnovResolventVector_expansion_order_three_vector_fin
    {p n : Nat} [Fact p.Prime] (omega : Complex)
    (z : Complex)
    (hden : ∀ i : Fin (n + 1), 1 - vsemirnovA p omega i.val * z ≠ 0) :
    schurResolventVector
        (fun k : Fin (n + 1) => vsemirnovA p omega k.val) z =
      -schurPowerVector
          (fun k : Fin (n + 1) => vsemirnovA p omega k.val) 1 +
        z •
          (schurPowerVector
              (fun k : Fin (n + 1) => vsemirnovA p omega k.val) 0 -
            schurPowerVector
              (fun k : Fin (n + 1) => vsemirnovA p omega k.val) 2) +
        z ^ 2 •
          (schurPowerVector
              (fun k : Fin (n + 1) => vsemirnovA p omega k.val) 1 -
            schurPowerVector
              (fun k : Fin (n + 1) => vsemirnovA p omega k.val) 3) +
        schurResolventExpansionRemainder
          (fun k : Fin (n + 1) => vsemirnovA p omega k.val) z := by
  exact schurResolventVector_expansion_order_three_vector
    (fun k : Fin (n + 1) => vsemirnovA p omega k.val) z hden

lemma vsemirnovResolventVector_one_fin_of_ne_zero
    {p n : Nat} [Fact p.Prime] (omega : Complex)
    (hp : p = 2 * n + 1) (homega : IsPrimitiveRoot omega p)
    (i : Fin (n + 1)) (hi0 : i.val ≠ 0) :
    schurResolventVector
        (fun k : Fin (n + 1) => vsemirnovA p omega k.val) 1 i = 1 := by
  exact schurResolventVector_one
    (fun k : Fin (n + 1) => vsemirnovA p omega k.val) i
    (one_sub_vsemirnovA_ne_zero_of_ne_zero omega hp homega
      (mem_range.mpr i.isLt) hi0)

lemma vsemirnovResolventVector_neg_one
    {p n : Nat} [Fact p.Prime] (omega : Complex)
    (hp : p = 2 * n + 1) (homega : IsPrimitiveRoot omega p)
    {i : Nat} (hi : i ∈ range (n + 1)) :
    schurResolventVector (vsemirnovA p omega) (-1) i = -1 :=
  schurResolventVector_neg_one (vsemirnovA p omega) i
    (one_add_vsemirnovA_ne_zero_of_mem_range omega hp homega hi)

lemma vsemirnovResolventVector_one_of_ne_zero
    {p n : Nat} [Fact p.Prime] (omega : Complex)
    (hp : p = 2 * n + 1) (homega : IsPrimitiveRoot omega p)
    {i : Nat} (hi : i ∈ range (n + 1)) (hi0 : i ≠ 0) :
    schurResolventVector (vsemirnovA p omega) 1 i = 1 :=
  schurResolventVector_one (vsemirnovA p omega) i
    (one_sub_vsemirnovA_ne_zero_of_ne_zero omega hp homega hi hi0)

lemma vsemirnovResolventProduct_neg_one
    {p n : Nat} [Fact p.Prime] (omega : Complex)
    (hp : p = 2 * n + 1) (homega : IsPrimitiveRoot omega p)
    (heven : Even (range (n + 1)).card) :
    schurResolventProduct (range (n + 1)) (vsemirnovA p omega) (-1) = 1 :=
  schurResolventProduct_neg_one (range (n + 1)) (vsemirnovA p omega)
    (fun _i hi => one_add_vsemirnovA_ne_zero_of_mem_range omega hp homega hi)
    heven

lemma vsemirnovResolventProduct_neg_one_fin_univ
    {p n : Nat} [Fact p.Prime] (omega : Complex)
    (hp : p = 2 * n + 1) (homega : IsPrimitiveRoot omega p)
    (heven : Even (n + 1)) :
    schurResolventProduct (univ : Finset (Fin (n + 1)))
        (fun k : Fin (n + 1) => vsemirnovA p omega k.val) (-1) = 1 :=
  schurResolventProduct_neg_one (univ : Finset (Fin (n + 1)))
    (fun k : Fin (n + 1) => vsemirnovA p omega k.val)
    (fun i _hi => one_add_vsemirnovA_ne_zero_of_mem_range omega hp homega
      (mem_range.mpr i.isLt))
    (by simpa using heven)

lemma vsemirnovResolventProduct_zero_fin_univ
    {p n : Nat} [Fact p.Prime] (omega : Complex)
    (heven : Even (n + 1)) :
    schurResolventProduct (univ : Finset (Fin (n + 1)))
        (fun k : Fin (n + 1) => vsemirnovA p omega k.val) 0 =
      ∏ k : Fin (n + 1), vsemirnovA p omega k.val := by
  simpa using
    schurResolventProduct_zero_eq_prod_of_even
      (univ : Finset (Fin (n + 1)))
      (fun k : Fin (n + 1) => vsemirnovA p omega k.val)
      (by simpa using heven)

lemma vsemirnovResolventProduct_zero_sq_fin_univ
    {p n : Nat} [Fact p.Prime] (omega : Complex) :
    schurResolventProduct (univ : Finset (Fin (n + 1)))
        (fun k : Fin (n + 1) => vsemirnovA p omega k.val) 0 ^ 2 =
      ∏ k : Fin (n + 1), vsemirnovA p omega k.val ^ 2 := by
  simpa using
    schurResolventProduct_zero_sq_eq_prod_sq
      (univ : Finset (Fin (n + 1)))
      (fun k : Fin (n + 1) => vsemirnovA p omega k.val)

lemma vsemirnovResolventProduct_zero_sq_fin_univ_eq_prod_even_powers
    {p n : Nat} [Fact p.Prime] (omega : Complex)
    (hp : p = 2 * n + 1) :
    schurResolventProduct (univ : Finset (Fin (n + 1)))
        (fun k : Fin (n + 1) => vsemirnovA p omega k.val) 0 ^ 2 =
      ∏ i ∈ range (n + 1), omega ^ (2 * i) := by
  rw [vsemirnovResolventProduct_zero_sq_fin_univ omega]
  rw [Fin.prod_univ_eq_prod_range (fun i => vsemirnovA p omega i ^ 2) (n + 1)]
  exact prod_vsemirnovA_sq_range_eq_prod_even_powers omega hp

lemma vsemirnovResolventProduct_zero_sq_fin_univ_eq_half_mul_succ
    {p n : Nat} [Fact p.Prime] (omega : Complex)
    (hp : p = 2 * n + 1) :
    schurResolventProduct (univ : Finset (Fin (n + 1)))
        (fun k : Fin (n + 1) => vsemirnovA p omega k.val) 0 ^ 2 =
      omega ^ (n * (n + 1)) := by
  rw [vsemirnovResolventProduct_zero_sq_fin_univ_eq_prod_even_powers omega hp]
  exact prod_even_powers_range_eq_half_mul_succ n omega

lemma vsemirnovResolventProduct_eq_prod_mul_normalized_fin_univ
    {p n : Nat} [Fact p.Prime] (omega : Complex)
    (hp : p = 2 * n + 1) (homega : IsPrimitiveRoot omega p)
    (heven : Even (n + 1)) (z : Complex) :
    schurResolventProduct (univ : Finset (Fin (n + 1)))
        (fun k : Fin (n + 1) => vsemirnovA p omega k.val) z =
      (∏ k : Fin (n + 1), vsemirnovA p omega k.val) *
        schurNormalizedResolventProduct (univ : Finset (Fin (n + 1)))
          (fun k : Fin (n + 1) => vsemirnovA p omega k.val) z := by
  exact schurResolventProduct_eq_prod_mul_normalized_of_even
    (univ : Finset (Fin (n + 1)))
    (fun k : Fin (n + 1) => vsemirnovA p omega k.val) z
    (fun i _hi => vsemirnovA_ne_zero_of_mem_range omega hp homega
      (mem_range.mpr i.isLt))
    (by simpa using heven)

lemma vsemirnovResolventProductInfinity_fin_univ
    {p n : Nat} [Fact p.Prime] (omega : Complex)
    (heven : Even (n + 1)) :
    schurResolventProductInfinity (univ : Finset (Fin (n + 1)))
        (fun k : Fin (n + 1) => vsemirnovA p omega k.val) =
      (∏ k : Fin (n + 1), vsemirnovA p omega k.val)⁻¹ := by
  simpa using
    schurResolventProductInfinity_eq_inv_prod_of_even
      (univ : Finset (Fin (n + 1)))
      (fun k : Fin (n + 1) => vsemirnovA p omega k.val)
      (by simpa using heven)

lemma vsemirnovResolventProductInfinity_sq_fin_univ
    {p n : Nat} [Fact p.Prime] (omega : Complex) :
    schurResolventProductInfinity (univ : Finset (Fin (n + 1)))
        (fun k : Fin (n + 1) => vsemirnovA p omega k.val) ^ 2 =
      (∏ k : Fin (n + 1), vsemirnovA p omega k.val ^ 2)⁻¹ := by
  simpa using
    schurResolventProductInfinity_sq_eq_inv_prod_sq
      (univ : Finset (Fin (n + 1)))
      (fun k : Fin (n + 1) => vsemirnovA p omega k.val)

lemma vsemirnovResolventProductInfinity_sq_fin_univ_eq_inv_prod_even_powers
    {p n : Nat} [Fact p.Prime] (omega : Complex)
    (hp : p = 2 * n + 1) :
    schurResolventProductInfinity (univ : Finset (Fin (n + 1)))
        (fun k : Fin (n + 1) => vsemirnovA p omega k.val) ^ 2 =
      (∏ i ∈ range (n + 1), omega ^ (2 * i))⁻¹ := by
  rw [vsemirnovResolventProductInfinity_sq_fin_univ omega]
  rw [Fin.prod_univ_eq_prod_range (fun i => vsemirnovA p omega i ^ 2) (n + 1)]
  rw [prod_vsemirnovA_sq_range_eq_prod_even_powers omega hp]

lemma vsemirnovResolventProductInfinity_sq_fin_univ_eq_inv_half_mul_succ
    {p n : Nat} [Fact p.Prime] (omega : Complex)
    (hp : p = 2 * n + 1) :
    schurResolventProductInfinity (univ : Finset (Fin (n + 1)))
        (fun k : Fin (n + 1) => vsemirnovA p omega k.val) ^ 2 =
      (omega ^ (n * (n + 1)))⁻¹ := by
  rw [vsemirnovResolventProductInfinity_sq_fin_univ_eq_inv_prod_even_powers omega hp]
  rw [prod_even_powers_range_eq_half_mul_succ n omega]

lemma vsemirnovResolventProduct_neg_one_half
    {p : Nat} [Fact p.Prime] (omega : Complex)
    (hp4 : p % 4 = 3) (homega : IsPrimitiveRoot omega p) :
    schurResolventProduct (range (p / 2 + 1)) (vsemirnovA p omega) (-1) = 1 :=
  vsemirnovResolventProduct_neg_one omega
    (eq_two_mul_half_add_one_of_mod_four_eq_three hp4) homega
    (range_half_add_one_card_even_of_mod_four_eq_three hp4)

lemma vsemirnovResolventProduct_neg_one_half_fin_univ
    {p : Nat} [Fact p.Prime] (omega : Complex)
    (hp4 : p % 4 = 3) (homega : IsPrimitiveRoot omega p) :
    schurResolventProduct (univ : Finset (Fin (p / 2 + 1)))
        (fun k : Fin (p / 2 + 1) => vsemirnovA p omega k.val) (-1) = 1 :=
  vsemirnovResolventProduct_neg_one_fin_univ omega
    (eq_two_mul_half_add_one_of_mod_four_eq_three hp4) homega
    (even_half_add_one_of_mod_four_eq_three hp4)

lemma vsemirnovResolventProduct_zero_sq_half_fin_univ
    {p : Nat} [Fact p.Prime] (omega : Complex) :
    schurResolventProduct (univ : Finset (Fin (p / 2 + 1)))
        (fun k : Fin (p / 2 + 1) => vsemirnovA p omega k.val) 0 ^ 2 =
      ∏ k : Fin (p / 2 + 1), vsemirnovA p omega k.val ^ 2 :=
  vsemirnovResolventProduct_zero_sq_fin_univ omega

lemma vsemirnovResolventProduct_zero_sq_half_fin_univ_eq_half_mul_succ
    {p : Nat} [Fact p.Prime] (omega : Complex) (hp4 : p % 4 = 3) :
    schurResolventProduct (univ : Finset (Fin (p / 2 + 1)))
        (fun k : Fin (p / 2 + 1) => vsemirnovA p omega k.val) 0 ^ 2 =
      omega ^ ((p / 2) * (p / 2 + 1)) :=
  vsemirnovResolventProduct_zero_sq_fin_univ_eq_half_mul_succ omega
    (eq_two_mul_half_add_one_of_mod_four_eq_three hp4)

lemma vsemirnovResolventProduct_zero_sq_half_fin_univ_sq_eq_half_power
    {p : Nat} [Fact p.Prime] (omega : Complex)
    (hp4 : p % 4 = 3) (homega : IsPrimitiveRoot omega p) :
    (schurResolventProduct (univ : Finset (Fin (p / 2 + 1)))
        (fun k : Fin (p / 2 + 1) => vsemirnovA p omega k.val) 0 ^ 2) ^ 2 =
      omega ^ (p / 2) := by
  rw [vsemirnovResolventProduct_zero_sq_half_fin_univ_eq_half_mul_succ omega hp4]
  have hpow : omega ^ (2 * (p / 2) + 1) = 1 := by
    rw [← eq_two_mul_half_add_one_of_mod_four_eq_three hp4]
    exact homega.pow_eq_one
  exact half_mul_succ_power_sq_eq_half_power (p / 2) omega hpow

lemma vsemirnovResolventProduct_eq_prod_mul_normalized_half_fin_univ
    {p : Nat} [Fact p.Prime] (omega : Complex)
    (hp4 : p % 4 = 3) (homega : IsPrimitiveRoot omega p) (z : Complex) :
    schurResolventProduct (univ : Finset (Fin (p / 2 + 1)))
        (fun k : Fin (p / 2 + 1) => vsemirnovA p omega k.val) z =
      (∏ k : Fin (p / 2 + 1), vsemirnovA p omega k.val) *
        schurNormalizedResolventProduct (univ : Finset (Fin (p / 2 + 1)))
          (fun k : Fin (p / 2 + 1) => vsemirnovA p omega k.val) z :=
  vsemirnovResolventProduct_eq_prod_mul_normalized_fin_univ omega
    (eq_two_mul_half_add_one_of_mod_four_eq_three hp4) homega
    (even_half_add_one_of_mod_four_eq_three hp4) z

lemma vsemirnovResolventProductInfinity_half_fin_univ
    {p : Nat} [Fact p.Prime] (omega : Complex) (hp4 : p % 4 = 3) :
    schurResolventProductInfinity (univ : Finset (Fin (p / 2 + 1)))
        (fun k : Fin (p / 2 + 1) => vsemirnovA p omega k.val) =
      (∏ k : Fin (p / 2 + 1), vsemirnovA p omega k.val)⁻¹ :=
  vsemirnovResolventProductInfinity_fin_univ omega
    (even_half_add_one_of_mod_four_eq_three hp4)

lemma vsemirnovResolventProductInfinity_sq_half_fin_univ
    {p : Nat} [Fact p.Prime] (omega : Complex) :
    schurResolventProductInfinity (univ : Finset (Fin (p / 2 + 1)))
        (fun k : Fin (p / 2 + 1) => vsemirnovA p omega k.val) ^ 2 =
      (∏ k : Fin (p / 2 + 1), vsemirnovA p omega k.val ^ 2)⁻¹ :=
  vsemirnovResolventProductInfinity_sq_fin_univ omega

lemma vsemirnovResolventProductInfinity_sq_half_fin_univ_eq_inv_half_mul_succ
    {p : Nat} [Fact p.Prime] (omega : Complex) (hp4 : p % 4 = 3) :
    schurResolventProductInfinity (univ : Finset (Fin (p / 2 + 1)))
        (fun k : Fin (p / 2 + 1) => vsemirnovA p omega k.val) ^ 2 =
      (omega ^ ((p / 2) * (p / 2 + 1)))⁻¹ :=
  vsemirnovResolventProductInfinity_sq_fin_univ_eq_inv_half_mul_succ omega
    (eq_two_mul_half_add_one_of_mod_four_eq_three hp4)

lemma vsemirnovResolventProductInfinity_sq_half_fin_univ_sq_eq_inv_half_power
    {p : Nat} [Fact p.Prime] (omega : Complex)
    (hp4 : p % 4 = 3) (homega : IsPrimitiveRoot omega p) :
    (schurResolventProductInfinity (univ : Finset (Fin (p / 2 + 1)))
        (fun k : Fin (p / 2 + 1) => vsemirnovA p omega k.val) ^ 2) ^ 2 =
      (omega ^ (p / 2))⁻¹ := by
  rw [vsemirnovResolventProductInfinity_sq_half_fin_univ_eq_inv_half_mul_succ omega hp4]
  have hpow : omega ^ (2 * (p / 2) + 1) = 1 := by
    rw [← eq_two_mul_half_add_one_of_mod_four_eq_three hp4]
    exact homega.pow_eq_one
  rw [inv_pow]
  rw [half_mul_succ_power_sq_eq_half_power (p / 2) omega hpow]

lemma vsemirnovSchurLScalar_one_eq_neg_delta_of_resolventScalar_zero
    {p : Nat} [Fact p.Prime] (omega Delta : Complex)
    (hp4 : p % 4 = 3)
    (hDelta :
      Delta = ∏ i ∈ range (p / 2 + 1), vsemirnovA p omega i)
    (hres :
      schurResolventScalar (vsemirnovSchurMatrix p (p / 2) omega)
          (fun k : Fin (p / 2 + 1) => vsemirnovA p omega k.val)
          (Pi.single (⟨0, by omega⟩ : Fin (p / 2 + 1)) (1 : Complex)) 0 =
        schurResolventProduct (univ : Finset (Fin (p / 2 + 1)))
          (fun k : Fin (p / 2 + 1) => vsemirnovA p omega k.val) 0) :
    schurLScalar (vsemirnovSchurMatrix p (p / 2) omega)
        (fun k : Fin (p / 2 + 1) => vsemirnovA p omega k.val)
        (0 : Fin (p / 2 + 1)) 1 =
      -Delta := by
  have hmain :=
    schurLScalar_one_eq_neg_prod_of_resolventScalar_zero
      (vsemirnovSchurMatrix p (p / 2) omega)
      (fun k : Fin (p / 2 + 1) => vsemirnovA p omega k.val)
      (0 : Fin (p / 2 + 1))
      (by simpa using even_half_add_one_of_mod_four_eq_three hp4)
      hres
  rw [hmain]
  rw [Fin.prod_univ_eq_prod_range (fun i => vsemirnovA p omega i) (p / 2 + 1)]
  rw [← hDelta]

lemma vsemirnovSchurLScalar_one_eq_neg_delta_of_boundary_resolvent_scalars
    {p : Nat} [Fact p.Prime] (omega Delta : Complex)
    (hp4 : p % 4 = 3)
    (hDelta :
      Delta = ∏ i ∈ range (p / 2 + 1), vsemirnovA p omega i)
    (hminus :
      schurResolventScalar (vsemirnovSchurMatrix p (p / 2) omega)
          (fun k : Fin (p / 2 + 1) => vsemirnovA p omega k.val)
          (schurKMinusOne (p / 2)) 0 =
        1 -
          schurResolventProduct (univ : Finset (Fin (p / 2 + 1)))
            (fun k : Fin (p / 2 + 1) => vsemirnovA p omega k.val) 0)
    (hplus :
      schurResolventScalar (vsemirnovSchurMatrix p (p / 2) omega)
          (fun k : Fin (p / 2 + 1) => vsemirnovA p omega k.val)
          (schurKOneRegularized (p / 2)) 0 =
        -((schurResolventProduct (univ : Finset (Fin (p / 2 + 1)))
            (fun k : Fin (p / 2 + 1) => vsemirnovA p omega k.val) 0) + 1)) :
    schurLScalar (vsemirnovSchurMatrix p (p / 2) omega)
        (fun k : Fin (p / 2 + 1) => vsemirnovA p omega k.val)
        (0 : Fin (p / 2 + 1)) 1 =
      -Delta := by
  have hres :
      schurResolventScalar (vsemirnovSchurMatrix p (p / 2) omega)
          (fun k : Fin (p / 2 + 1) => vsemirnovA p omega k.val)
          (Pi.single (⟨0, by omega⟩ : Fin (p / 2 + 1)) (1 : Complex)) 0 =
        schurResolventProduct (univ : Finset (Fin (p / 2 + 1)))
          (fun k : Fin (p / 2 + 1) => vsemirnovA p omega k.val) 0 :=
    vsemirnovSchurResolventScalar_single_eq_of_boundary_resolvent_scalars
      (p := p) (n := p / 2) omega 0
      (schurResolventProduct (univ : Finset (Fin (p / 2 + 1)))
        (fun k : Fin (p / 2 + 1) => vsemirnovA p omega k.val) 0)
      hminus hplus
  exact
    vsemirnovSchurLScalar_one_eq_neg_delta_of_resolventScalar_zero
      (p := p) omega Delta hp4 hDelta hres

lemma vsemirnovSchurInvPowerLScalar_eq_neg_inv_delta_of_resolventScalarInfinity
    {p : Nat} [Fact p.Prime] (omega Delta : Complex)
    (hp4 : p % 4 = 3)
    (hDelta :
      Delta = ∏ i ∈ range (p / 2 + 1), vsemirnovA p omega i)
    (hres :
      schurResolventScalarInfinity (vsemirnovSchurMatrix p (p / 2) omega)
          (fun k : Fin (p / 2 + 1) => vsemirnovA p omega k.val)
          (Pi.single (⟨0, by omega⟩ : Fin (p / 2 + 1)) (1 : Complex)) =
        schurResolventProductInfinity (univ : Finset (Fin (p / 2 + 1)))
          (fun k : Fin (p / 2 + 1) => vsemirnovA p omega k.val)) :
    schurInvPowerLScalar (vsemirnovSchurMatrix p (p / 2) omega)
        (fun k : Fin (p / 2 + 1) => vsemirnovA p omega k.val)
        (0 : Fin (p / 2 + 1)) =
      -Delta⁻¹ := by
  have hmain :=
    schurInvPowerLScalar_eq_neg_inv_prod_of_resolventScalarInfinity
      (vsemirnovSchurMatrix p (p / 2) omega)
      (fun k : Fin (p / 2 + 1) => vsemirnovA p omega k.val)
      (0 : Fin (p / 2 + 1))
      (by simpa using even_half_add_one_of_mod_four_eq_three hp4)
      hres
  rw [hmain]
  rw [Fin.prod_univ_eq_prod_range (fun i => vsemirnovA p omega i) (p / 2 + 1)]
  rw [← hDelta]

lemma vsemirnovSchurInvPowerLScalar_eq_neg_inv_delta_of_boundary_resolvent_scalars_infinity
    {p : Nat} [Fact p.Prime] (omega Delta : Complex)
    (hp4 : p % 4 = 3)
    (hDelta :
      Delta = ∏ i ∈ range (p / 2 + 1), vsemirnovA p omega i)
    (hminus :
      schurResolventScalarInfinity (vsemirnovSchurMatrix p (p / 2) omega)
          (fun k : Fin (p / 2 + 1) => vsemirnovA p omega k.val)
          (schurKMinusOne (p / 2)) =
        1 -
          schurResolventProductInfinity (univ : Finset (Fin (p / 2 + 1)))
            (fun k : Fin (p / 2 + 1) => vsemirnovA p omega k.val))
    (hplus :
      schurResolventScalarInfinity (vsemirnovSchurMatrix p (p / 2) omega)
          (fun k : Fin (p / 2 + 1) => vsemirnovA p omega k.val)
          (schurKOneRegularized (p / 2)) =
        -((schurResolventProductInfinity (univ : Finset (Fin (p / 2 + 1)))
            (fun k : Fin (p / 2 + 1) => vsemirnovA p omega k.val)) + 1)) :
    schurInvPowerLScalar (vsemirnovSchurMatrix p (p / 2) omega)
        (fun k : Fin (p / 2 + 1) => vsemirnovA p omega k.val)
        (0 : Fin (p / 2 + 1)) =
      -Delta⁻¹ := by
  have hres :
      schurResolventScalarInfinity (vsemirnovSchurMatrix p (p / 2) omega)
          (fun k : Fin (p / 2 + 1) => vsemirnovA p omega k.val)
          (Pi.single (⟨0, by omega⟩ : Fin (p / 2 + 1)) (1 : Complex)) =
        schurResolventProductInfinity (univ : Finset (Fin (p / 2 + 1)))
          (fun k : Fin (p / 2 + 1) => vsemirnovA p omega k.val) :=
    vsemirnovSchurResolventScalarInfinity_single_eq_of_boundary_resolvent_scalars
      (p := p) (n := p / 2) omega
      (schurResolventProductInfinity (univ : Finset (Fin (p / 2 + 1)))
        (fun k : Fin (p / 2 + 1) => vsemirnovA p omega k.val))
      hminus hplus
  exact
    vsemirnovSchurInvPowerLScalar_eq_neg_inv_delta_of_resolventScalarInfinity
      (p := p) omega Delta hp4 hDelta hres

end

end SunConjecture34
end SunFormalization
