import Mathlib.NumberTheory.LegendreSymbol.Complex
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.GaussSum
import SunFormalization.SunConjecture34.Legendre

set_option linter.style.header false

/-!
Gauss-sum facts needed by the Vsemirnov/resolvent part of the proof.
-/

namespace SunFormalization
namespace SunConjecture34

noncomputable section

open AddChar MulChar ZMod
open Finset

/-- The complex-valued quadratic character on `ZMod p` agrees with the
complex-coerced Legendre symbol used in the determinant statement. -/
lemma zmod_quadraticChar_complex_nat_eq_legendreComplex
    (p a : Nat) [Fact p.Prime] :
    let chi : MulChar (ZMod p) Complex :=
      (quadraticChar (ZMod p)).ringHomComp (Int.castRingHom Complex)
    chi (a : ZMod p) = legendreComplex p a := by
  intro chi
  unfold legendreComplex legendreSym
  dsimp [chi]
  norm_cast

lemma zmod_quadratic_gaussSum_zmodChar_eq_range_sum
    (p : Nat) [Fact p.Prime] [NeZero p] (omega : Complex)
    (homegaPow : omega ^ p = 1) :
    let chi : MulChar (ZMod p) Complex :=
      (quadraticChar (ZMod p)).ringHomComp (Int.castRingHom Complex)
    gaussSum chi (AddChar.zmodChar p homegaPow) =
      ∑ i ∈ range p, legendreComplex p i * omega ^ i := by
  intro chi
  let f : ZMod p → Complex := fun a => chi a * AddChar.zmodChar p homegaPow a
  calc
    gaussSum chi (AddChar.zmodChar p homegaPow) = ∑ a : ZMod p, f a := by
      rfl
    _ = ∑ i : Fin p, f (ZMod.finEquiv p i) := by
      exact ((ZMod.finEquiv p).sum_comp f).symm
    _ = ∑ i : Fin p, legendreComplex p i.val * omega ^ i.val := by
      refine Finset.sum_congr rfl ?_
      intro i _hi
      have hfin : (ZMod.finEquiv p i : ZMod p) = (i.val : ZMod p) := by
        cases p with
        | zero => exact (NeZero.ne 0 rfl).elim
        | succ n =>
            apply ZMod.val_injective (n + 1)
            change i.val = (i.val : ZMod (n + 1)).val
            rw [ZMod.val_natCast_of_lt i.isLt]
      have hchi :
          chi (ZMod.finEquiv p i) = legendreComplex p i.val := by
        rw [hfin]
        simpa [chi] using
          zmod_quadraticChar_complex_nat_eq_legendreComplex p i.val
      have hpsi :
          AddChar.zmodChar p homegaPow (ZMod.finEquiv p i) = omega ^ i.val := by
        rw [hfin]
        exact AddChar.zmodChar_apply' homegaPow i.val
      simp [f, hchi, hpsi]
    _ = ∑ i ∈ range p, legendreComplex p i * omega ^ i := by
      exact Fin.sum_univ_eq_sum_range
        (fun i => legendreComplex p i * omega ^ i) p

lemma zmod_quadratic_gaussSum_zmodChar_mulShift_nat_eq_range_sum
    (p : Nat) [Fact p.Prime] [NeZero p] (omega : Complex)
    (homegaPow : omega ^ p = 1) (a : Nat) :
    let chi : MulChar (ZMod p) Complex :=
      (quadraticChar (ZMod p)).ringHomComp (Int.castRingHom Complex)
    gaussSum chi ((AddChar.zmodChar p homegaPow).mulShift (a : ZMod p)) =
      ∑ i ∈ range p, legendreComplex p i * omega ^ (a * i) := by
  intro chi
  let f : ZMod p → Complex :=
    fun x => chi x * ((AddChar.zmodChar p homegaPow).mulShift (a : ZMod p)) x
  calc
    gaussSum chi ((AddChar.zmodChar p homegaPow).mulShift (a : ZMod p)) =
        ∑ x : ZMod p, f x := by
      rfl
    _ = ∑ i : Fin p, f (ZMod.finEquiv p i) := by
      exact ((ZMod.finEquiv p).sum_comp f).symm
    _ = ∑ i : Fin p, legendreComplex p i.val * omega ^ (a * i.val) := by
      refine Finset.sum_congr rfl ?_
      intro i _hi
      have hfin : (ZMod.finEquiv p i : ZMod p) = (i.val : ZMod p) := by
        cases p with
        | zero => exact (NeZero.ne 0 rfl).elim
        | succ n =>
            apply ZMod.val_injective (n + 1)
            change i.val = (i.val : ZMod (n + 1)).val
            rw [ZMod.val_natCast_of_lt i.isLt]
      have hchi :
          chi (ZMod.finEquiv p i) = legendreComplex p i.val := by
        rw [hfin]
        simpa [chi] using
          zmod_quadraticChar_complex_nat_eq_legendreComplex p i.val
      have hmul :
          (a : ZMod p) * (ZMod.finEquiv p i) = (a * i.val : ZMod p) := by
        rw [hfin]
      have hpsi :
          ((AddChar.zmodChar p homegaPow).mulShift (a : ZMod p))
              (ZMod.finEquiv p i) =
            omega ^ (a * i.val) := by
        rw [AddChar.mulShift_apply, hmul]
        rw [← Nat.cast_mul]
        exact AddChar.zmodChar_apply' homegaPow (a * i.val)
      calc
        f (ZMod.finEquiv p i) =
            chi (ZMod.finEquiv p i) *
              ((AddChar.zmodChar p homegaPow).mulShift (a : ZMod p))
                (ZMod.finEquiv p i) := by
          rfl
        _ = legendreComplex p i.val * omega ^ (a * i.val) := by
          rw [hchi, hpsi]
    _ = ∑ i ∈ range p, legendreComplex p i * omega ^ (a * i) := by
      exact Fin.sum_univ_eq_sum_range
        (fun i => legendreComplex p i * omega ^ (a * i)) p

/-- Scaling the primitive additive character by a unit multiplies the quadratic
Gauss sum by the quadratic character. This is the mathlib-side form of the
paper's identity `τ(a)=χ(a)τ`. -/
lemma zmod_quadratic_gaussSum_mulShift_unit_complex
    (p : Nat) [Fact p.Prime] (psi : AddChar (ZMod p) Complex)
    (a : (ZMod p)ˣ) :
    let chi : MulChar (ZMod p) Complex :=
      (quadraticChar (ZMod p)).ringHomComp (Int.castRingHom Complex)
    gaussSum chi (psi.mulShift a) = chi a * gaussSum chi psi := by
  intro chi
  have hquad : IsQuadratic chi := by
    dsimp [chi]
    exact (quadraticChar_isQuadratic (ZMod p)).comp (Int.castRingHom Complex)
  have h := gaussSum_mulShift_eq chi psi a
  rwa [hquad.inv] at h

lemma zmod_quadratic_gaussSum_mulShift_complex
    (p : Nat) [Fact p.Prime] (a : (ZMod p)ˣ) :
    let chi : MulChar (ZMod p) Complex :=
      (quadraticChar (ZMod p)).ringHomComp (Int.castRingHom Complex)
    let psi : AddChar (ZMod p) Complex :=
      AddChar.FiniteField.primitiveChar_to_Complex (ZMod p)
    gaussSum chi (psi.mulShift a) = chi a * gaussSum chi psi := by
  intro chi psi
  have hquad : IsQuadratic chi := by
    dsimp [chi]
    exact (quadraticChar_isQuadratic (ZMod p)).comp (Int.castRingHom Complex)
  have h := gaussSum_mulShift_eq chi psi a
  rwa [hquad.inv] at h

lemma zmod_quadratic_gaussSum_mulShift_two_complex
    (p : Nat) [Fact p.Prime] (hp2 : p ≠ 2) :
    let chi : MulChar (ZMod p) Complex :=
      (quadraticChar (ZMod p)).ringHomComp (Int.castRingHom Complex)
    let psi : AddChar (ZMod p) Complex :=
      AddChar.FiniteField.primitiveChar_to_Complex (ZMod p)
    gaussSum chi (psi.mulShift (2 : ZMod p)) = chi (2 : ZMod p) * gaussSum chi psi := by
  intro chi psi
  have hpndvd2 : ¬p ∣ 2 := by
    intro h
    have hple : p <= 2 := Nat.le_of_dvd (by norm_num) h
    have hge : 2 <= p := (Fact.out : p.Prime).two_le
    omega
  have hcop : Nat.Coprime 2 p := by
    rw [Nat.coprime_comm]
    exact (Nat.Prime.coprime_iff_not_dvd (Fact.out : p.Prime)).mpr hpndvd2
  let u : (ZMod p)ˣ := ZMod.unitOfCoprime 2 hcop
  have hu : (u : ZMod p) = 2 := ZMod.coe_unitOfCoprime 2 hcop
  have h := zmod_quadratic_gaussSum_mulShift_complex p u
  dsimp only at h
  simpa [chi, psi, hu] using h

lemma zmod_quadratic_gaussSum_mulShift_three_complex
    (p : Nat) [Fact p.Prime] (hp7 : 7 <= p) :
    let chi : MulChar (ZMod p) Complex :=
      (quadraticChar (ZMod p)).ringHomComp (Int.castRingHom Complex)
    let psi : AddChar (ZMod p) Complex :=
      AddChar.FiniteField.primitiveChar_to_Complex (ZMod p)
    gaussSum chi (psi.mulShift (3 : ZMod p)) = chi (3 : ZMod p) * gaussSum chi psi := by
  intro chi psi
  have hpndvd3 : ¬p ∣ 3 := by
    intro h
    have hple : p <= 3 := Nat.le_of_dvd (by norm_num) h
    omega
  have hcop : Nat.Coprime 3 p := by
    rw [Nat.coprime_comm]
    exact (Nat.Prime.coprime_iff_not_dvd (Fact.out : p.Prime)).mpr hpndvd3
  let u : (ZMod p)ˣ := ZMod.unitOfCoprime 3 hcop
  have hu : (u : ZMod p) = 3 := ZMod.coe_unitOfCoprime 3 hcop
  have h := zmod_quadratic_gaussSum_mulShift_complex p u
  dsimp only at h
  simpa [chi, psi, hu] using h

lemma zmod_quadratic_gaussSum_mulShift_two_eq_legendreComplex
    (p : Nat) [Fact p.Prime] (hp2 : p ≠ 2) :
    let chi : MulChar (ZMod p) Complex :=
      (quadraticChar (ZMod p)).ringHomComp (Int.castRingHom Complex)
    let psi : AddChar (ZMod p) Complex :=
      AddChar.FiniteField.primitiveChar_to_Complex (ZMod p)
    gaussSum chi (psi.mulShift (2 : ZMod p)) =
      legendreComplex p 2 * gaussSum chi psi := by
  intro chi psi
  rw [zmod_quadratic_gaussSum_mulShift_two_complex p hp2]
  rw [show chi (2 : ZMod p) = legendreComplex p 2 by
    simpa [chi] using zmod_quadraticChar_complex_nat_eq_legendreComplex p 2]

lemma zmod_quadratic_gaussSum_mulShift_three_eq_legendreComplex
    (p : Nat) [Fact p.Prime] (hp7 : 7 <= p) :
    let chi : MulChar (ZMod p) Complex :=
      (quadraticChar (ZMod p)).ringHomComp (Int.castRingHom Complex)
    let psi : AddChar (ZMod p) Complex :=
      AddChar.FiniteField.primitiveChar_to_Complex (ZMod p)
    gaussSum chi (psi.mulShift (3 : ZMod p)) =
      legendreComplex p 3 * gaussSum chi psi := by
  intro chi psi
  rw [zmod_quadratic_gaussSum_mulShift_three_complex p hp7]
  rw [show chi (3 : ZMod p) = legendreComplex p 3 by
    simpa [chi] using zmod_quadraticChar_complex_nat_eq_legendreComplex p 3]

lemma zmod_quadratic_gaussSum_zmodChar_mulShift_two_eq_legendreComplex
    (p : Nat) [Fact p.Prime] [NeZero p] (hp2 : p ≠ 2)
    (omega : Complex) (homega : IsPrimitiveRoot omega p) :
    let chi : MulChar (ZMod p) Complex :=
      (quadraticChar (ZMod p)).ringHomComp (Int.castRingHom Complex)
    gaussSum chi ((AddChar.zmodChar p homega.pow_eq_one).mulShift (2 : ZMod p)) =
      legendreComplex p 2 * gaussSum chi (AddChar.zmodChar p homega.pow_eq_one) := by
  intro chi
  have hpndvd2 : ¬p ∣ 2 := by
    intro h
    have hple : p <= 2 := Nat.le_of_dvd (by norm_num) h
    have hge : 2 <= p := (Fact.out : p.Prime).two_le
    omega
  have hcop : Nat.Coprime 2 p := by
    rw [Nat.coprime_comm]
    exact (Nat.Prime.coprime_iff_not_dvd (Fact.out : p.Prime)).mpr hpndvd2
  let u : (ZMod p)ˣ := ZMod.unitOfCoprime 2 hcop
  have hu : (u : ZMod p) = 2 := ZMod.coe_unitOfCoprime 2 hcop
  have hshift :=
    zmod_quadratic_gaussSum_mulShift_unit_complex p
      (AddChar.zmodChar p homega.pow_eq_one) u
  have hchi : chi (2 : ZMod p) = legendreComplex p 2 := by
    simpa [chi] using zmod_quadraticChar_complex_nat_eq_legendreComplex p 2
  calc
    gaussSum chi ((AddChar.zmodChar p homega.pow_eq_one).mulShift (2 : ZMod p)) =
        chi (2 : ZMod p) * gaussSum chi (AddChar.zmodChar p homega.pow_eq_one) := by
      simpa [chi, hu] using hshift
    _ = legendreComplex p 2 * gaussSum chi (AddChar.zmodChar p homega.pow_eq_one) := by
      rw [hchi]

lemma zmod_quadratic_gaussSum_zmodChar_mulShift_three_eq_legendreComplex
    (p : Nat) [Fact p.Prime] [NeZero p] (hp7 : 7 <= p)
    (omega : Complex) (homega : IsPrimitiveRoot omega p) :
    let chi : MulChar (ZMod p) Complex :=
      (quadraticChar (ZMod p)).ringHomComp (Int.castRingHom Complex)
    gaussSum chi ((AddChar.zmodChar p homega.pow_eq_one).mulShift (3 : ZMod p)) =
      legendreComplex p 3 * gaussSum chi (AddChar.zmodChar p homega.pow_eq_one) := by
  intro chi
  have hpndvd3 : ¬p ∣ 3 := by
    intro h
    have hple : p <= 3 := Nat.le_of_dvd (by norm_num) h
    omega
  have hcop : Nat.Coprime 3 p := by
    rw [Nat.coprime_comm]
    exact (Nat.Prime.coprime_iff_not_dvd (Fact.out : p.Prime)).mpr hpndvd3
  let u : (ZMod p)ˣ := ZMod.unitOfCoprime 3 hcop
  have hu : (u : ZMod p) = 3 := ZMod.coe_unitOfCoprime 3 hcop
  have hshift :=
    zmod_quadratic_gaussSum_mulShift_unit_complex p
      (AddChar.zmodChar p homega.pow_eq_one) u
  have hchi : chi (3 : ZMod p) = legendreComplex p 3 := by
    simpa [chi] using zmod_quadraticChar_complex_nat_eq_legendreComplex p 3
  calc
    gaussSum chi ((AddChar.zmodChar p homega.pow_eq_one).mulShift (3 : ZMod p)) =
        chi (3 : ZMod p) * gaussSum chi (AddChar.zmodChar p homega.pow_eq_one) := by
      simpa [chi, hu] using hshift
    _ = legendreComplex p 3 * gaussSum chi (AddChar.zmodChar p homega.pow_eq_one) := by
      rw [hchi]

/-- The standard quadratic Gauss-sum square formula over `ZMod p`, with values
cast to `Complex`. -/
lemma zmod_quadratic_gaussSum_sq_complex
    (p : Nat) [Fact p.Prime] (hp2 : p ≠ 2) :
    let chi : MulChar (ZMod p) Complex :=
      (quadraticChar (ZMod p)).ringHomComp (Int.castRingHom Complex)
    gaussSum chi (AddChar.FiniteField.primitiveChar_to_Complex (ZMod p)) ^ 2 =
      chi (-1) * (p : Complex) := by
  intro chi
  have hchar : ringChar (ZMod p) ≠ 2 := by
    rw [ZMod.ringChar_zmod_n p]
    exact hp2
  have hne : chi ≠ 1 := by
    dsimp [chi]
    exact (MulChar.ringHomComp_ne_one_iff (Int.cast_injective (α := Complex))).mpr
      (quadraticChar_ne_one hchar)
  have hquad : IsQuadratic chi := by
    dsimp [chi]
    exact (quadraticChar_isQuadratic (ZMod p)).comp (Int.castRingHom Complex)
  have h := gaussSum_sq hne hquad
    (AddChar.FiniteField.primitiveChar_to_Complex_isPrimitive (ZMod p))
  simpa [chi, ZMod.card p] using h

/-- The standard quadratic Gauss-sum square formula for the explicit additive
character `x ↦ omega^x` on `ZMod p`. -/
lemma zmod_quadratic_gaussSum_zmodChar_sq_complex
    (p : Nat) [Fact p.Prime] [NeZero p] (hp2 : p ≠ 2)
    (omega : Complex) (homega : IsPrimitiveRoot omega p) :
    let chi : MulChar (ZMod p) Complex :=
      (quadraticChar (ZMod p)).ringHomComp (Int.castRingHom Complex)
    gaussSum chi (AddChar.zmodChar p homega.pow_eq_one) ^ 2 =
      chi (-1) * (p : Complex) := by
  intro chi
  have hchar : ringChar (ZMod p) ≠ 2 := by
    rw [ZMod.ringChar_zmod_n p]
    exact hp2
  have hne : chi ≠ 1 := by
    dsimp [chi]
    exact (MulChar.ringHomComp_ne_one_iff (Int.cast_injective (α := Complex))).mpr
      (quadraticChar_ne_one hchar)
  have hquad : IsQuadratic chi := by
    dsimp [chi]
    exact (quadraticChar_isQuadratic (ZMod p)).comp (Int.castRingHom Complex)
  have hprim : AddChar.IsPrimitive (AddChar.zmodChar p homega.pow_eq_one) := by
    simpa using AddChar.zmodChar_primitive_of_primitive_root p homega
  have h := gaussSum_sq hne hquad hprim
  simpa [chi, ZMod.card p] using h

/-- For `p ≡ 3 (mod 4)`, the quadratic Gauss-sum square over `ZMod p`
is `-p`. -/
lemma zmod_quadratic_gaussSum_sq_complex_mod_four_three
    (p : Nat) [Fact p.Prime] (hp4 : p % 4 = 3) :
    let chi : MulChar (ZMod p) Complex :=
      (quadraticChar (ZMod p)).ringHomComp (Int.castRingHom Complex)
    gaussSum chi (AddChar.FiniteField.primitiveChar_to_Complex (ZMod p)) ^ 2 =
      -(p : Complex) := by
  intro chi
  have hp2 : p ≠ 2 := by
    intro hp
    omega
  have hsq := zmod_quadratic_gaussSum_sq_complex p hp2
  dsimp only at hsq
  rw [hsq]
  have hchar : ringChar (ZMod p) ≠ 2 := by
    rw [ZMod.ringChar_zmod_n p]
    exact hp2
  have hchiNegInt : (quadraticChar (ZMod p)) (-1) = (-1 : Int) := by
    rw [quadraticChar_neg_one hchar]
    rw [ZMod.card p]
    exact χ₄_nat_three_mod_four hp4
  have hchiNeg : chi (-1) = (-1 : Complex) := by
    dsimp [chi]
    change (((quadraticChar (ZMod p)) (-1) : Int) : Complex) = -1
    rw [hchiNegInt]
    norm_num
  rw [hchiNeg]
  ring

/-- For `p ≡ 3 (mod 4)`, the explicit additive character `x ↦ omega^x`
has quadratic Gauss-sum square `-p`. -/
lemma zmod_quadratic_gaussSum_zmodChar_sq_complex_mod_four_three
    (p : Nat) [Fact p.Prime] [NeZero p] (hp4 : p % 4 = 3)
    (omega : Complex) (homega : IsPrimitiveRoot omega p) :
    let chi : MulChar (ZMod p) Complex :=
      (quadraticChar (ZMod p)).ringHomComp (Int.castRingHom Complex)
    gaussSum chi (AddChar.zmodChar p homega.pow_eq_one) ^ 2 =
      -(p : Complex) := by
  intro chi
  have hp2 : p ≠ 2 := by
    intro hp
    omega
  have hsq := zmod_quadratic_gaussSum_zmodChar_sq_complex p hp2 omega homega
  dsimp only at hsq
  rw [hsq]
  have hchar : ringChar (ZMod p) ≠ 2 := by
    rw [ZMod.ringChar_zmod_n p]
    exact hp2
  have hchiNegInt : (quadraticChar (ZMod p)) (-1) = (-1 : Int) := by
    rw [quadraticChar_neg_one hchar]
    rw [ZMod.card p]
    exact χ₄_nat_three_mod_four hp4
  have hchiNeg : chi (-1) = (-1 : Complex) := by
    dsimp [chi]
    change (((quadraticChar (ZMod p)) (-1) : Int) : Complex) = -1
    rw [hchiNegInt]
    norm_num
  rw [hchiNeg]
  ring

lemma zmod_quadratic_gaussSum_zmodChar_mulShift_two_sq_complex_mod_four_three
    (p : Nat) [Fact p.Prime] [NeZero p] (hp4 : p % 4 = 3)
    (omega : Complex) (homega : IsPrimitiveRoot omega p) :
    let chi : MulChar (ZMod p) Complex :=
      (quadraticChar (ZMod p)).ringHomComp (Int.castRingHom Complex)
    gaussSum chi ((AddChar.zmodChar p homega.pow_eq_one).mulShift (2 : ZMod p)) ^ 2 =
      -(p : Complex) := by
  intro chi
  have hp2 : p ≠ 2 := by omega
  have hshift :=
    zmod_quadratic_gaussSum_zmodChar_mulShift_two_eq_legendreComplex p hp2 omega homega
  dsimp only at hshift
  have hbase := zmod_quadratic_gaussSum_zmodChar_sq_complex_mod_four_three p hp4 omega homega
  dsimp only at hbase
  have hcop : Nat.Coprime 2 p := by
    have hpndvd2 : ¬p ∣ 2 := by
      intro h
      have hple : p <= 2 := Nat.le_of_dvd (by norm_num) h
      omega
    rw [Nat.coprime_comm]
    exact (Nat.Prime.coprime_iff_not_dvd (Fact.out : p.Prime)).mpr hpndvd2
  have htwo_ne : (2 : ZMod p) ≠ 0 := (ZMod.unitOfCoprime 2 hcop).ne_zero
  have hleg : legendreComplex p 2 * legendreComplex p 2 = 1 := by
    exact legendreComplex_mul_self_eq_one_of_zmod_ne_zero p 2 htwo_ne
  let g := gaussSum chi (AddChar.zmodChar p homega.pow_eq_one)
  let l := legendreComplex p 2
  rw [hshift, pow_two]
  calc
    l * g * (l * g) = (l * l) * (g * g) := by ring
    _ = g * g := by rw [hleg]; ring
    _ = -(p : Complex) := by simpa [g, pow_two] using hbase

lemma zmod_quadratic_gaussSum_zmodChar_mulShift_three_sq_complex_mod_four_three
    (p : Nat) [Fact p.Prime] [NeZero p] (hp7 : 7 <= p) (hp4 : p % 4 = 3)
    (omega : Complex) (homega : IsPrimitiveRoot omega p) :
    let chi : MulChar (ZMod p) Complex :=
      (quadraticChar (ZMod p)).ringHomComp (Int.castRingHom Complex)
    gaussSum chi ((AddChar.zmodChar p homega.pow_eq_one).mulShift (3 : ZMod p)) ^ 2 =
      -(p : Complex) := by
  intro chi
  have hshift :=
    zmod_quadratic_gaussSum_zmodChar_mulShift_three_eq_legendreComplex p hp7 omega homega
  dsimp only at hshift
  have hbase := zmod_quadratic_gaussSum_zmodChar_sq_complex_mod_four_three p hp4 omega homega
  dsimp only at hbase
  have hcop : Nat.Coprime 3 p := by
    have hpndvd3 : ¬p ∣ 3 := by
      intro h
      have hple : p <= 3 := Nat.le_of_dvd (by norm_num) h
      omega
    rw [Nat.coprime_comm]
    exact (Nat.Prime.coprime_iff_not_dvd (Fact.out : p.Prime)).mpr hpndvd3
  have hthree_ne : (3 : ZMod p) ≠ 0 := (ZMod.unitOfCoprime 3 hcop).ne_zero
  have hleg : legendreComplex p 3 * legendreComplex p 3 = 1 := by
    exact legendreComplex_mul_self_eq_one_of_zmod_ne_zero p 3 hthree_ne
  let g := gaussSum chi (AddChar.zmodChar p homega.pow_eq_one)
  let l := legendreComplex p 3
  rw [hshift, pow_two]
  calc
    l * g * (l * g) = (l * l) * (g * g) := by ring
    _ = g * g := by rw [hleg]; ring
    _ = -(p : Complex) := by simpa [g, pow_two] using hbase

lemma legendreComplex_omega_range_sum_sq_eq_neg
    (p : Nat) [Fact p.Prime] [NeZero p] (hp4 : p % 4 = 3)
    (omega : Complex) (homega : IsPrimitiveRoot omega p) :
    (∑ i ∈ range p, legendreComplex p i * omega ^ i) ^ 2 =
      -(p : Complex) := by
  have hsum :=
    zmod_quadratic_gaussSum_zmodChar_eq_range_sum p omega homega.pow_eq_one
  dsimp only at hsum
  have hsq := zmod_quadratic_gaussSum_zmodChar_sq_complex_mod_four_three p hp4 omega homega
  dsimp only at hsq
  rw [← hsum]
  exact hsq

lemma legendreComplex_omega_range_sum_two_mul_sq_eq_neg
    (p : Nat) [Fact p.Prime] [NeZero p] (hp4 : p % 4 = 3)
    (omega : Complex) (homega : IsPrimitiveRoot omega p) :
    (∑ i ∈ range p, legendreComplex p i * omega ^ (2 * i)) ^ 2 =
      -(p : Complex) := by
  have hsum :=
    zmod_quadratic_gaussSum_zmodChar_mulShift_nat_eq_range_sum
      p omega homega.pow_eq_one 2
  dsimp only at hsum
  have hsq :=
    zmod_quadratic_gaussSum_zmodChar_mulShift_two_sq_complex_mod_four_three
      p hp4 omega homega
  dsimp only at hsq
  rw [← hsum]
  exact hsq

lemma legendreComplex_omega_range_sum_three_mul_sq_eq_neg
    (p : Nat) [Fact p.Prime] [NeZero p] (hp7 : 7 <= p) (hp4 : p % 4 = 3)
    (omega : Complex) (homega : IsPrimitiveRoot omega p) :
    (∑ i ∈ range p, legendreComplex p i * omega ^ (3 * i)) ^ 2 =
      -(p : Complex) := by
  have hsum :=
    zmod_quadratic_gaussSum_zmodChar_mulShift_nat_eq_range_sum
      p omega homega.pow_eq_one 3
  dsimp only at hsum
  have hsq :=
    zmod_quadratic_gaussSum_zmodChar_mulShift_three_sq_complex_mod_four_three
      p hp7 hp4 omega homega
  dsimp only at hsq
  rw [← hsum]
  exact hsq

lemma zmod_quadratic_gaussSum_mulShift_two_sq_complex_mod_four_three
    (p : Nat) [Fact p.Prime] (hp4 : p % 4 = 3) :
    let chi : MulChar (ZMod p) Complex :=
      (quadraticChar (ZMod p)).ringHomComp (Int.castRingHom Complex)
    let psi : AddChar (ZMod p) Complex :=
      AddChar.FiniteField.primitiveChar_to_Complex (ZMod p)
    gaussSum chi (psi.mulShift (2 : ZMod p)) ^ 2 = -(p : Complex) := by
  intro chi psi
  have hp2 : p ≠ 2 := by omega
  have hshift := zmod_quadratic_gaussSum_mulShift_two_eq_legendreComplex p hp2
  dsimp only at hshift
  have hbase := zmod_quadratic_gaussSum_sq_complex_mod_four_three p hp4
  dsimp only at hbase
  have hcop : Nat.Coprime 2 p := by
    have hpndvd2 : ¬p ∣ 2 := by
      intro h
      have hple : p <= 2 := Nat.le_of_dvd (by norm_num) h
      omega
    rw [Nat.coprime_comm]
    exact (Nat.Prime.coprime_iff_not_dvd (Fact.out : p.Prime)).mpr hpndvd2
  have htwo_ne : (2 : ZMod p) ≠ 0 := (ZMod.unitOfCoprime 2 hcop).ne_zero
  have hleg : legendreComplex p 2 * legendreComplex p 2 = 1 := by
    exact legendreComplex_mul_self_eq_one_of_zmod_ne_zero p 2 htwo_ne
  let g := gaussSum chi psi
  let l := legendreComplex p 2
  rw [hshift, pow_two]
  calc
    l * g * (l * g) = (l * l) * (g * g) := by ring
    _ = g * g := by rw [hleg]; ring
    _ = -(p : Complex) := by simpa [g, pow_two] using hbase

lemma zmod_quadratic_gaussSum_mulShift_three_sq_complex_mod_four_three
    (p : Nat) [Fact p.Prime] (hp7 : 7 <= p) (hp4 : p % 4 = 3) :
    let chi : MulChar (ZMod p) Complex :=
      (quadraticChar (ZMod p)).ringHomComp (Int.castRingHom Complex)
    let psi : AddChar (ZMod p) Complex :=
      AddChar.FiniteField.primitiveChar_to_Complex (ZMod p)
    gaussSum chi (psi.mulShift (3 : ZMod p)) ^ 2 = -(p : Complex) := by
  intro chi psi
  have hshift := zmod_quadratic_gaussSum_mulShift_three_eq_legendreComplex p hp7
  dsimp only at hshift
  have hbase := zmod_quadratic_gaussSum_sq_complex_mod_four_three p hp4
  dsimp only at hbase
  have hcop : Nat.Coprime 3 p := by
    have hpndvd3 : ¬p ∣ 3 := by
      intro h
      have hple : p <= 3 := Nat.le_of_dvd (by norm_num) h
      omega
    rw [Nat.coprime_comm]
    exact (Nat.Prime.coprime_iff_not_dvd (Fact.out : p.Prime)).mpr hpndvd3
  have hthree_ne : (3 : ZMod p) ≠ 0 := (ZMod.unitOfCoprime 3 hcop).ne_zero
  have hleg : legendreComplex p 3 * legendreComplex p 3 = 1 := by
    exact legendreComplex_mul_self_eq_one_of_zmod_ne_zero p 3 hthree_ne
  let g := gaussSum chi psi
  let l := legendreComplex p 3
  rw [hshift, pow_two]
  calc
    l * g * (l * g) = (l * l) * (g * g) := by ring
    _ = g * g := by rw [hleg]; ring
    _ = -(p : Complex) := by simpa [g, pow_two] using hbase

end

end SunConjecture34
end SunFormalization
