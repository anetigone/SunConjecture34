import Mathlib.Tactic

set_option linter.style.header false

/-!
Pure scalar algebra from the Vsemirnov/resolvent part of the proof.

These lemmas do not use Pfaffians or the Chapman matrix. They are the algebraic
closures that turn the scalar identities produced by the paper's cyclotomic
calculation into the inverse data consumed by the determinant reduction.
-/

namespace SunFormalization
namespace SunConjecture34

noncomputable section

lemma mul_eq_of_div_eq_of_mul_self_eq_one_complex
    (d r q : Complex) (hd : d * d = 1) (hr : r / d = q) :
    r * d = q := by
  have hd_ne : d ≠ 0 := by
    intro h
    rw [h, zero_mul] at hd
    norm_num at hd
  rw [← hr]
  field_simp [hd_ne]
  rw [show d ^ 2 = 1 by simpa [pow_two] using hd]
  ring

lemma gamma_values_of_ratio_data
    (n : Nat) (gamma0 gammaLast gammaN : Complex)
    (hgammaSq : gammaN * gammaN = 1)
    (h0ratio : gamma0 / gammaN = -1)
    (hlastratio : gammaLast / gammaN = -((n : Complex))) :
    gamma0 = -gammaN ∧ gammaLast = -((n : Complex) * gammaN) := by
  have hgne : gammaN ≠ 0 := by
    intro h
    rw [h, zero_mul] at hgammaSq
    norm_num at hgammaSq
  constructor
  · calc
      gamma0 = (gamma0 / gammaN) * gammaN := by field_simp [hgne]
      _ = -gammaN := by rw [h0ratio]; ring
  · calc
      gammaLast = (gammaLast / gammaN) * gammaN := by field_simp [hgne]
      _ = -((n : Complex) * gammaN) := by rw [hlastratio]; ring

lemma d_square_of_vsemirnov_scalar_data
    (Delta tau lambda z pC d : Complex)
    (hp : pC ≠ 0) (hz : z ≠ 0)
    (hDelta : Delta ^ 4 = z)
    (htau : tau * tau = -pC)
    (hlambda : lambda * lambda = -pC * z)
    (hd : d = -(Delta ^ 2 * tau) / lambda) :
    d * d = 1 := by
  have hlambda_ne : lambda ≠ 0 := by
    intro h
    have hzero : lambda * lambda = 0 := by simp [h]
    rw [hzero] at hlambda
    exact mul_ne_zero (neg_ne_zero.mpr hp) hz hlambda.symm
  rw [hd]
  field_simp [hlambda_ne]
  calc
    Delta ^ 4 * tau ^ 2 = z * (-pC) := by
      rw [hDelta]
      rw [show tau ^ 2 = -pC by simpa [pow_two] using htau]
    _ = -pC * z := by ring
    _ = lambda ^ 2 := by simpa [pow_two] using hlambda.symm

lemma lambda_square_of_shifted_gauss_factor
    (tau2 eta lambda z pC : Complex)
    (htau2 : tau2 * tau2 = -pC)
    (heta : eta * eta = z)
    (hlambda : lambda = -tau2 * eta) :
    lambda * lambda = -pC * z := by
  rw [hlambda]
  calc
    (-tau2 * eta) * (-tau2 * eta) = (tau2 * tau2) * (eta * eta) := by ring
    _ = -pC * z := by rw [htau2, heta]

lemma gamma_square_of_vsemirnov_scalar_data
    (Delta h lambda z pC gammaN : Complex)
    (hp : pC ≠ 0) (hz : z ≠ 0)
    (hDelta : Delta ^ 4 = z)
    (hh : h * h = -pC * Delta ^ 2)
    (hlambda : lambda * lambda = -pC * z)
    (hgamma : gammaN = -(h * Delta) / lambda) :
    gammaN * gammaN = 1 := by
  have hlambda_ne : lambda ≠ 0 := by
    intro hzero'
    have hzero : lambda * lambda = 0 := by simp [hzero']
    rw [hzero] at hlambda
    exact mul_ne_zero (neg_ne_zero.mpr hp) hz hlambda.symm
  rw [hgamma]
  field_simp [hlambda_ne]
  calc
    h ^ 2 * Delta ^ 2 = (-pC * Delta ^ 2) * Delta ^ 2 := by
      rw [show h ^ 2 = -pC * Delta ^ 2 by simpa [pow_two] using hh]
    _ = -pC * z := by
      rw [← hDelta]
      ring
    _ = lambda ^ 2 := by simpa [pow_two] using hlambda.symm

lemma r_over_d_pre_reciprocity_of_resolvent_scalars
    (pC rOverD S rho1 rho3 delta2 delta3 tau chi3 : Complex)
    (hp : pC ≠ 0)
    (hr : rOverD = 1 - S + rho3 / rho1)
    (hrho1 : rho1 = tau)
    (hrho3 : rho3 = (tau ^ 3 + 3 * tau * delta2 + 2 * delta3) / 6)
    (hdelta3 : delta3 = chi3 * tau)
    (htau : tau * tau = -pC)
    (hS : 1 - S + delta2 / 2 = 1 / 2) :
    rOverD = (1 / 2 : Complex) - pC / 6 + chi3 / 3 := by
  have htau_ne : tau ≠ 0 := by
    intro h
    rw [h, zero_mul] at htau
    exact hp (neg_eq_zero.mp htau.symm)
  rw [hr, hrho1, hrho3, hdelta3]
  have htau2 : tau ^ 2 = -pC := by simpa [pow_two] using htau
  field_simp [htau_ne]
  rw [htau2]
  linear_combination (36 : Complex) * hS

lemma r_over_d_resolvent_formula_of_invLeft_scalar_values
    (rOverD S delta1 rho3 M1 M3 : Complex)
    (hr : rOverD = 1 - S + (M3 - M1) / M1)
    (hM1 : M1 = delta1)
    (hM3 : M3 = delta1 + rho3) :
    rOverD = 1 - S + rho3 / delta1 := by
  rw [hr, hM1, hM3]
  ring

lemma gamma_last_ratio_of_resolvent_scalars
    (n : Nat) (pC ratio S rho2 delta2 tau : Complex)
    (hpC : pC = 2 * (n : Complex) + 1)
    (hratio : ratio = 1 + rho2 - S)
    (hrho2 : rho2 = (tau ^ 2 + delta2) / 2)
    (htau : tau * tau = -pC)
    (hS : 1 - S + delta2 / 2 = 1 / 2) :
    ratio = -((n : Complex)) := by
  rw [hratio, hrho2]
  have htau2 : tau ^ 2 = -pC := by simpa [pow_two] using htau
  rw [htau2, hpC]
  linear_combination hS

lemma S_delta2_half_of_geometric_values
    (omega S delta2 : Complex)
    (hden : 1 + omega ≠ 0)
    (hS : S = 1 / (1 + omega))
    (hdelta2 : delta2 = (1 - omega) / (1 + omega)) :
    1 - S + delta2 / 2 = 1 / 2 := by
  rw [hS, hdelta2]
  field_simp [hden]
  ring

lemma gamma_formula_data_of_L_scalars
    (Delta h lambda z pC S rho2 gamma0 gammaLast gammaN Lm1 L1 L3 : Complex)
    (hp : pC ≠ 0) (hz : z ≠ 0)
    (hDelta : Delta ^ 4 = z)
    (hh : h * h = -pC * Delta ^ 2)
    (hlambda : lambda * lambda = -pC * z)
    (hgammaN : gammaN = h / lambda * L1)
    (hgammaLast : gammaLast = h / lambda * (L3 - S * L1))
    (hgamma0 : gamma0 = -((h * Delta ^ 2) / lambda) * Lm1)
    (hL1 : L1 = -Delta)
    (hL3 : L3 = -Delta * (1 + rho2))
    (hLm1 : Lm1 = -1 / Delta) :
    gammaN = -(h * Delta) / lambda ∧
      gamma0 = (h * Delta) / lambda ∧
      gammaLast / gammaN = 1 + rho2 - S := by
  have hDelta_ne : Delta ≠ 0 := by
    intro hD
    rw [hD, zero_pow (by norm_num : (4 : Nat) ≠ 0)] at hDelta
    exact hz hDelta.symm
  have hlambda_ne : lambda ≠ 0 := by
    intro hl
    have hzero : lambda * lambda = 0 := by simp [hl]
    rw [hzero] at hlambda
    exact mul_ne_zero (neg_ne_zero.mpr hp) hz hlambda.symm
  have h_ne : h ≠ 0 := by
    intro hh0
    have hzero : h * h = 0 := by simp [hh0]
    rw [hzero] at hh
    have hDelta2_ne : Delta ^ 2 ≠ 0 := pow_ne_zero 2 hDelta_ne
    exact mul_ne_zero (neg_ne_zero.mpr hp) hDelta2_ne hh.symm
  constructor
  · rw [hgammaN, hL1]
    field_simp [hlambda_ne]
  constructor
  · rw [hgamma0, hLm1]
    field_simp [hDelta_ne, hlambda_ne]
  · have hgN : gammaN = -(h * Delta) / lambda := by
      rw [hgammaN, hL1]
      field_simp [hlambda_ne]
    have hgL : gammaLast = h / lambda * ((-Delta * (1 + rho2)) - S * (-Delta)) := by
      rw [hgammaLast, hL3, hL1]
    rw [hgN, hgL]
    field_simp [h_ne, hDelta_ne, hlambda_ne]
    ring

end

end SunConjecture34
end SunFormalization
