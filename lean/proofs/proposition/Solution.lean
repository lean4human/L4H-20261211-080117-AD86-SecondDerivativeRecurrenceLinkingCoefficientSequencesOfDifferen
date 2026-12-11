import Target

open PowerSeries

private theorem series_second_derivative (q : ℕ) (hq : 1 ≤ q)
    (C S : PowerSeries ℚ) (h : IsBalaSystem q C S) (e : ℕ) :
    derivative (derivative (C ^ e)) =
      PowerSeries.C ((e : ℚ) * ((e : ℚ) + q)) * C ^ (e + 2 * q) -
      PowerSeries.C ((e : ℚ) * ((e : ℚ) + q - 1)) * C ^ (e + 2 * q - 2) := by
  obtain ⟨hdC, hdS, hC, hS⟩ := h
  have hInvariant : S ^ 2 = C ^ 2 - 1 := by
    apply derivative.ext
    · rw [map_sub, derivative_one, sub_zero, derivative_pow, derivative_pow, hdC, hdS,
        pow_succ C q]
      norm_num
      ring
    · simp [hC, hS]
  have hD (m : ℕ) :
      derivative (C ^ m) = (m : PowerSeries ℚ) * C ^ (m + q - 1) * S := by
    rcases eq_or_ne m 0 with rfl | hm
    · simp
    rw [derivative_pow, hdC, show m + q - 1 = (m - 1) + q by omega, pow_add]
    ring
  have hExp1 : (e + q - 1) + q - 1 = e + 2 * q - 2 := by omega
  have hExp2 : (e + q - 1) + (q + 1) = e + 2 * q := by omega
  have hExp3 : e + 2 * q - 2 + 2 = e + 2 * q := by omega
  have hCast :
      ((e + q - 1 : ℕ) : PowerSeries ℚ) = (e : PowerSeries ℚ) + (q : PowerSeries ℚ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ e + q), Nat.cast_add, Nat.cast_one]
  have hPow2 : C ^ (e + q - 1) * C ^ (q + 1) = C ^ (e + 2 * q) := by
    rw [← pow_add, hExp2]
  have hPow3 : C ^ (e + 2 * q - 2) * C ^ 2 = C ^ (e + 2 * q) := by
    rw [← pow_add, hExp3]
  calc
    derivative (derivative (C ^ e)) =
      (e : PowerSeries ℚ) * ((e + q - 1 : ℕ) : PowerSeries ℚ) * C ^ (e + 2 * q - 2) * S ^ 2 +
      (e : PowerSeries ℚ) * C ^ (e + 2 * q) := by
        rw [hD e, Derivation.leibniz, Derivation.leibniz, hD (e + q - 1), hdS,
          Derivation.map_natCast, hExp1]
        simp only [smul_eq_mul, mul_zero, add_zero]
        rw [← hPow2]
        ring
    _ = _ := by
      simp only [map_mul, map_add, map_sub, map_natCast, map_one]
      rw [hCast, hInvariant, ← hPow3]
      ring

/-- The second-derivative coefficient recurrence in Ma and Zhang's manuscript. -/
theorem wishpool_solution : wishpool_target_prop := by
  intro q hq C S h e n
  have hCoeff := congrArg (coeff (2 * n)) (series_second_derivative q hq C S h e)
  have hIndex : 2 * n + 1 + 1 = 2 * (n + 1) := by omega
  simp only [coeff_derivative, map_sub, coeff_C_mul, hIndex] at hCoeff
  have hFact : (((2 * (n + 1)).factorial : ℕ) : ℚ) =
      ((2 * n).factorial : ℚ) * ((2 * n : ℕ) + 1 : ℚ) * ((2 * n : ℕ) + 1 + 1 : ℚ) := by
    rw [← hIndex, Nat.factorial_succ, Nat.factorial_succ]
    push_cast
    ring
  unfold balaA
  rw [hFact]
  push_cast at hCoeff ⊢
  linear_combination ((2 * n).factorial : ℚ) * hCoeff
