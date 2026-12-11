import Mathlib

open PowerSeries

/-- Source (note.tex, eq. (system)): `C_q' = C_q^q S_q`, `S_q' = C_q^(q+1)`, `C_q(0) = 1`,
`S_q(0) = 0` over `ℚ` (unique solution; we quantify over solutions). -/
def IsBalaSystem (q : ℕ) (C S : PowerSeries ℚ) : Prop :=
  PowerSeries.derivative (R := ℚ) C = C ^ q * S ∧
  PowerSeries.derivative (R := ℚ) S = C ^ (q + 1) ∧
  PowerSeries.constantCoeff C = 1 ∧
  PowerSeries.constantCoeff S = 0

/-- Source: `A_{q,e}(n) = (2n)! [t^{2n}] C_q(t)^e`. -/
noncomputable def balaA (C : PowerSeries ℚ) (e n : ℕ) : ℚ :=
  ((2 * n).factorial : ℚ) * PowerSeries.coeff (2 * n) (C ^ e)

/-- Consequence of `D^2 c^e = e(e+q) c^{e+2q} - e(e+q-1) c^{e+2q-2}`:
`A_{q,e}(n+1) = e(e+q) A_{q,e+2q}(n) - e(e+q-1) A_{q,e+2q-2}(n)`. -/
def wishpool_target_prop : Prop :=
  ∀ q : ℕ, 1 ≤ q → ∀ C S : PowerSeries ℚ, IsBalaSystem q C S →
    ∀ e n : ℕ,
      balaA C e (n + 1) =
        (e : ℚ) * ((e : ℚ) + q) * balaA C (e + 2 * q) n
          - (e : ℚ) * ((e : ℚ) + q - 1) * balaA C (e + 2 * q - 2) n
