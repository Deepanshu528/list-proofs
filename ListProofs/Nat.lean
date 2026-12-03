/-!
# Warm-up: induction on natural numbers

We define a few recursive functions on `Nat` ourselves and prove facts about them
by induction. These are the same patterns used later for lists.
-/

namespace ListProofs

/-- `sumTo n = 0 + 1 + ... + n`. -/
def sumTo : Nat → Nat
  | 0 => 0
  | n + 1 => sumTo n + (n + 1)

#eval sumTo 10  -- 55

/-- Gauss's formula, stated without division: `2 * (0 + 1 + ... + n) = n * (n + 1)`. -/
theorem two_mul_sumTo (n : Nat) : 2 * sumTo n = n * (n + 1) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    -- Unfold one step: 2 * (sumTo k + (k + 1)) = 2 * sumTo k + 2 * (k + 1).
    rw [sumTo, Nat.mul_add, ih]
    -- Goal: k * (k + 1) + 2 * (k + 1) = (k + 1) * (k + 1 + 1)
    rw [Nat.mul_comm k (k + 1), Nat.mul_comm 2 (k + 1), ← Nat.mul_add]

/-- `double n = n + n`, defined by recursion rather than with `+`. -/
def double : Nat → Nat
  | 0 => 0
  | n + 1 => double n + 2

theorem double_eq_add (n : Nat) : double n = n + n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [double, ih]
    omega

/-- `isEven` by recursion, two steps at a time. -/
def isEven : Nat → Bool
  | 0 => true
  | 1 => false
  | n + 2 => isEven n

/-- Every doubled number is even. Note the induction is on `n`, while `isEven`
recurses on `double n`; unfolding `double (k+1) = double k + 2` lines them up. -/
theorem isEven_double (n : Nat) : isEven (double n) = true := by
  induction n with
  | zero => rfl
  | succ k ih => simp only [double, isEven, ih]

end ListProofs
